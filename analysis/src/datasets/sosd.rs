use std::{
    fs::OpenOptions,
    io::{self, Read},
    mem,
    path::Path,
};

use super::{Consume, BUFFER_SIZE_BYTES};

macro_rules! generate_load_sosd_dataset {
    ($fn_name:ident, $slice_ty:ty, $key_ty:ty) => {
        /// Load an [SOSD](https://github.com/learnedsystems/SOSD) dataset from the given path and consume the
        /// values in-place with the given closure.
        ///
        /// The values are unaligned because we're memory mapping the dataset file to
        /// quickly access the keys, and the start pointer won't necessarily have the
        /// right alignment for a u32/u64 value.
        pub fn $fn_name<C>(path: &Path, mut sink: C) -> Result<(), io::Error>
        where
            C: for<'a> Consume<$slice_ty>,
        {
            let mut file = OpenOptions::new().read(true).open(path)?;
            file.lock_shared()?;
            let mut buffer: [$key_ty; _] = [0; { BUFFER_SIZE_BYTES / mem::size_of::<$key_ty>() }];

            let mut size: $key_ty = 0;
            {
                let size_buf: &mut [u8; mem::size_of::<$key_ty>()] =
                    zerocopy::transmute_mut!(&mut size);
                file.read_exact(size_buf)?;
            }

            let mut num_keys = 0;
            let mut num_bytes_in_buffer = 0;
            loop {
                let num_bytes_read = {
                    let buf: &mut [u8; BUFFER_SIZE_BYTES] = zerocopy::transmute_mut!(&mut buffer);
                    file.read(&mut buf[num_bytes_in_buffer..])?
                };

                num_bytes_in_buffer += num_bytes_read;

                if num_bytes_in_buffer == 0 {
                    break;
                }

                if num_bytes_in_buffer == BUFFER_SIZE_BYTES {
                    // Don't need to handle case of excess bytes
                    sink.consume(&buffer);
                    num_keys += <$key_ty>::try_from(buffer.len()).unwrap();
                    num_bytes_in_buffer = 0;
                } else {
                    let num_keys_read = num_bytes_read / mem::size_of::<$key_ty>();
                    {
                        let buffer = &buffer[..num_keys_read];
                        sink.consume(buffer);
                        num_keys += <$key_ty>::try_from(buffer.len()).unwrap();
                    }

                    // Need to copy the remainder bytes to the front of the buffer and
                    // set the offset so that they're used on the next turn around
                    buffer.copy_within(num_keys_read.., 0);
                    num_bytes_in_buffer -= num_keys_read * mem::size_of::<$key_ty>();
                }
            }

            assert_eq!(
                size, num_keys,
                "dataset size recorded in file should match the number of keys read"
            );

            Ok(())
        }
    };
}

generate_load_sosd_dataset!(load_sosd_u64_dataset, &'a [u64], u64);
generate_load_sosd_dataset!(load_sosd_u32_dataset, &'a [u32], u32);

/// Read only the element count from an SOSD u64 dataset without loading keys.
///
/// SOSD files begin with a u64 that records the number of keys in the file.
pub fn sosd_u64_dataset_size(path: &Path) -> io::Result<usize> {
    let mut file = OpenOptions::new().read(true).open(path)?;
    let mut buf = [0u8; mem::size_of::<u64>()];
    file.read_exact(&mut buf)?;
    Ok(u64::from_ne_bytes(buf) as usize)
}
