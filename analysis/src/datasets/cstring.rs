use std::{
    ffi::CString,
    fs::OpenOptions,
    io::{self, Read},
    iter,
    path::Path,
    vec,
};

use super::{Consume, BUFFER_SIZE_BYTES};

/// Count the number of C-strings (null bytes) in a cstring dataset file.
pub fn cstring_dataset_count(path: &Path) -> io::Result<usize> {
    let mut file = OpenOptions::new().read(true).open(path)?;
    let mut buf = [0u8; BUFFER_SIZE_BYTES];
    let mut count = 0;
    loop {
        let n = file.read(&mut buf)?;
        if n == 0 {
            break;
        }
        count += memchr::memchr_iter(b'\0', &buf[..n]).count();
    }
    Ok(count)
}

/// This function will read a c-style string dataset from the given path and
/// write it into the given sink.
pub fn load_cstring_dataset<C>(path: &Path, mut sink: C) -> Result<(), io::Error>
where
    C: for<'a> Consume<CollectedCStrings<'a>>,
{
    let mut file = OpenOptions::new().read(true).open(path)?;
    file.lock_shared()?;
    let mut buffer = [0u8; BUFFER_SIZE_BYTES];

    let mut collector = CStringCollector::new();
    loop {
        let num_bytes_read = file.read(&mut buffer)?;
        if num_bytes_read == 0 {
            break;
        }

        collector.consume_bytes(&buffer[..num_bytes_read]);
        sink.consume(collector.values());
    }

    Ok(())
}

/// TODO
#[derive(Debug)]
pub struct CollectedCStrings<'c> {
    sample: &'c mut Vec<Vec<u8>>,
}

impl<'c> IntoIterator for CollectedCStrings<'c> {
    type IntoIter = iter::Map<vec::Drain<'c, Vec<u8>>, fn(Vec<u8>) -> CString>;
    type Item = CString;

    fn into_iter(self) -> Self::IntoIter {
        self.sample
            .drain(..)
            .map(|v| CString::from_vec_with_nul(v).unwrap())
    }
}

#[derive(Debug)]
struct CStringCollector {
    strings: Vec<Vec<u8>>,
    unterminated_bytes: Vec<u8>,
}

impl CStringCollector {
    /// Create a new collector which will assemble [`CString`]s from multiple
    /// batches of bytes.
    fn new() -> Self {
        Self {
            strings: Vec::new(),
            unterminated_bytes: Vec::new(),
        }
    }

    fn values(&mut self) -> CollectedCStrings<'_> {
        CollectedCStrings {
            sample: &mut self.strings,
        }
    }

    fn consume_bytes(&mut self, batch: &[u8]) {
        let mut null_byte_offsets = memchr::memchr_iter(b'\0', batch);

        let mut last_null_offset = None;
        while let Some(current_null_offset) = null_byte_offsets.next() {
            let new_string = match last_null_offset {
                Some(last_null_offset) => {
                    let len = current_null_offset - last_null_offset;
                    let mut string = Vec::with_capacity(len);
                    string.extend_from_slice(&batch[(last_null_offset + 1)..=current_null_offset]);
                    string
                },
                None => {
                    let len = (current_null_offset + 1) + self.unterminated_bytes.len();
                    let mut string = Vec::with_capacity(len);
                    string.append(&mut self.unterminated_bytes);
                    string.extend_from_slice(&batch[..=current_null_offset]);
                    string
                },
            };

            self.strings.push(new_string);
            last_null_offset = Some(current_null_offset);
        }

        match last_null_offset {
            Some(last_offset) => {
                self.unterminated_bytes
                    .extend_from_slice(&batch[(last_offset + 1)..]);
            },
            None => {
                // Loop did not run
                self.unterminated_bytes.extend_from_slice(batch);
            },
        }
    }
}

#[cfg(test)]
mod tests {
    use std::{ffi::CStr, sync::LazyLock};

    use fastrand::Rng;

    use super::{Consume, *};
    use crate::datasets::ReservoirSample;

    #[test]
    fn reservoir_sampling() {
        let mut rng = Rng::with_seed(0);
        let mut sampler = ReservoirSample::<'_, u32>::new(&mut rng, 10);

        (&mut sampler).consume([0, 1, 2, 3, 4]);
        (&mut sampler).consume([5, 6, 7, 8, 9]);

        assert_eq!(sampler.sample, &[0, 1, 2, 3, 4, 5, 6, 7, 8, 9]);

        (&mut sampler).consume([10, 11, 12, 13, 14]);

        assert_eq!(sampler.sample, &[14, 12, 2, 13, 4, 5, 10, 7, 8, 9]);

        (&mut sampler).consume([15, 16, 17, 18, 19]);

        assert_eq!(sampler.sample, &[14, 12, 2, 13, 15, 17, 10, 7, 8, 9]);

        (&mut sampler).consume([20, 21, 22, 23, 24, 25]);

        assert_eq!(sampler.sample, &[14, 12, 2, 13, 15, 17, 23, 20, 8, 9]);

        for _ in 0..10000 {
            (&mut sampler).consume([111111]);
        }

        assert_eq!(
            sampler.sample,
            &[111111, 111111, 111111, 111111, 111111, 111111, 111111, 111111, 111111, 111111]
        );
    }

    #[test]
    fn reservoir_sampling_small() {
        let mut rng = Rng::with_seed(0);
        let mut sampler = ReservoirSample::<'_, u32>::new(&mut rng, 2);

        (&mut sampler).consume([
            0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
            24, 25,
        ]);

        assert_eq!(sampler.sample, &[18, 5]);
    }

    static CSTRING_DATASET: LazyLock<Vec<u8>> = LazyLock::new(|| {
        let mut bytes = vec![];

        for str in [
            c"",
            c"hello",
            c"goodbye",
            c"Aute quis amet cillum non sunt eu reprehenderit.",
            c"www.wikidata.org/wiki/Q97463182",
            c"opac.kbr.be/Library/doc/AUTHORITY/14238583/cisneros-henry-g",
            c"marissa-cooper.tumblr.com/post/707158399165628416/tvandfilm-abbott-elementary-s02e13-fundraiser",
            c"www.flickr.com/photos/minglemediatv/6900789889",
            c"www.upress.umn.edu/test-division/mmpi-2/mmpi-2-faqs",
            c"www.nytimes.com/1946/08/05/archives/800-news-publishers-to-meet.html",
            c"glebbahmutov.com/blog/tags/circle/",
            c"en.wikipedia.org/wiki/File:Perforated-paper.jpg",
            c"support.apple.com/ro-ro/guide/iphone/iphe867dc99c/12.0/ios/12.0",
            c"en.wikipedia.org/wiki/File:Hagestein_bij_Vianen.jpg",
        ] {
            bytes.extend_from_slice(str.to_bytes_with_nul());
        }

        bytes
    });

    #[test]
    fn cstring_reservoir_sample_single() {
        for idx_a in 0..(CSTRING_DATASET.len() - 1) {
            for idx_b in (idx_a + 1)..CSTRING_DATASET.len() {
                check(
                    &CSTRING_DATASET,
                    idx_a,
                    idx_b,
                    [c"opac.kbr.be/Library/doc/AUTHORITY/14238583/cisneros-henry-g"],
                );
            }
        }
    }

    #[test]
    fn cstring_reservoir_sampling_all() {
        for idx_a in 0..(CSTRING_DATASET.len() - 1) {
            for idx_b in (idx_a + 1)..CSTRING_DATASET.len() {
                check(
                    &CSTRING_DATASET,
                    idx_a,
                    idx_b,
                    [
                        c"",
                        c"hello",
                        c"goodbye",
                        c"Aute quis amet cillum non sunt eu reprehenderit.",
                        c"www.wikidata.org/wiki/Q97463182",
                        c"opac.kbr.be/Library/doc/AUTHORITY/14238583/cisneros-henry-g",
                        c"marissa-cooper.tumblr.com/post/707158399165628416/tvandfilm-abbott-elementary-s02e13-fundraiser",
                        c"www.flickr.com/photos/minglemediatv/6900789889",
                        c"www.upress.umn.edu/test-division/mmpi-2/mmpi-2-faqs",
                        c"www.nytimes.com/1946/08/05/archives/800-news-publishers-to-meet.html",
                        c"glebbahmutov.com/blog/tags/circle/",
                        c"en.wikipedia.org/wiki/File:Perforated-paper.jpg",
                        c"support.apple.com/ro-ro/guide/iphone/iphe867dc99c/12.0/ios/12.0",
                        c"en.wikipedia.org/wiki/File:Hagestein_bij_Vianen.jpg",
                    ],
                );
            }
        }
    }

    #[test]
    fn cstring_reservoir_sampling_not_all() {
        for idx_a in 0..(CSTRING_DATASET.len() - 1) {
            for idx_b in (idx_a + 1)..CSTRING_DATASET.len() {
                check(
                    &CSTRING_DATASET,
                    idx_a,
                    idx_b,
                    [
                        c"www.upress.umn.edu/test-division/mmpi-2/mmpi-2-faqs",
                        c"hello",
                        c"www.nytimes.com/1946/08/05/archives/800-news-publishers-to-meet.html",
                        c"en.wikipedia.org/wiki/File:Perforated-paper.jpg",
                    ],
                );
            }
        }
    }

    fn check<const M: usize>(
        all_bytes: &[u8],
        idx_a: usize,
        idx_b: usize,
        expected_strs: [&CStr; M],
    ) {
        let call_id = format!("call ID: {idx_a}, {idx_b}");

        let chunk_a = &all_bytes[..idx_a];
        let chunk_b = &all_bytes[idx_a..idx_b];
        let chunk_c = &all_bytes[idx_b..];

        let mut rng = Rng::with_seed(0);
        let mut collector = CStringCollector::new();
        let mut sampler = ReservoirSample::new(&mut rng, M);

        collector.consume_bytes(chunk_a);
        sampler.consume_owned(collector.values());
        collector.consume_bytes(chunk_b);
        sampler.consume_owned(collector.values());
        collector.consume_bytes(chunk_c);
        sampler.consume_owned(collector.values());

        assert_eq!(sampler.into_sample(), expected_strs, "{call_id}");
    }
}
