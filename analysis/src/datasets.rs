//! This module has logic for loading different benchmark dataset.

use std::{cmp, ffi::CString, fmt, str::FromStr};

use fastrand::Rng;

mod cstring;
mod sosd;

pub use self::{
    cstring::{cstring_dataset_count, load_cstring_dataset, CollectedCStrings},
    sosd::{load_sosd_u32_dataset, load_sosd_u64_dataset, sosd_u64_dataset_size},
};

/// An enum representing the kind of benchmark dataset
#[derive(Debug, Copy, Clone, PartialEq, Eq, Hash)]
pub enum DatasetKind {
    /// An SOSD dataset composed of fixed-size u64 keys
    SosdU64,
    /// A dataset composed of string terminated by null-bytes
    CString,
}

impl DatasetKind {
    pub fn to_str(self) -> &'static str {
        match self {
            DatasetKind::SosdU64 => "sosd-u64",
            DatasetKind::CString => "cstring",
        }
    }
}

impl FromStr for DatasetKind {
    type Err = anyhow::Error;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Ok(match s {
            "sosd-u64" => Self::SosdU64,
            "cstring" => Self::CString,
            other => anyhow::bail!("Unknown dataset kind [{other}]"),
        })
    }
}

impl fmt::Display for DatasetKind {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        <str as fmt::Display>::fmt(self.to_str(), f)
    }
}

const BUFFER_SIZE_BYTES: usize = 4096 * 8;

/// TODO
pub trait Consume<E> {
    /// TODO
    fn consume(&mut self, batch: E);
}

impl<F> Consume<&[u64]> for F
where
    F: FnMut(&[u64]),
{
    #[inline]
    fn consume(&mut self, batch: &[u64]) {
        (self)(batch)
    }
}

impl<F> Consume<&[u32]> for F
where
    F: FnMut(&[u32]),
{
    #[inline]
    fn consume(&mut self, batch: &[u32]) {
        (self)(batch)
    }
}

#[derive(Debug)]
pub struct ReservoirSample<'r, E> {
    rng: &'r mut Rng,
    sample: Vec<E>,
    target_sample_size: usize,
    seen_values: usize,
}

impl<'r, E> ReservoirSample<'r, E> {
    /// Create a new [`Consume`] instance which will sample
    pub fn new(rng: &'r mut Rng, target_sample_size: usize) -> Self {
        Self {
            rng,
            sample: Vec::with_capacity(target_sample_size),
            target_sample_size,
            seen_values: 0,
        }
    }

    /// TODO
    pub fn into_sample(self) -> Vec<E> {
        self.sample
    }

    fn consume_owned<IT>(&mut self, batch: impl IntoIterator<IntoIter = IT>)
    where
        IT: ExactSizeIterator<Item = E>,
    {
        let mut batch_iter = batch.into_iter();
        let batch_size = batch_iter.len();

        if self.sample.len() < self.target_sample_size {
            let to_add = cmp::min(self.target_sample_size - self.sample.len(), batch_size);

            self.sample.extend(batch_iter.by_ref().take(to_add));
            self.seen_values += to_add;
        }

        if batch_iter.len() == 0 {
            return;
        }

        // Else start sampling
        debug_assert_eq!(self.sample.len(), self.target_sample_size);

        for elem in batch_iter {
            let new_idx = self.rng.usize(0..self.seen_values);
            if new_idx < self.sample.len() {
                self.sample[new_idx] = elem;
            }
            self.seen_values += 1;
        }
    }

    fn consume_slice(&mut self, batch: &[E])
    where
        E: Copy,
    {
        let batch_size = batch.len();

        let offset = if self.sample.len() < self.target_sample_size {
            let to_add = cmp::min(self.target_sample_size - self.sample.len(), batch_size);

            self.sample.extend_from_slice(&batch[..to_add]);
            self.seen_values += to_add;

            to_add
        } else {
            0
        };

        if batch_size == offset {
            return;
        }

        // Else start sampling

        debug_assert_eq!(self.sample.len(), self.target_sample_size);

        for elem in &batch[offset..] {
            let new_idx = self.rng.usize(0..self.seen_values);
            if new_idx < self.sample.len() {
                self.sample[new_idx] = *elem;
            }
            self.seen_values += 1;
        }
    }
}

impl<'r, E> Consume<&[E]> for &mut ReservoirSample<'r, E>
where
    E: Copy,
{
    fn consume(&mut self, batch: &[E]) {
        self.consume_slice(batch);
    }
}

impl<'r, E> Consume<Vec<E>> for &mut ReservoirSample<'r, E> {
    fn consume(&mut self, batch: Vec<E>) {
        self.consume_owned(batch);
    }
}

impl<'r, E, const SIZE: usize> Consume<[E; SIZE]> for &mut ReservoirSample<'r, E> {
    fn consume(&mut self, batch: [E; SIZE]) {
        self.consume_owned(batch);
    }
}

impl<'r, 'c> Consume<CollectedCStrings<'c>> for &mut ReservoirSample<'r, CString> {
    fn consume(&mut self, batch: CollectedCStrings<'c>) {
        self.consume_owned(batch);
    }
}
