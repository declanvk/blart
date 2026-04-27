use std::{
    fs::OpenOptions,
    io::{BufRead, BufReader, BufWriter, Write},
    path::PathBuf,
};

use anyhow::Context;

/// Take a delimited string dataset from file and write it into a new file with
/// the delimiters as null bytes.
#[derive(Debug, argh::FromArgs)]
struct Args {
    /// print verbose logging to stderr
    #[argh(switch, short = 'v')]
    verbose: bool,

    /// file path location of the input dataset
    #[argh(positional)]
    input: PathBuf,

    /// path of output file
    #[argh(positional)]
    output: PathBuf,
}

const DELIMITER: u8 = b'\n';

fn main() -> anyhow::Result<()> {
    let args: Args = argh::from_env();
    let verbose = args.verbose;

    if verbose {
        eprintln!("{args:?}");
    }

    let input_file = OpenOptions::new()
        .read(true)
        .open(args.input)
        .context("opening input file")?;
    let mut reader = BufReader::new(input_file);

    let output_file = OpenOptions::new()
        .create(true)
        .truncate(true)
        .write(true)
        .open(args.output)
        .context("opening output file")?;
    let mut writer = BufWriter::new(output_file);

    let mut word_buf = Vec::new();
    let mut word_counter = 0;
    loop {
        let num_bytes = reader
            .read_until(DELIMITER, &mut word_buf)
            .context("reading until from input")?;

        if num_bytes == 0 {
            // At EOF
            break;
        }

        if word_buf.last().map(|b| *b == DELIMITER).unwrap_or(false) {
            word_buf.pop();
        }

        if word_buf.contains(&b'\0') {
            anyhow::bail!(
                "Word '{word_buf:?}' ({word_counter}th in input delimited by {DELIMITER}) has an \
                 interior null byte"
            )
        }
        word_buf.push(b'\0');

        writer
            .write_all(&word_buf)
            .context("writing word to output")?;

        word_buf.clear();
        word_counter += 1;
    }

    Ok(())
}
