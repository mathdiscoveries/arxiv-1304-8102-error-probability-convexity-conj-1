# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact and quadrature computations for Loyka-Kostina-Gagnon refutation. | Section 7 | 1 s |
| `paper/figures/make_figures.py` | Generate 300-DPI publication figures for Loyka-Kostina-Gagnon Conjecture 1 refutation. | Section 7 | 2 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
The timed runs used Python 3.11.2.
The Python import scan found matplotlib, numpy.

These files belong to the edition 2026-12-30-v6 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `db90ea43dd3cca7ea8608df196615adec9b59df12d43d494c535eae6b6a2b473`; of this copy: `0c1541994924d0879e08b57da576738eb742ebdb2bce38a50f8c46a0676bf18e`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
- `compute.py`: the descriptions are those of the corrected paper; the code is the same. SHA-256 of the original: `fa40ca14274312c2358fa3623e0e1cebde66d83d90995dcd45b50b720441bf91`; of this copy: `03ca5442821383d69d8b85eed08f2eb5c3bbe3bca31a7a47e10d3a93de2fc7f1`.
