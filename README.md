# Covering at infinity and bounded lonely times for seven runners

Manuscript, Lean source and certificate programs. Author: Vico Bonfioli (GitHub: ElVec1o).
Licence: CC-BY-4.0.

## What is claimed, and on what basis

The paper (`paper/paper.pdf`) states precisely what each result rests on (its dependency table). In short:

- Effective covering at infinity from one dimension down (Theorem C: a speed ratio of at least
  ((d+1)(d+2)/2)^d is covered in N_{d-1} rounds): proved in Lean 4 (`lean/`). The method is that of Tao, of
  Malikiosis-Santos-Schymura, of Allikvere and of Yi-Gill-Bu (arXiv 2610.40694); what is added is control of the round.
- Smaller explicit exceptional sets (sum of ratios at least 2699, 61090, 1587599 for d = 4, 5, 6): written proof;
  d = 5 and 6 also use computer-assisted inputs.
- N_d >= 2 for 4 <= d <= 12, and one round does not suffice at infinity for d = 7, 9, 12: proved in Lean 4 from
  explicit points (d = 4, 5 of the first statement are Rifford's).
- N_5 = 2, and one round outside an explicit set for d = 5: computer-assisted (N_5 >= 2 is Rifford's).
- The finiteness criterion for N_d, its explicit bound (assuming N_j <= N for all j < d), and an elementary
  below-critical-level bound: written proofs. Added in version 1.0.3: a finiteness criterion of the same form, with a
  weaker hypothesis (the conjecture for fewer speeds), was stated earlier by A. Henriksson, *Boundary phase orders and a
  finite test for timely loneliness*, 2 December 2026, doi 10.5281/zenodo.24752118, which versions 1.0.0 to 1.0.2 did not
  cite; the paper now compares the two (after Theorem 20).
- N_6 <= 10^87: conditional on a classification of the tight sets of seven speeds (T7), announced in unrefereed work
  and not verified in this repository. Update (version 1.0.2): (T7) is proved in Lean 4 in our later repository
  seven-speeds-lean (doi 10.5281/zenodo.25056050), and N_5 = 2 and N_6 = 2 are Lean-verified in rifford-n5-lean
  (doi 10.5281/zenodo.25022471) and rifford-n6 (doi 10.5281/zenodo.25103754); none of this is in this repository, and the
  deduction of the N_6 bound from (T7) is still a written proof.

**AI disclosure.** An AI system (Claude, Anthropic) produced the proofs, programs and computations; the questions
and research directions came from the author. Only Theorem C, its corollary and the lower-bound statements for
4 <= d <= 12 are checked by the Lean kernel. The other written proofs have not been read by an independent human
referee, and no human review of the verifier source code has been made.

## Layout

| path | content |
|---|---|
| `paper/` | manuscript, TeX and PDF |
| `lean/` | `LRSpectrumFull/CoveringAtInfinity.lean`, `LRSpectrumFull/CoveringEffective.lean` and a Lake project (Lean v4.30.0, Mathlib `c5ea00351c28e24afc9f0f84379aa41082b1188f`) |
| `code/gen/` | certificate generators (C) |
| `code/check/` | certificate checkers (Rust and C) |
| `code/tools/` | `witness.c` (the point showing N_5 >= 2), `constants.py` (small exact checks of constants quoted in the paper, including the two finite checks), `mut.c` (byte patcher for the controls) |
| `code/tools/eval_points.rs` | exact one-round level of the points of the paper (integer arithmetic) |
| `data/points/` | the points and the expected output of the evaluator |
| `scripts/` | build, regeneration, tiling checks, damaged-input controls |
| `data/core/`, `data/n5/` | slab manifests, slab lists, checker logs of the original runs |
| `data/d_c/expected.tsv` | leaf counts and stream hashes of D, C1, C2 |
| `data/certs/` | one stored stream, the second D[0,0,0] tree (gzip, 1.6 MB; 14 MB unpacked) |

`SHA256SUMS` lists every file; check with `shasum -a 256 -c SHA256SUMS`.

## Requirements

A C compiler, `rustc`, `bash`, `shasum`, `awk`, `gzip`. The original and the reproduction runs used Apple clang
21.0.0 and rustc 1.96.0 on macOS (arm64). The checkers use only integer arithmetic. The generators search with
floating point: on another compiler or architecture they may emit a different, equally checkable tree. In that case
the scripts report `FAIL-HASH` or `FAIL-MANIFEST`; look at the checker exit codes (`v1=0 v2=0`) to see whether the
certificate itself was accepted. This has not been tried on any other platform.

Large streams are piped from the generator into both checkers and `shasum`; they are never stored. Memory use of a
run is small (under 800 MB). The run scripts do not impose a memory limit; wrap them in one if you want it.

## Reproduction

    scripts/build.sh                   # everything into bin/
    scripts/tilecheck_core.sh          # shipped CORE logs tile [S, ceil(12S/5)], S = 7*2^30
    scripts/tilecheck_n5.sh            # shipped logs of s2..s6, omA, omB, zf tile the required ranges
    scripts/tilecheck_core_mustfail.sh # damaged copies of the logs must be refused
    scripts/tilecheck_n5_mustfail.sh
    bin/witness                        # the point behind N_5 >= 2
    bin/eval_points | diff - data/points/eval_points.expected   # one-round levels; no output means equal
    python3 -I code/tools/constants.py # exact rational checks (Python 3, seconds)
    scripts/run_d_c.sh                 # D (six lists), stored D tree, C1, C2 (run_d.sh: D only)
    scripts/run_n5.sh                  # all 87 slabs (or name some: run_n5.sh s2_00 zf_00)
    scripts/run_core.sh                # all 28 CORE slabs (or name some: run_core.sh 27)

Every run script ends with `RUN PASS` or `RUN FAIL`. PASS means: generator and both checkers exit 0, the two
checkers report equal counts, and counts and stream SHA-256 equal the recorded ones.

Regenerated logs go to `out/`. To run the tiling checks on them after a full run:

    scripts/tilecheck_core.sh out/core/slab_logs
    scripts/tilecheck_n5.sh out/n5/slab_logs out/n5/manifest.tsv

The second argument of `tilecheck_core.sh` stays at the shipped manifest: the CORE check also requires each
regenerated range and count to equal it.

Delete `out/` before repeating a full run, so that the manifests there are not appended twice.

### Expected size and time

| step | stream size | time |
|---|---|---|
| `run_d_c.sh` | about 1.9 GB piped | about 11 minutes |
| `run_n5.sh` (all) | about 47 GB piped | about 16 core-hours; the slowest slab (`zf_39`) about 2 hours |
| `run_core.sh` (all) | about 60 GB piped | about 5 hours wall time |

Measured in a reproduction run on a clean copy (Apple silicon, 10 cores, 24 GB; one certificate at a time; all
hashes matched):

| certificate | stream | seconds |
|---|---|---|
| D, six lists | 13 to 460 MB each | 1 to 32 each |
| C1 / C2 | 77 / 337 MB | 28 / 534 |
| N_5 slabs `s2_00`, `s3_00`, `omA_00`, `omB_00`, `omB_05` | up to 12 MB | 4 or less each |
| N_5 slabs `zf_00` / `s6_03` | 137 / 242 MB | 30 / 241 |
| CORE slab 27 | 504 MB | about 245 |

Peak memory sampled by the watchdog over that run: 89 MB.

Expected hashes: `data/d_c/expected.tsv`; column 13 of `data/n5/manifest.tsv`; the `sha256=` field of
`data/core/manifest_J1K1.tsv`. The two manifests themselves have the SHA-256 values printed in the paper:

    c96e1f5e89b86fb6a4b37606674c455dcf9a63899cd1af08149419d1bb28de1c  data/core/manifest_J1K1.tsv
    0bcbf5451a86b38aace176780cc21ca1fe28087f596d63b6b7ecf3fbe59e5ea6  data/n5/manifest.tsv

The source hashes printed in the paper are those of the files in `code/check/`.

### Controls (damaged inputs)

    scripts/controls_d.sh      # patched D streams: each must print REJECT
    scripts/controls_n5.sh     # only the first, valid, case may be accepted
    scripts/controls_c.sh      # expected verdict printed above each case
    scripts/controls_core.sh   # expected verdict printed above each case

These scripts print verdicts to be read; they do not return a single pass/fail code. Some random byte corruptions
fall in slack or unread bytes and are accepted. A damaged input that still describes a true statement can also be
accepted.

### Lean

    cd lean
    lake exe cache get      # fetches prebuilt Mathlib
    lake build LRSpectrumFull.CoveringEffective

Build only this target (it builds `CoveringAtInfinity` first). Expected output includes `depends on axioms:
[propext, Classical.choice, Quot.sound]` for `theoremC`, `coveringAtInfinity_of_riffordN`,
`coveringAtInfinity_compact`, `riffordN_one`, `coveringAtInfinity_two`, `theoremC_effective`,
`coveringEffective`, `coveringEffective_of_riffordN`, `coveringEffective_two`, `two_le_riffordN`,
`not_oneRound_seven`, `not_oneRound_nine`, `not_oneRound_twelve`, `level_six`. No `sorry`, no `native_decide`.

Peak memory observed against prebuilt Mathlib: about 6 GB, about a minute per file. On 8 December 2026 the
`lake build` line above was run on a clean copy of `lean/`, with the network blocked and a copy of an existing
Mathlib build in `lean/.lake/packages`; it built both files and reported the axioms listed. The fetch step
`lake exe cache get` has not been tried from this project.

## Notes on the shipped logs and sources

- In the `data/n5/slab_logs/*.v1` and `*.v2` files, the directory part of the echoed command line (`CMD:` /
  `V2 CMD:`) has been removed. Nothing else in the logs was changed.
- The CORE logs do not echo their command line; that `v2core` was run with `--root core` rests on the driver, and
  `scripts/run_core.sh` passes the same options.
- Source comments are as used and may refer to working-directory names of the development tree.
- Slabs `zf_00` to `zf_33` were produced by `gen_n5_fast.c`, the others by `gen_n5.c`. Soundness does not depend on
  the generator.
- The shipped N_5 `omB` slabs extend to `13S`, which is what the case split needs; `omA` extends further than needed.

## Citation and licence

CC-BY-4.0, author Vico Bonfioli. Any reuse of this repository or of part of it, including the Lean code and
adaptations or ports of it, requires attribution in the form given in [`NOTICE.md`](NOTICE.md):

> Vico Bonfioli, *Covering at infinity and bounded lonely times for seven runners*, Zenodo, https://doi.org/10.5281/zenodo.24953579. Source: https://github.com/ElVec1o/covering-at-infinity.

Anyone who uses or reproves a result stated here is asked to cite it in the same form.
