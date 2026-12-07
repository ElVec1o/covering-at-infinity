#!/bin/bash
# builds every generator, checker and tool into bin/
set -e
R=$(cd "$(dirname "$0")/.." && pwd); mkdir -p "$R/bin"; cd "$R"
for f in gen_pl gen_sc gen_slab gen_n5 gen_n5_fast; do cc -O2 -o bin/$f code/gen/$f.c -lm; done
for f in v2core v2core_h v2core_d v2core_sc v2core_sc_h v2n5; do cc -O2 -o bin/$f code/check/$f.c; done
for f in verify_core verify_core_h verify_sc verify_sc_h verify_n5; do rustc -O -C overflow-checks=on -o bin/${f}_oc code/check/$f.rs; done
cc -O2 -o bin/witness code/tools/witness.c
rustc -O -C overflow-checks=on -o bin/eval_points code/tools/eval_points.rs
cc -O2 -o bin/mut code/tools/mut.c
gzip -dc data/certs/dil4_K0_J123_mu0.bin.gz > bin/dil4_K0_J123_mu0.bin
echo BUILD OK
