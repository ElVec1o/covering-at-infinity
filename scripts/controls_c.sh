#!/bin/bash
R=$(cd "$(dirname "$0")/.." && pwd); B=$R/bin; T=$R/out/ctl_c
# overrides: V1=, V2= (verifier binaries), T= (work dir), SEED= (corruption offsets; fixed so two runs can be diffed)
G=$B/gen_sc; M=$B/mut; V1=${V1:-$B/verify_sc_oc}; V2=${V2:-$B/v2core_sc}; T=${WORK:-$T}; mkdir -p $T; RANDOM=${SEED:-12345}
SC="5 0 1 0.019643 30 --x0 --root 2=1:9.6 --maxdepth 150 --wx 1 --wo 0.3 --vsl 2.0 --tsl 1.15 --tmax 10"
A2="--n 5 --K 0 --J 1 --E 30 --mun 147640574 --flags 2 --rif 2 --root sc4 --quiet"
both(){ echo "  v1: $($V1 $1 2>&1 | tail -1 | cut -c1-170) [rc=$($V1 $1 >/dev/null 2>&1; echo $?)]"; echo "  v2: $($V2 $2 $1 2>&1 | tail -1 | cut -c1-170) [rc=$($V2 $2 $1 >/dev/null 2>&1; echo $?)]"; }
$G $SC --nodecap 300000 -o $T/c_base.bin 2>/dev/null
echo "### base: valid prefix, node cap (residue marks): expect INCOMPLETE"; both $T/c_base.bin "$A2"
for u in 1 3 4 5; do echo "### unsound $u: expect REJECT"; $G $SC --seccap 15 --unsound $u -o $T/c_u$u.bin 2>/dev/null; both $T/c_u$u.bin "$A2"; done
echo "### flag X0 removed (flags byte 2 -> 0; phases would be free): expect REJECT or INCOMPLETE, never ACCEPT"
$M 17 0 < $T/c_base.bin > $T/c_f.bin; both $T/c_f.bin "--n 5 --K 0 --J 1 --E 30 --mun 147640574 --rif 2 --root sc4 --quiet"
echo "### same, v2 told to expect flags 2"; both $T/c_f.bin "$A2"
echo "### level raised to 1/6+1e-4 (mu=0.0239), 20 s: expect INCOMPLETE"
$G 5 0 1 0.0239 30 --x0 --root 2=1:9.6 --maxdepth 150 --wx 1 --wo 0.3 --vsl 2.0 --tsl 1.15 --tmax 10 --seccap 20 -o $T/c_hi.bin 2>/dev/null; both $T/c_hi.bin "--n 5 --K 0 --J 1 --E 30 --flags 2 --rif 2 --quiet"
echo "### wrong level expectation (v2 --mun 0 on the valid base stream): expect REJECT header"; both $T/c_base.bin "--n 5 --K 0 --J 1 --E 30 --mun 0 --flags 2 --rif 2 --root sc4 --quiet"
echo "### wrong root: root omega_2 <= 12 instead of 9.6: expect REJECT (v2 root check)"
$G 5 0 1 0.019643 30 --x0 --root 2=1:12 --maxdepth 150 --wx 1 --wo 0.3 --vsl 2.0 --tsl 1.15 --tmax 10 --nodecap 100000 -o $T/c_root.bin 2>/dev/null; both $T/c_root.bin "$A2"
echo "### J={1} on Dil_4 level (n=4) at J declared {1}: expect INCOMPLETE"
$G 4 0 1 0.019643 30 --maxdepth 150 --wx 1 --wo 0.3 --seccap 15 -o $T/c_j1.bin 2>/dev/null; both $T/c_j1.bin "--n 4 --K 0 --J 1 --E 30 --mun 147640574 --rif 2 --root dil4 --quiet"
echo "### Dil_4 stream given to --root sc4: expect REJECT"
$G 4 0 1,2,3 0.019643 30 --maxdepth 150 --wx 1 --wo 0.3 --vsl 2.0 --tsl 1.15 --tmax 10 --nodecap 100000 -o $T/c_d4.bin 2>/dev/null; both $T/c_d4.bin "$A2"
echo "### truncated"; head -c 500000 $T/c_base.bin > $T/c_tr.bin; both $T/c_tr.bin "$A2"
echo "### 60 single-byte corruptions of base prefix"
SZ=$(stat -f %z $T/c_base.bin); r1=0;r2=0;dis=0
for i in $(seq 1 60); do off=$(( (RANDOM*32768+RANDOM) % SZ )); $M $off 255 < $T/c_base.bin > $T/c_t.bin
 $V1 $T/c_t.bin 2>&1 | grep -q REJECT; a=$((1-$?)); $V2 $A2 $T/c_t.bin 2>&1 | grep -q REJECT; b=$((1-$?)); r1=$((r1+a)); r2=$((r2+b)); [ $a -ne $b ] && dis=$((dis+1)); done
echo "  of 60: v1 rejected $r1, v2 rejected $r2, disagreements $dis"
rm -f $T/c_*.bin; echo DONE
