#!/bin/bash
# certificates D (six pair lists), the stored second D[0,0,0] tree, C1 and C2.  usage: run_d_c.sh [tag ...]   (default: all)
# PASS = generator and both checkers exit 0, leaf count and stream SHA-256 equal data/d_c/expected.tsv.
. "$(dirname "$0")/lib.sh"; L=$R/out/d_c; fail=0
SC="--maxdepth 150 --wx 1 --wo 0.3 --vsl 2.0 --tsl 1.15 --tmax 10 --samp 1"
one() {
  local T=$1 t0=$(date +%s)
  case $T in
    kl000) set -- 0 0,0,0 0.3 1;;   kl100) set -- 1 1,0,0 0.6 5;;   kl110) set -- 1 1,1,0 0.6 21;;
    kl111) set -- 1 1,1,1 0.6 85;;  kl112) set -- 2 1,1,2 0.6 149;; kl122) set -- 2 1,2,2 0.6 165;;
  esac
  case $T in
    kl*) V1=("$B/verify_core_h_oc" -); V2=("$B/v2core_d" --n 4 --K $1 --J 1,2,3 --E 30 --mun 0 --rif 1 --flags $4 --root dil -)
         stream $L $T "$B/gen_pl" 4 $1 1,2,3 0 30 --maxdepth 90 --seccap 600 --wx 1 --wo $3 --unb 0.07 --viab 1.3 --res 6 --resneg 20 --samp 2 --kl $2 -o - ;;
    d00) V1=("$B/verify_core_h_oc" -); V2=("$B/v2core_d" --n 4 --K 0 --J 1,2,3 --E 30 --mun 0 --rif 1 --flags 0 --root dil -)
         stream $L $T cat "$B/dil4_K0_J123_mu0.bin" ;;
    c1)  V1=("$B/verify_sc_oc" -); V2=("$B/v2core_sc" --n 4 --K 0 --J 1,2,3 --E 30 --mun 147640574 --rif 2 --root dil4 -)
         stream $L $T "$B/gen_sc" 4 0 1,2,3 0.019643 30 $SC -o - ;;
    c2)  V1=("$B/verify_sc_oc" -); V2=("$B/v2core_sc" --n 5 --K 0 --J 1 --E 30 --mun 147640574 --flags 2 --rif 2 --root sc4 -)
         stream $L $T "$B/gen_sc" 5 0 1 0.019643 30 --x0 --root 2=1:9.6 $SC -o - ;;
    *) echo "unknown tag $T"; fail=1; return;;
  esac
  local want=$(awk -F'\t' -v t=$T '$1==t{print $3}' "$R/data/d_c/expected.tsv")
  local wl=$(awk -F'\t' -v t=$T '$1==t{print $2}' "$R/data/d_c/expected.tsv")
  local l2=$(field "$(grep '^V2 TOTAL' $L/$T.v2)" leaves) l1=$(field "$(grep '^VERIFIED-STRUCTURE' $L/$T.v1)" leaves)
  local res=PASS
  [ "$G$R1$R2" = 000 ] || res=FAIL-EXIT
  [ "$l1" = "$wl" ] && [ "$l2" = "$wl" ] || res=$res/FAIL-LEAVES
  [ "$SHA" = "$want" ] || res=$res/FAIL-HASH
  echo "$T gen=$G v1=$R1 v2=$R2 leaves=$l2 bytes=$BYTES sec=$(($(date +%s)-t0)) sha256=$SHA $res"
  [ $res = PASS ] || fail=1
}
[ $# -gt 0 ] || set -- kl000 kl100 kl110 kl111 kl112 kl122 d00 c1 c2
for t in "$@"; do one $t; done
[ $fail = 0 ] && echo "RUN PASS" || echo "RUN FAIL"; exit $fail
