#!/bin/bash
# tilecheck_core.sh [SLAB_LOG_DIR [MANIFEST]] : the omega_2 ranges that the VERIFIERS reported (slab_NN.v2) must tile [S, ceil(12S/5)] exactly (S = 7*2^30).
# Per slab: .v2 holds exactly one certificate (certs=1), V2 ACCEPT, header n=5 K=1 J={1..5} E=30 mun=0 flags=0 RIF2, residues=0;
# .v1 holds certs=1, ACCEPT, and the same node/leaf counts.  The manifest is only cross-checked (range and counts must equal the logs).
# The logs predate the command-line echo: that v2core got --root core rests on the driver (scripts/run_core.sh). Exit 0 iff all passes.
R=$(cd "$(dirname "$0")/.." && pwd)
D=${1:-$R/data/core/slab_logs}; M=${2:-$R/data/core/manifest_J1K1.tsv}
TMP=$(mktemp "$D/../tilecheck.XXXXXX") || exit 3
bad=0; fail(){ echo "FAIL: $*"; bad=1; }
get(){ echo "$1" | tr ' ' '\n' | grep "^$2=" | head -1 | cut -d= -f2; }
n=0
for v2 in "$D"/slab_*.v2; do
  [ -f "$v2" ] || { fail "no slab_*.v2 logs in $D"; break; }
  id=$(basename "$v2" .v2); id=${id#slab_}; v1=$D/slab_$id.v1; n=$((n+1))
  [ "$(grep -c '^V2 cert ' "$v2")" = 1 ] || fail "slab $id: v2 log does not hold exactly one certificate line"
  line=$(grep '^V2 cert ' "$v2" | head -1); tot=$(grep '^V2 TOTAL' "$v2")
  [ "$(get "$tot" certs)" = 1 ] || fail "slab $id: v2 certs != 1"
  tail -1 "$v2" | grep -q '^V2 ACCEPT' || fail "slab $id: v2 did not ACCEPT"
  echo "$line" | grep -q '^V2 cert 1 RIF2 n=5 K=1 J=0x3e E=30 mun=0 flags=0 level=1/7 exactly root omega_2=\[[0-9]*,[0-9]*\]/S ' || fail "slab $id: unexpected v2 header"
  [ "$(get "$tot" residues)" = 0 ] || fail "slab $id: v2 residues"
  [ -f "$v1" ] || { fail "slab $id: v1 log missing"; continue; }
  t1=$(grep '^VERIFIED-STRUCTURE' "$v1")
  [ "$(get "$t1" certs)" = 1 ] || fail "slab $id: v1 certs != 1"
  tail -1 "$v1" | grep -q '^ACCEPT' || fail "slab $id: v1 did not ACCEPT"
  for k in nodes leaves residues; do [ "$(get "$t1" $k)" = "$(get "$tot" $k)" ] || fail "slab $id: v1/v2 $k differ"; done
  rng=$(echo "$line" | sed 's/.*root omega_2=\[\([0-9]*\),\([0-9]*\)\].*/\1 \2/')
  lo=${rng% *}; hi=${rng#* }; nodes=$(get "$tot" nodes); leaves=$(get "$tot" leaves)
  m=$(awk -F'\t' -v i="$id" '$1==i{print $2" "$3" "$7" "$8}' "$M")
  [ "$m" = "$lo $hi nodes=$nodes leaves=$leaves" ] || fail "slab $id: manifest row ($m) differs from verifier log ($lo $hi $nodes $leaves)"
  echo "$id $lo $hi $nodes $leaves $(get "$tot" cascade) $(get "$tot" maxdepth)" >> "$TMP"
done
for i in $(awk -F'\t' '{print $1}' "$M"); do [ -f "$D/slab_$i.v2" ] || fail "manifest slab $i has no verifier log"; done
sort -n -k2,2 "$TMP" | awk '
BEGIN{S=7*2^30; rh=int((12*S+4)/5); prev=S; ok=1}
{ if($2+0!=prev){ok=0; printf "FAIL: gap/overlap before slab %s (starts %.0f, previous end %.0f)\n",$1,$2,prev}
  if($3+0<=$2+0){ok=0; print "FAIL: empty or reversed range in slab " $1}
  prev=$3+0; n++; nodes+=$4; leaves+=$5; casc+=$6; if($7>md)md=$7 }
END{ if(prev!=rh){ok=0; printf "FAIL: coverage ends at %.0f, need ceil(12S/5)=%.0f\n",prev,rh}
  printf "slabs read=%d tiling=%s from verifier logs: nodes=%.0f leaves=%.0f cascade=%.0f maxdepth=%d\n", n, ok?"EXACT [S,ceil(12S/5)]":"INCOMPLETE", nodes, leaves, casc, md; exit ok?0:1 }' || bad=1
rm -f "$TMP"
if [ $bad = 0 ]; then echo "TILECHECK PASS ($n slabs)"; else echo "TILECHECK FAIL"; fi
exit $bad
