#!/bin/bash
# each damaged copy of the logs must FAIL tilecheck_n5.sh, the undamaged copy must PASS. usage: tilecheck_n5_mustfail.sh [WORKDIR]
R=$(cd "$(dirname "$0")/.." && pwd); W=${1:-$R/out/tc_mustfail_n5}; S=7516192768
fresh(){ rm -rf $W/c; mkdir -p $W/c; cp $R/data/n5/slab_logs/*.v1 $R/data/n5/slab_logs/*.v2 $R/data/n5/slab_logs/*.sha $W/c/; cp $R/data/n5/manifest.tsv $W/c/m.tsv; }
t(){ r=$($R/scripts/tilecheck_n5.sh $W/c $W/c/m.tsv | tail -1); echo "$1: $r"; }
fresh; t "undamaged (must PASS)"
for s in omA_08 omA_03 omB_13a omB_00 zf_00 zf_39 s6_02; do fresh; rm $W/c/$s.v2 $W/c/$s.v1; t "slab $s removed"; done
fresh; for s in omA_09 omA_10 omA_11 omA_12; do rm $W/c/$s.*; done; t "redundant omA_09..12 removed (must PASS)"
fresh; sed -i '' "s/^\(V2 BOX omA omega_2 [0-9]*\) [0-9]*/\1 $((2*S))/" $W/c/omA_08.v2; sed -i '' "s/^\(BOX omA omega_2 [0-9]*\) [0-9]*/\1 $((2*S))/" $W/c/omA_08.v1; t "omA_08 range shortened below 12/5"
fresh; echo 0000 > $W/c/zf_05.sha; t "hash differs from manifest"
fresh; sed -i '' 's/residues=0/residues=1/' $W/c/omB_05.v2; t "residue in a v2 log"
fresh; sed -i '' '/^ACCEPT/d' $W/c/omB_13a.v1; t "v1 verdict missing"
rm -rf $W/c
