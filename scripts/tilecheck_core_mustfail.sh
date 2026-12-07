#!/bin/bash
# must-fail tests for tilecheck_core.sh on damaged copies of data/core/slab_logs.  Exit 0 iff the intact copy passes and every damaged copy fails.
R=$(cd "$(dirname "$0")/.." && pwd)
W=$R/out/tc_mustfail_core
allok=0
fresh(){ rm -rf "$W"; mkdir -p "$W/slab_logs"; cp $R/data/core/slab_logs/slab_*.v[12] "$W/slab_logs/"; cp $R/data/core/manifest_J1K1.tsv "$W/m.tsv"; }
t(){ name=$1; want=$2; out=$($R/scripts/tilecheck_core.sh "$W/slab_logs" "$W/m.tsv"); rc=$?; echo "### $name (expect rc=$want): rc=$rc"; echo "$out" | sed 's/^/    /'; [ $rc = $want ] || allok=1; }
fresh; t "intact copy" 0
fresh; rm "$W/slab_logs/slab_13.v1" "$W/slab_logs/slab_13.v2"; t "slab 13 logs removed" 1
fresh; rm "$W/slab_logs/slab_13.v1" "$W/slab_logs/slab_13.v2"; grep -v '^13	' $R/data/core/manifest_J1K1.tsv > "$W/m.tsv"; t "slab 13 removed from logs AND manifest" 1
fresh; rm "$W/slab_logs/slab_27.v1" "$W/slab_logs/slab_27.v2"; grep -v '^27	' $R/data/core/manifest_J1K1.tsv > "$W/m.tsv"; t "last slab removed from logs and manifest" 1
fresh; sed 's/root omega_2=\[12401718062,/root omega_2=[12401718063,/' $R/data/core/slab_logs/slab_13.v2 > "$W/slab_logs/slab_13.v2"; t "verifier range of slab 13 shifted by 1, manifest unchanged" 1
fresh; sed 's/certs=1 /certs=0 /' $R/data/core/slab_logs/slab_13.v2 > "$W/slab_logs/slab_13.v2"; t "certs=0 in slab 13" 1
rm -rf "$W"
[ $allok = 0 ] && echo "MUSTFAIL SUITE OK" || echo "MUSTFAIL SUITE FAILED"
exit $allok
