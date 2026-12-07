#!/bin/bash
# certificate CORE, 28 slabs of the omega_2 range [S, ceil(12S/5)].  usage: run_core.sh [slab_id ...]  (00..27, default: all)
# PASS = generator and both checkers exit 0, equal counts, stream SHA-256 and counts equal data/core/manifest_J1K1.tsv.
. "$(dirname "$0")/lib.sh"; L=$R/out/core; M=$R/data/core/manifest_J1K1.tsv; fail=0; mkdir -p $L/slab_logs
[ $# -gt 0 ] || set -- $(awk -F'\t' '{print $1}' $M)
for ID in "$@"; do
  set_=$(awk -F'\t' -v i=$ID '$1==i{print $2" "$3}' $M); LO=${set_% *}; HI=${set_#* }; t0=$(date +%s)
  V1=("$B/verify_core_oc" -); V2=("$B/v2core" --n 5 --K 1 --J 1,2,3,4,5 --E 30 --mun 0 --rif 2 --root core --quiet -)
  stream $L/slab_logs slab_$ID "$B/gen_slab" 5 1 1,2,3,4,5 0 30 --core --maxdepth 150 --wx 1 --wo 0.3 --vsl 2.0 --tsl 1.15 --tmax 10 --samp 1 --slab $LO:$HI -o -
  v2t=$(grep '^V2 TOTAL' $L/slab_logs/slab_$ID.v2); v1t=$(grep '^VERIFIED-STRUCTURE' $L/slab_logs/slab_$ID.v1)
  n=$(field "$v2t" nodes); lv=$(field "$v2t" leaves); res=PASS
  [ "$G$R1$R2" = 000 ] || res=FAIL-EXIT
  [ "$(field "$v1t" nodes) $(field "$v1t" leaves)" = "$n $lv" ] || res=$res/FAIL-AGREE
  want=$(awk -F'\t' -v i=$ID '$1==i{print $7" "$8" "$13" "$14}' $M)
  [ "$want" = "nodes=$n leaves=$lv bytes=$BYTES sha256=$SHA" ] || res=$res/FAIL-MANIFEST
  printf "%s\t%s\t%s\tgenrc=%s\tv1rc=%s\tv2rc=%s\tnodes=%s\tleaves=%s\n" $ID $LO $HI $G $R1 $R2 "$n" "$lv" >> $L/manifest.tsv
  echo "slab $ID gen=$G v1=$R1 v2=$R2 nodes=$n leaves=$lv bytes=$BYTES sec=$(($(date +%s)-t0)) sha256=$SHA $res"
  [ $res = PASS ] || fail=1
done
[ $fail = 0 ] && echo "RUN PASS" || echo "RUN FAIL"; exit $fail
