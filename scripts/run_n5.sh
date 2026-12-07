#!/bin/bash
# certificates s2..s6, omA, omB, zf (87 slabs).  usage: run_n5.sh [slab_id ...]  (ids in data/n5/slabs.txt, default: all)
# zf_00..zf_33 were produced by gen_n5_fast, all other slabs by gen_n5; this script does the same.
# PASS = generator and both checkers exit 0, node/leaf counts, bytes and stream SHA-256 equal data/n5/manifest.tsv.
. "$(dirname "$0")/lib.sh"; L=$R/out/n5; M=$R/data/n5/manifest.tsv; fail=0; mkdir -p $L/slab_logs
cap(){ echo $((($1*S+$2-1)/$2)); }
C="--maxdepth 150 --wx 1 --wo 0.3 --vsl 2.0 --tsl 1.15 --tmax 10 --samp 1 --res 8"
[ $# -gt 0 ] || set -- $(awk '{print $1}' $R/data/n5/slabs.txt)
for ID in "$@"; do
  line=$(awk -v i=$ID '$1==i{print $2" "$3" "$4}' $R/data/n5/slabs.txt); read BOX LO HI <<< "$line"
  RT="--rooti 2=$LO:$HI"; CAPS="--rrooti 3=$S:$(cap 28 1) --rrooti 4=$S:$(cap 15 2) --rrooti 5=$S:$(cap 80 11)"
  case $BOX in
    zf)  A="6 1 1 0 30 --x0 --tightq $RT --rrooti 3=$S:$(cap 39 1) --rrooti 4=$S:$(cap 28 1) --rrooti 5=$S:$(cap 15 2) --rrooti 6=$S:$(cap 80 11)";;
    omA) A="5 3 1 0 30 --x0 --klist 1,2,3 --tighto 2 1 $RT $CAPS";;
    omB) A="5 5 1 0 30 --x0 --klist 1,2,5 --tighto 2 1 $RT $CAPS";;
    s2) A="5 6 1 0 30 --x0 --kmin 2 --tighto 2 3 $RT";;
    s3) A="5 12 1 0 30 --x0 --kmin 3 --tighto 4 3 $RT";;
    s4) A="5 18 1 0 30 --x0 --kmin 4 --tighto 4 5 $RT";;
    s5) A="5 24 1 0 30 --x0 --kmin 5 --tighto 6 5 $RT";;
    s6) A="5 30 1 0 30 --x0 --kmin 6 --tighto 6 7 $RT";;
    *) echo "unknown slab $ID"; fail=1; continue;;
  esac
  GEN=$B/gen_n5; case $ID in zf_[0-2][0-9]|zf_3[0-3]) GEN=$B/gen_n5_fast;; esac
  t0=$(date +%s); V1=("$B/verify_n5_oc" --box $BOX); V2=("$B/v2n5" --box $BOX -)
  stream $L/slab_logs $ID $GEN $A $C -o -
  v2t=$(grep '^V2 TOTAL' $L/slab_logs/$ID.v2); v1t=$(grep '^VERIFIED-STRUCTURE' $L/slab_logs/$ID.v1)
  n=$(field "$v2t" nodes); lv=$(field "$v2t" leaves); res=PASS
  [ "$G$R1$R2" = 000 ] || res=FAIL-EXIT
  [ "$(field "$v1t" nodes) $(field "$v1t" leaves)" = "$n $lv" ] || res=$res/FAIL-AGREE
  want=$(awk -F'\t' -v i=$ID '$1==i{print $8" "$9" "$12" "$13}' $M)
  [ "$want" = "$n $lv $BYTES $SHA" ] || res=$res/FAIL-MANIFEST
  sec=$(($(date +%s)-t0))
  printf "%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n" $ID $BOX $LO $HI $G $R1 $R2 "$n" "$lv" "$(field "$v2t" residues)" "$(field "$v2t" maxdepth)" $BYTES $SHA $sec >> $L/manifest.tsv
  echo "$ID gen=$G v1=$R1 v2=$R2 nodes=$n leaves=$lv bytes=$BYTES sec=$sec sha256=$SHA $res"
  [ $res = PASS ] || fail=1
done
[ $fail = 0 ] && echo "RUN PASS" || echo "RUN FAIL"; exit $fail
