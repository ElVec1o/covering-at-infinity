#!/bin/bash
# tilecheck_n5.sh: tiling check read from the verifier logs. zf and s2..s6: exact tiling of the whole root. omA, omB: contiguous from S, reaching at least
# ceil(12S/5) (Lemma A+) resp. 13S (Lemma G1+). usage: tilecheck_n5.sh [slab_logs_dir] [manifest]
R=$(cd "$(dirname "$0")/.." && pwd)
D=${1:-$R/data/n5/slab_logs}; M=${2:-$R/data/n5/manifest.tsv}; S=7516192768; fail=0; TL=0; TN=0
for box in zf omA omB s2 s3 s4 s5 s6; do
  mode=exact
  case $box in zf) top=$(( (10*S+2)/3 ));; omA) top=$(( (12*S+4)/5 )); mode=atleast;; omB) top=$((13*S)); mode=atleast;; *) top=$(( (12*S+4)/5 ));; esac
  list=""; BL=0
  for f in $D/${box}_*.v2; do
    [ -f "$f" ] || continue; id=$(basename $f .v2)
    grep -q "^V2 TOTAL certs=1 " $f && grep -q "^V2 ACCEPT" $f || { echo "$id: v2 not accepted"; fail=1; continue; }
    grep -q "^ACCEPT" $D/$id.v1 || { echo "$id: v1 not accepted"; fail=1; continue; }
    a=$(grep "^V2 BOX $box omega_2 " $f | awk '{print $5" "$6}'); b=$(grep "^BOX $box omega_2 " $D/$id.v1 | awk '{print $4" "$5}')
    [ -n "$a" ] && [ "$a" = "$b" ] || { echo "$id: box lines differ"; fail=1; continue; }
    c1=$(grep "^VERIFIED-STRUCTURE" $D/$id.v1 | sed 's/.* nodes=\([0-9]*\) leaves=\([0-9]*\) .*residues=\([0-9]*\).*/\1 \2 \3/')
    c2=$(grep "^V2 TOTAL" $f | sed 's/.* nodes=\([0-9]*\) leaves=\([0-9]*\) .*residues=\([0-9]*\).*/\1 \2 \3/')
    [ "$c1" = "$c2" ] && [ "${c1##* }" = 0 ] || { echo "$id: counts differ or residues"; fail=1; continue; }
    sha=$(cat $D/$id.sha); awk -F'\t' -v i=$id -v l=${a% *} -v h=${a#* } -v s=$sha '$1==i && $3==l && $4==h && $13==s && $5==0 && $6==0 && $7==0 {f=1} END{exit !f}' $M || { echo "$id: manifest mismatch"; fail=1; }
    set -- $c1; TN=$((TN+$1)); TL=$((TL+$2)); BL=$((BL+$2))
    list="$list$a
"
  done
  res=$(printf "%s" "$list" | sort -n | awk -v S=$S -v top=$top -v mode=$mode 'BEGIN{cur=S} {if($1!=cur){bad=1} cur=$2; n++} END{good = !bad && n>0 && (mode=="exact" ? cur==top : cur>=top); printf "%s slabs=%d reached=%.0f", (good?"OK":"GAP"), n, cur}')
  echo "box $box: required $mode omega_2 [S,$top]: $res leaves=$BL"
  case $res in OK*) ;; *) fail=1;; esac
done
echo "nodes=$TN leaves=$TL"
[ $fail = 0 ] && echo "TILECHECK PASS" || echo "TILECHECK FAIL"
exit $fail
