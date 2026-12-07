#!/bin/bash
# must-fail controls for verify_n5 / v2n5.  Expected: only the first line accepts.
R=$(cd "$(dirname "$0")/.." && pwd); B=$R/bin
W=${1:-$R/out/ctl_n5}; mkdir -p $W; S=7516192768
C="--maxdepth 150 --wx 1 --wo 0.3 --vsl 2.0 --tsl 1.15 --tmax 10"
run(){ name=$1; box=$2; f=$3; a=$($B/verify_n5_oc --box $box < $f | tail -1 | cut -c1-110); r1=$?; b=$($B/v2n5 --box $box - < $f | tail -1 | cut -c1-130); echo "== $name [box $box]"; echo "   v1: $a"; echo "   v2: $b"; }
R="--rooti 2=$S:9019431321"
$B/gen_n5 5 6 1 0 30 --x0 --kmin 2 --tighto 2 3 $R $C -o $W/good.bin 2>/dev/null
run valid s2 $W/good.bin
run "wrong box (s3)" s3 $W/good.bin
for u in 1 3 4 5; do $B/gen_n5 5 6 1 0 30 --x0 --kmin 2 --tighto 2 3 $R $C --unsound $u --nodecap 3000000 -o $W/u.bin 2>/dev/null; run "unsound generator $u" s2 $W/u.bin; done
$B/gen_n5 5 6 1 0 30 --x0 --kmin 1 --tighto 2 3 $R $C --nodecap 3000000 -o $W/k.bin 2>/dev/null; run "rounds below the list (kmin 1 given to s2)" s2 $W/k.bin
$B/gen_n5 5 5 1 0 30 --x0 --klist 1,2,3,4,5 --tighto 2 1 --rooti 2=$S:8267812044 --rrooti 3=$S:$((28*S)) --rrooti 4=$S:$((15*S/2)) --rrooti 5=$S:$(((80*S+10)/11)) $C --nodecap 3000000 -o $W/k2.bin 2>/dev/null; run "rounds 3,4 not in omB" omB $W/k2.bin
$B/gen_n5 5 6 1 0 30 --x0 --kmin 2 --tighto 2 3 $R --rrooti 3=$S:$((5*S)) $C -o $W/cap.bin 2>/dev/null; run "extra ratio cap in an uncapped box" s2 $W/cap.bin
$B/gen_n5 5 6 1 0 30 --x0 --kmin 2 --rooti 2=$S:$((3*S)) $C --nodecap 20000 -o $W/w.bin 2>/dev/null; run "omega_2 root beyond 12/5" s2 $W/w.bin
$B/gen_n5 5 6 1 0 30 --x0 --kmin 2 --tighto 2 3 $R $C --nodecap 5000 -o $W/cp.bin 2>/dev/null; run "node-capped (residue marks)" s2 $W/cp.bin
head -c 1000000 $W/good.bin > $W/tr.bin; run truncated s2 $W/tr.bin
: > $W/empty.bin; run "empty stream" s2 $W/empty.bin
sz=$(wc -c < $W/good.bin); rej=0; dis=0; i=0; x=12345
while [ $i -lt 60 ]; do x=$(( (x*1103515245+12345) % 2147483648 )); off=$(( x % sz )); cp $W/good.bin $W/c.bin
  old=$(dd if=$W/c.bin bs=1 skip=$off count=1 2>/dev/null | od -An -tu1 | tr -d ' '); new=$(( (old + 1 + x/65536 % 255) % 256 ))
  printf "\\$(printf %03o $new)" | dd of=$W/c.bin bs=1 seek=$off conv=notrunc 2>/dev/null
  $B/verify_n5_oc --box s2 < $W/c.bin >/dev/null; a=$?; $B/v2n5 --box s2 - < $W/c.bin > /dev/null; b=$?
  [ $a -ne 0 ] && rej=$((rej+1)); { [ $a -eq 0 ] && [ $b -ne 0 ]; } && dis=$((dis+1)); { [ $a -ne 0 ] && [ $b -eq 0 ]; } && dis=$((dis+1)); i=$((i+1)); done
echo "== 60 single-byte corruptions: rejected by v1 $rej, v1/v2 accept-disagreements $dis"
echo "== false statement: one round (K=0) near the known failure z=(28,40,47,54,67)/11  (generator must leave residues)"
$B/gen_n5 6 0 1 0 30 --x0 --root 2=2.54:2.55,3=3.63:3.64,4=4.27:4.28,5=4.90:4.92,6=6.08:6.10 $C --nodecap 200000 2>&1 | grep RESULT
echo "== false statement: omega-form with rounds {1,2} only, near (25,29,33,36,41)/25"
$B/gen_n5 5 2 1 0 30 --x0 --klist 1,2 --root 2=1.155:1.165,3=1.315:1.325,4=1.435:1.445,5=1.635:1.645 $C --nodecap 200000 2>&1 | grep RESULT
rm -f $W/*.bin
