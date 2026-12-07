#!/bin/bash
# MUST-FAIL controls for BOTH verifiers (v1 = verify_core_oc, v2 = v2core with header + root box enforced).  Streams are written to small files
# in out/ctl_core/ctl_*.bin (deleted at the end).
R=$(cd "$(dirname "$0")/.." && pwd); B=$R/bin; L=$R/out/ctl_core; mkdir -p $L
G=$B/gen_slab; M=$B/mut
V2CORE="--n 5 --K 1 --J 1,2,3,4,5 --E 30 --mun 0 --rif 2 --root core --quiet"
both() { # file expect-args-for-v2
  echo "  v1: $($B/verify_core_oc $1 2>&1 | tail -1 | cut -c1-200)   [rc=$($B/verify_core_oc $1 >/dev/null 2>&1; echo $?)]"
  echo "  v2: $($B/v2core $2 $1 2>&1 | tail -1 | cut -c1-200)   [rc=$($B/v2core $2 $1 >/dev/null 2>&1; echo $?)]"; }
SLAB="--slab 7516192768:7892002406"; CORE="5 1 1,2,3,4,5 0 30 --core --maxdepth 150 --wx 1 --wo 0.3 --vsl 2.0 --tsl 1.15 --tmax 10"
echo "### base: valid short stream (slab 00, node cap 400000, capped marks = residues): expect INCOMPLETE (not REJECT) in both"
$G $CORE $SLAB --nodecap 400000 -o $L/ctl_base.bin 2>/dev/null; both $L/ctl_base.bin "$V2CORE"; ls -l $L/ctl_base.bin | awk '{print "  bytes",$5}'
for u in 1 3 4 5; do case $u in 1) d="union-bound constant /3";; 3) d="cascade side condition ignored";; 4) d="cascade N_f = l instead of 2l";; 5) d="ratio lower bounds inflated by 10%";; esac
  echo "### unsound $u ($d), B root slab 00, 20 s: expect REJECT"
  $G $CORE $SLAB --seccap 20 --unsound $u -o $L/ctl_u$u.bin 2>/dev/null; both $L/ctl_u$u.bin "$V2CORE"; done
echo "### unsound 3 on Dil_4 unbounded (n=4, where it fires), v2 with --n 4 expectation: expect REJECT"
$G 4 0 1,2,3 0 30 --maxdepth 120 --seccap 20 --wx 1 --wo 0.3 --unsound 3 -o $L/ctl_u3d.bin 2>/dev/null; both $L/ctl_u3d.bin "--n 4 --K 0 --J 1,2,3 --E 30 --mun 0 --rif 2"
echo "### wrong J declared (header jmask byte 7: 0x3E -> 0x1E drops j=5) on the valid base stream: expect REJECT (leaf with j=5)"
$M 7 30 < $L/ctl_base.bin > $L/ctl_J.bin; both $L/ctl_J.bin "--n 5 --K 1 --J 1,2,3,4 --E 30 --mun 0 --rif 2 --root core --quiet"
echo "### wrong J expectation only (valid stream, expectation J={2..11}): v2 header reject; v1 has no expectation (accepts structure)"
both $L/ctl_base.bin "--n 5 --K 1 --J 2,3,4,5,6,7,8,9,10,11 --E 30 --mun 0 --rif 2 --root core --quiet"
echo "### K lowered in header (byte 6: 1 -> 0) on valid stream: expect REJECT (k=1 leaves)"
$M 6 0 < $L/ctl_base.bin > $L/ctl_K.bin; both $L/ctl_K.bin "$V2CORE"
echo "### level raised in header (mun = 2^22 : byte 11 := 0x40 -> mun = 2^22... bytes 9..16 little-endian) on valid stream: expect REJECT"
$M 11 64 < $L/ctl_base.bin > $L/ctl_mu.bin; both $L/ctl_mu.bin "--n 5 --K 1 --J 1,2,3,4,5 --E 30 --rif 2 --root core --quiet"
echo "### level raised, v2 with --mun 0 expectation: header reject"
both $L/ctl_mu.bin "$V2CORE"
echo "### truncated stream (first 1,000,000 bytes of the base stream): expect REJECT (EOF) in both"
head -c 1000000 $L/ctl_base.bin > $L/ctl_trunc.bin; both $L/ctl_trunc.bin "$V2CORE"
echo "### E changed (byte 5: 30 -> 29): expect REJECT"
$M 5 29 < $L/ctl_base.bin > $L/ctl_E.bin; both $L/ctl_E.bin "--n 5 --K 1 --J 1,2,3,4,5 --mun 0 --rif 2 --root core --quiet"
echo "### root box: ratio cap 5 patched (first byte of RU_5 +1): v2 --root core must reject (not exactly the intended box); v1 has no box check"
# header layout: magic4 n E K J(2) MUN(8) flags | wl2 wh2 wl3 wh3 wl4 wh4 wl5 wh5 (8 bytes each) | RL3 RU3 RL4 RU4 RL5 RU5 ; RU5 starts at 18+64+40 = 122
$M 122 99 < $L/ctl_base.bin > $L/ctl_ru5.bin; both $L/ctl_ru5.bin "$V2CORE"
echo "### corner root stream (not B) given to v2 --root core: expect header REJECT"
$G 5 1 1,2,3,4,5 0 30 --maxdepth 100 --seccap 3 --wx 1 --wo 0.3 --vsl 2.0 --root 2=1:1.25,3=1:1.25,4=1:1.25,5=1:1.25 -o $L/ctl_corner.bin 2>/dev/null; both $L/ctl_corner.bin "$V2CORE"
echo "### level 1/6 + 1e-7 (mu=0.0238096) on corner [1,1.05]^4, J1 K=1, 40 s: expect INCOMPLETE (residues), not ACCEPT"
$G 5 1 1,2,3,4,5 0.0238096 30 --maxdepth 100 --seccap 40 --wx 1 --wo 0.3 --vsl 2.0 --root 2=1:1.05,3=1:1.05,4=1:1.05,5=1:1.05 -o $L/ctl_16.bin 2>/dev/null; both $L/ctl_16.bin "--n 5 --K 1 --J 1,2,3,4,5 --rif 2 --quiet"
echo "### J={1} only at level 1/7 on corner [1,1.25]^4, K=1, 40 s: expect INCOMPLETE"
$G 5 1 1 0 30 --maxdepth 100 --seccap 40 --wx 1 --wo 0.3 --vsl 2.0 --root 2=1:1.25,3=1:1.25,4=1:1.25,5=1:1.25 -o $L/ctl_J1.bin 2>/dev/null; both $L/ctl_J1.bin "--n 5 --K 1 --J 1 --rif 2 --quiet"
echo "### tamper: 80 single-byte corruptions (value 255) of a valid stream (slab-00 prefix, node cap 150000), compare verdicts of v1 and v2"
$G $CORE $SLAB --nodecap 150000 -o $L/ctl_tsrc.bin 2>/dev/null; SZ=$(stat -f %z $L/ctl_tsrc.bin); echo "  source bytes $SZ sha $(shasum -a 256 < $L/ctl_tsrc.bin | cut -c1-16)"
r1=0; r2=0; both_rej=0; dis=0; none=0
for i in $(seq 1 80); do off=$(( (RANDOM * 32768 + RANDOM) % SZ )); $M $off 255 < $L/ctl_tsrc.bin > $L/ctl_t.bin
  $B/verify_core_oc $L/ctl_t.bin 2>&1 | grep -q REJECT; a=$((1-$?)); $B/v2core $V2CORE $L/ctl_t.bin 2>&1 | grep -q REJECT; b=$((1-$?))
  r1=$((r1+a)); r2=$((r2+b)); [ $a -eq 1 ] && [ $b -eq 1 ] && both_rej=$((both_rej+1)); [ $a -ne $b ] && { dis=$((dis+1)); echo "  disagree at offset $off: v1reject=$a v2reject=$b"; }; [ $a -eq 0 ] && [ $b -eq 0 ] && none=$((none+1)); done
echo "  of 80: v1 rejected $r1, v2 rejected $r2, both rejected $both_rej, neither $none (corrupted byte in slack/unread), disagreements $dis"
rm -f $L/ctl_*.bin; echo DONE
