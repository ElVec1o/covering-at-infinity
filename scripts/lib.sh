# sourced by the run scripts. stream OUTDIR TAG gencmd... : generator | {checker 1, checker 2, sha256, byte count}; no stream is stored.
# Checker command lines are taken from the arrays V1 and V2. Sets G, R1, R2 (exit codes) and SHA, BYTES.
R=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd); B=$R/bin; S=7516192768
stream() {
  local L=$1 T=$2; shift 2; mkdir -p "$L"; local F=$L/fifo_$T
  rm -f "$F".1 "$F".2 "$F".3 "$F".4; mkfifo "$F".1 "$F".2 "$F".3 "$F".4
  "${V1[@]}" < "$F".1 > "$L/$T.v1" 2>&1 & local p1=$!
  "${V2[@]}" < "$F".2 > "$L/$T.v2" 2>&1 & local p2=$!
  shasum -a 256 < "$F".3 | cut -d' ' -f1 > "$L/$T.sha" & local p3=$!
  wc -c < "$F".4 | tr -d ' ' > "$L/$T.bytes" & local p4=$!
  "$@" 2> "$L/$T.gen" | tee "$F".1 "$F".2 "$F".4 > "$F".3
  G=${PIPESTATUS[0]}
  wait $p1; R1=$?; wait $p2; R2=$?; wait $p3; wait $p4
  rm -f "$F".1 "$F".2 "$F".3 "$F".4
  SHA=$(cat "$L/$T.sha"); BYTES=$(cat "$L/$T.bytes")
}
field() { echo "$1" | tr ' ' '\n' | grep "^$2=" | head -1 | cut -d= -f2; }
