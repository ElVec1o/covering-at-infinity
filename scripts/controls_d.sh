#!/bin/bash
# must-fail controls for --root dil, on patched copies of the head of the stored D[0,0] stream
R=$(cd "$(dirname "$0")/.." && pwd); mkdir -p $R/out/ctl_d; cd $R/out/ctl_d; S=$R/bin/dil4_K0_J123_mu0.bin
A="--n 4 --K 0 --J 1,2,3 --E 30 --mun 0 --rif 1 --flags 0 --root dil"
patch() { cp $S ctl.bin; printf "$2" | dd of=ctl.bin bs=1 seek=$1 conv=notrunc 2>/dev/null; }
echo "valid:";                 $R/bin/v2core_d $A $S | tail -1 | cut -c1-90
echo "omega_2 upper finite:";  patch 26 '\000\000\000\000\010\000\000\000'; $R/bin/v2core_d $A ctl.bin | grep REJECT
echo "omega_4 lower raised:";  patch 50 '\001'; $R/bin/v2core_d $A ctl.bin | grep REJECT
echo "level mu=1:";            patch 9 '\001'; $R/bin/v2core_d $A ctl.bin | grep REJECT
echo "doubled stream:";        cat $S $S > ctl.bin; $R/bin/v2core_d $A ctl.bin | grep REJECT
rm -f ctl.bin
