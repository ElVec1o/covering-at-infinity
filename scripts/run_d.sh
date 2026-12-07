#!/bin/bash
# the D certificates only (the script name used in the paper): six pair lists and the stored second D[0,0,0] tree
exec "$(dirname "$0")/run_d_c.sh" kl000 kl100 kl110 kl111 kl112 kl122 d00
