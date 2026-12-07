/* exact witness for N_5 >= 2: z = (28,40,47,54,67)/11. lambda = 11 t. Checks that no lambda in [1/7,6/7] is good (all good sets closed, so it suffices
   to test every left end point of every runner's good arcs), and that lambda = 11*(0.137) lies in round 1. Integer arithmetic only. */
#include <stdio.h>
int main(void){ long v[6]={11,28,40,47,54,67}; int found=0, tested=0;
  for(int i=0;i<6;i++)for(long m=0;m<200;m++){ long a=7*m+1; /* t = a/(7 v_i) */
    if(11*a<v[i]) continue; if(11*a>6*v[i]) break; tested++;
    int good=1; for(int j=0;j<6;j++){long r=(v[j]*a)%(7*v[i]); if(r<v[i]||r>6*v[i]) good=0;} if(good)found++; }
  printf("one round: candidates %d, good %d\n",tested,found);
  /* two rounds: t=137/1000 */ int g=1; for(int j=0;j<6;j++){long r=(v[j]*137)%1000; if(7*r<1000||7*r>6000) g=0;} printf("t=137/1000: lambda=%ld/1000 good=%d\n",11*137L,g); return found; }
