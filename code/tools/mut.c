// mut OFFSET VALUE [OFFSET VALUE ...] : copy stdin to stdout replacing the byte at each OFFSET by VALUE (decimal)
#include <stdio.h>
#include <stdlib.h>
int main(int argc,char**argv){ long no=(argc-1)/2; long off[64]; int val[64]; for(long i=0;i<no;i++){off[i]=atol(argv[1+2*i]);val[i]=atoi(argv[2+2*i]);}
 unsigned char buf[65536]; long pos=0; size_t r; while((r=fread(buf,1,sizeof buf,stdin))>0){ for(long i=0;i<no;i++) if(off[i]>=pos&&off[i]<pos+(long)r) buf[off[i]-pos]=(unsigned char)val[i]; fwrite(buf,1,r,stdout); pos+=r; } return 0; }
