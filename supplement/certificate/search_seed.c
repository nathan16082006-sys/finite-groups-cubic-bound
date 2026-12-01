/* Search for an odd reciprocal circuit of length five among cyclotomic parameters.
 * Usage: ./search_seed t trials seed ; requires even 2<=t<=20.
 * Exact field operations; randomized search, not exhaustive. */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <assert.h>
static unsigned q,p,t,*ex,*lg,tm; static uint64_t state;
static unsigned rnd(void){state^=state<<13;state^=state>>7;state^=state<<17;return (unsigned)state;}
static unsigned raw(unsigned a,unsigned b){unsigned r=0;while(b){if(b&1)r^=a;b>>=1;a<<=1;if(a&q)a^=p;}return r;}
static int init(unsigned n){t=n;q=1u<<t;ex=calloc(q,sizeof *ex);lg=calloc(q,sizeof *lg);for(p=q+1;p<2*q;p+=2){unsigned x=1,i;for(i=0;i<q-1;i++){ex[i]=x;lg[x]=i;x=raw(x,2);if(x==1)break;}if(i==q-2&&x==1)break;}if(p>=2*q)return 0;for(unsigned i=1;i<q;i<<=1){unsigned x=i,r=0;for(unsigned j=0;j<t;j++){r^=x;x=raw(x,x);}assert(r<=1);if(r)tm|=i;}return 1;}
static inline unsigned m(unsigned a,unsigned b){if(!a||!b)return 0;unsigned s=lg[a]+lg[b];return ex[s>=q-1?s-q+1:s];}
static inline unsigned iv(unsigned a){assert(a);return ex[a==1?0:q-1-lg[a]];}
static inline unsigned tr(unsigned a){return __builtin_parity(a&tm);}
static int pair(unsigned a,unsigned b){return a!=b&&tr(m(a,iv(b)))&&tr(m(b,iv(a)));}
/* Test gcd(X^q-X, X^3+bX^2+cX+d) != 1. */
static int root(unsigned l,unsigned h,unsigned n){
 unsigned inv=iv(l^h),b=m(h,inv),c=b,d=m(h^n,inv);
 unsigned u=m(b,b)^c,v=m(b,c)^d,w=m(b,d);
 unsigned r0=0,r1=1,r2=0;
 for(unsigned i=0;i<t;i++){unsigned s=m(r2,r2),z=m(r1,r1);r0=m(r0,r0)^m(s,w);r1=m(s,v);r2=z^m(s,u);}
 r1^=1;
 unsigned f[4]={d,c,b,1},g[4]={r0,r1,r2,0};int df=3,dg=2;
 while(dg>=0&&!g[dg])dg--;
 while(dg>=0){if(dg==0)return 0;unsigned invg=iv(g[dg]);for(int i=df;i>=dg;i--){unsigned x=m(f[i],invg);for(int j=0;j<=dg;j++)f[i-dg+j]^=m(x,g[j]);}for(int j=0;j<4;j++){unsigned x=f[j];f[j]=g[j];g[j]=x;}df=dg;dg--;while(dg>=0&&!g[dg])dg--;}
 return 1;
}
static int compatible(unsigned *a,int j){for(int i=0;i<j;i++)if(!pair(a[i],a[j]))return 0;for(int i=0;i<j;i++)for(int h=i+1;h<j;h++)if(root(a[i],a[h],a[j]))return 0;return 1;}
int main(int argc,char **argv){if(argc!=4)return 2;unsigned n=atoi(argv[1]);if(n<2||n>20||n%2||!init(n))return 2;unsigned long long trials=strtoull(argv[2],0,10),stage4=0,stage5=0;state=strtoull(argv[3],0,10);if(!state)return 2;printf("t=%u poly=%u trials=%llu seed=%s\n",t,p,trials,argv[3]);fflush(stdout);
 for(unsigned long long it=0;it<trials;it++){unsigned a[5]={1,0,0,0,0};int j;for(j=1;j<4;j++){int ok=0;for(int h=0;h<128;h++){a[j]=1+rnd()%(q-1);if(compatible(a,j)){ok=1;break;}}if(!ok)break;}if(j!=4)continue;stage4++;unsigned z=iv(a[0])^iv(a[1])^iv(a[2])^iv(a[3]);if(!z)continue;a[4]=iv(z);if(!compatible(a,4))continue;stage5++;unsigned mask=0;for(int i=0;i<5;i++)for(int h=i+1;h<5;h++)mask|=1u<<(lg[a[i]^a[h]]%3);if(mask!=7)continue;printf("FOUND at %llu stage4=%llu stage5=%llu Lambda=",it,stage4,stage5);for(int i=0;i<5;i++)printf("%s%u",i?",":"",a[i]);puts("");return 0;}
 printf("not found stage4=%llu stage5=%llu\n",stage4,stage5);return 1;}
