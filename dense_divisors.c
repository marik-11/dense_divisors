#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
typedef unsigned long long u64;
typedef unsigned int u32;
#pragma pack(push,1)
typedef struct{u32 m;u32 z;unsigned char fam;}Pair;
#pragma pack(pop)
static u64 X;
static u32 R,np;
static u32 *primes;
static u64 *bits;
static u32 *blk;
static Pair *qs;
static u64 nq,qcap;
static int fam_t,curfam;
static u64 *H;
static u32 *L;
static double now(void){
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC,&t);
  return t.tv_sec+t.tv_nsec*1e-9;
}
static u64 isqrt64(u64 n){
  u64 r=(u64)sqrtl((long double)n);
  while(r*r>n)r--;
  while((r+1)*(r+1)<=n)r++;
  return r;
}
static void build_bitsieve(u64 lim){
  u64 nw=((lim>>1)+1+63)/64+1;
  bits=malloc(nw*8);
  memset(bits,0xff,nw*8);
  bits[0]&=~1ULL;
  u64 sq=isqrt64(lim);
  for(u64 i=3;i<=sq;i+=2)
    if((bits[i>>7]>>((i>>1)&63))&1)
      for(u64 j=i*i;j<=lim;j+=2*i)bits[j>>7]&=~(1ULL<<((j>>1)&63));
  for(u64 j=(lim>>1)+1;j<nw*64;j++)bits[j>>6]&=~(1ULL<<(j&63));
  blk=malloc((nw+1)*4);
  u32 c=0;
  for(u64 w=0;w<nw;w++){blk[w]=c;c+=__builtin_popcountll(bits[w]);}
  blk[nw]=c;
}
static inline u64 pi_small(u64 z){
  if(z<2)return 0;
  u64 idx=(z-1)>>1,w=idx>>6,b=idx&63;
  u64 mask=(b==63)?~0ULL:((1ULL<<(b+1))-1);
  return 1+blk[w]+__builtin_popcountll(bits[w]&mask);
}
static inline u64 qdiv(u64 n,u64 d){
  u64 q=(u64)((double)n/(double)d);
  if(q*d>n)q--;else if((q+1)*d<=n)q++;
  return q;
}
static void addpair(u64 m,u64 z){
  if(nq==qcap){qcap=qcap?qcap*2:1<<20;qs=realloc(qs,qcap*sizeof(Pair));}
  qs[nq].m=(u32)m;qs[nq].z=(u32)z;qs[nq].fam=(unsigned char)curfam;nq++;
}
static void enumerate(u64 a,u64 sg,u32 i0){
  u64 th=fam_t?(u64)fam_t*a:sg+1;
  addpair(a,th);
  for(u32 i=i0;i<np;i++){
    u64 p=primes[i];
    if(p>th||a*p>R)return;
    u64 t=1,s=1;
    int first=1;
    for(;;){
      t*=p;s+=t;
      u64 b=a*t;
      if(b>R)break;
      u64 sb=sg*s;
      u64 thb=fam_t?(u64)fam_t*b:sb+1;
      if(b*(thb+1)>X){if(first)return;break;}
      first=0;
      enumerate(b,sb,i+1);
    }
  }
}
int main(int argc,char**argv){
  int K=atoi(argv[1]);
  int T=argc>2?atoi(argv[2]):6;
  double t0=now();
  X=1;for(int i=0;i<K;i++)X*=10;
  if(argc>3)X=strtoull(argv[3],0,10);
  R=isqrt64(X);
  {
    u32 lim=R+2;
    unsigned char*c=calloc(lim+1,1);
    primes=malloc(sizeof(u32)*(lim/2+10));np=0;
    for(u64 i=2;i<=lim;i++)
      if(!c[i]){if(i<=R)primes[np++]=i;for(u64 j=i*i;j<=lim;j+=i)c[j]=1;}
    free(c);
  }
  for(int f=0;f<T;f++){curfam=f;fam_t=f?f+1:0;enumerate(1,1,0);}
  u32 zmax=R+2;
  for(u64 i=0;i<nq;i++)if(qs[i].z>zmax)zmax=qs[i].z;
  build_bitsieve(zmax);
  u32 *cnt=calloc(np+2,4),*stage=malloc(nq*4);
  for(u64 i=0;i<nq;i++){u64 st=pi_small(qs[i].z);if(st>np)st=np;stage[i]=st;cnt[st+1]++;}
  for(u32 i=1;i<=np+1;i++)cnt[i]+=cnt[i-1];
  u32 *order=malloc(nq*4);
  {
    u32 *pos=malloc((np+2)*4);
    memcpy(pos,cnt,(np+2)*4);
    for(u64 i=0;i<nq;i++)order[pos[stage[i]]++]=i;
    free(pos);
  }
  free(stage);
  H=malloc((R+2)*8);L=malloc((R+2)*4);
  for(u64 d=1;d<=R;d++)H[d]=X/d-1;
  for(u64 v=0;v<=R;v++)L[v]=v?v-1:0;
  u64 p10[24];p10[0]=1;for(int j=1;j<24;j++)p10[j]=p10[j-1]*10;
  u64 xs[24];for(int j=0;j<=K;j++)xs[j]=X/p10[K-j];
  static u64 B[16][24],Qc[16][24];
  double t1=now(),tq=0;
  for(u32 s=0;s<=np;s++){
    if(s){
      u64 p=primes[s-1],sp=L[p-1],p2=p*p;
      u64 kmax=X/p2;if(kmax>R)kmax=R;
      u64 kb=R/p;if(kb>kmax)kb=kmax;
      for(u64 k=1;k<=kb;k++)H[k]-=H[k*p]-sp;
      for(u64 k=kb+1;k<=kmax;k++)H[k]-=L[qdiv(X,k*p)]-sp;
      if(p2<=R)for(u64 i=R;i>=p2;i--)L[i]-=L[i/p]-sp;
    }
    if(cnt[s]==cnt[s+1])continue;
    double ta=now();
    for(u32 qi=cnt[s];qi<cnt[s+1];qi++){
      Pair*q=&qs[order[qi]];
      u64 m=q->m,z=q->z;
      for(int j=0;j<=K;j++){
        if(m*(z+1)>xs[j])continue;
        u64 Y=xs[j]/m,d=p10[K-j]*m;
        u64 Sv=(d<=R)?H[d]:L[qdiv(X,d)];
        B[q->fam][j]+=Sv-pi_small(z<Y?z:Y);
        Qc[q->fam][j]++;
      }
    }
    tq+=now()-ta;
  }
  double t2=now();
  fprintf(stderr,"X=%llu R=%u pairs=%llu zmax=%u prep=%.2f sweep=%.2f queries=%.2f total=%.2f\n",
          X,R,nq,zmax,t1-t0,t2-t1,tq,t2-t0);
  for(int f=0;f<T;f++){
    printf("%s",f?"dense":"practical");
    if(f)printf(" %d",f+1);
    printf(" counts");
    for(int j=0;j<=K;j++)printf(" %llu",xs[j]-B[f][j]);
    printf("\nactive");
    for(int j=0;j<=K;j++)printf(" %llu",Qc[f][j]);
    printf("\n");
  }
  printf("pi %llu\n",H[1]);
  return 0;
}
