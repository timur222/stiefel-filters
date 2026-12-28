/* Independent quadrature of the ordered spectral angles, any degree n>=2.
 * gcc -O3 -std=gnu11 haar_angles.c -o haar_angles -lquadmath -lm
 * ./haar_angles 4 44             degree, order
 * ./haar_angles 4 44 0 2        same, restrict to sectors 0..2
 */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <time.h>
#include <assert.h>

#ifdef HAAR_DD
#include "haar_angles_dd.h"
#else
typedef __float128 R;
extern R atan2q(R, R), sinq(R), cosq(R), sqrtq(R);
extern int quadmath_snprintf (char *, size_t, const char *, ...);
#endif
#define LIMIT 256
#define MAXN 64
static const R pi = 3.1415926535897932384626433832795028841971694Q;
static R cot2[MAXN], cut;
static int n,d;
static inline R sq(R x) { return x*x; }
static inline R cube(R x) { return x*x*x; }
static inline R powi(R x, int b) {
    R y=1;
    for (;b>0;b/=2,x=x*x) if (b%2) y*=x;
    return y;
}
typedef struct { R x, w; } Point;
static void gl(int m, Point G[]) {
    for (int k=1;2*k<=m+1;k++) {
        R x=cos((double)pi*(k-0.25)/(m+0.5));
        for (int r=0;r<12;r++) {
            R p=1,b=0;
            for (int i=1;i<=m;i++) {
                R s=p;
                p=((2*i-1)*x*p-(i-1)*b)/i;
                b=s;
            }
            R dp=m*(x*p-b)/(sq(x)-1);
            R z=p/dp;
            if (sq(z)<1e-64Q) {
                R w=1/((1-sq(x))*sq(dp));
                G[k-1]=(Point){(1-x)/2,w};
                G[m-k]=(Point){(1+x)/2,w};
                break;
            }
            x-=z;
            assert(r<11);
        }
    }
}
/* S_j = (X_{n-j} - A)/((1-X_{n-j}) sqrt(A)), S_{n-j}=1/S_j. */
static void contacts(R a, R S[]) {
    R l[32],r[32];
    int m=0;
    for (R b=a; b<1-1e-32Q;) {
        assert(m<32);
        l[m]=b;
        r[m]=sq(1+b)/4;
        b=2*sqrtq(b)/(1+b);
        m++;
    }
    for (int j=1;2*j<n;j++) {
        R u=cot2[j];
        for (int i=m-1;i>=0;i--) u*= (u*r[i]+l[i])/(u+1);
        S[j]=u/a;
        S[n-j]=1/S[j];
    }
    if (n%2==0) S[d]=1;
}
typedef struct { R y[9]; } Moments;
typedef struct { R s,c; Moments M; } Angle;
/* T_j(x)=integral of sin(v)^j sin(q-v)^(10-j), 0<v<x.
 * L=sin(x), R1=sin(q-x), R2=cos(q-x). */
static Moments T(R x,R s,R c,R L,R R1,R R2) {
    const R ss=s*s,rr=R1*R1;
    R a=s*c,b=R1*R2;
    for (int j=2;j<=10;j+=2) {
        x=((j-1)*x-a+b)/j;
        a*=ss;
        b*=rr;
    }
    Moments H;
    H.y[0]=x;
    R prev=0,term=rr*sq(sq(rr));
    R ratio = R1==0 ? (R)0 : L/R1;
    for (int k=0;k<=7;k++) {
        R z = (k*prev+(2*k-10)*c*x-s*(term-(k==0 ? ss*sq(sq(ss)) : 0)))/(10-k);
        prev=x;
        x=z;
        term*=ratio;
        H.y[k+1]=x;
    }
    return H;
}
static Angle angle(R q) {
    R s=sinq(q),c=cosq(q);
    return (Angle){s,c,T(q,s,c,s,0,1)};
}
static Moments partial(Angle Q,R k) {
    R s=Q.s,c=Q.c;
    R z=1/sqrtq(sq(s)+sq(k+c));
    return T(atan2q(s,k+c),s,c,s*z,k*s*z,(1+k*c)*z);
}
/* D = sum M_0 M_2 - M_1^2. */
static R determinant(Angle Q,R h,const R S[],R a,R b,R c) {
    const R pol[5]={a*a,2*a*b,2*a*c+b*b,2*b*c,c*c};
    R prev[3]={0},ans=0;
    for (int j=1;j<=n;j++) {
        Moments Y = j==n ? Q.M : partial(Q,h*S[j]);
        R now[3]={0};
        for (int i=0;i<5;i++)
            for (int k=0;k<3;k++) now[k]+=pol[i]*Y.y[6+k-i];
        ans+=(now[0]-prev[0])*(now[2]-prev[2])-sq(now[1]-prev[1]);
        for (int k=0;k<3;k++) prev[k]=now[k];
    }
    return ans;
}
static R acute(int order,const Point G[]) {
    R total=0;
    for (int i=0;i<order;i++) {
        R q=pi*G[i].x/2;
        Angle Q=angle(q);
        R s=Q.s,c=Q.c;
        R t=pi-q,sum=0;
        for (int j=0;j<order;j++) {
            R y=G[j].x;
            R p=t*y*y*(3-2*y);
            R sp=sinq(p),cp=cosq(p),se=s*cp+c*sp,ce=c*cp-s*sp;
            R v=0;
            for (int k=0;k<order;k++) {
                R z=G[k].x;
                R a=p*cube(z)/2;
                R sa=sinq(a),ca=cosq(a);
                R sr=sp*ca-cp*sa,sqr=se*ca-ce*sa,sqa=s*ca+c*sa;
                R f=sa*sr,g=sqa*sqr,h=sqa/sa*sqrtq(f/g);
                R S[MAXN];
                contacts(sqrtq(f/g),S);
                v+=G[k].w*3*a/z*sq(f*g)*determinant(Q,h,S,sqa*sr,f+g,sa*sqr);
            }
            sum+=G[j].w*6*t*y*(1-y)*se*se*v;
        }
        total+=G[i].w*sum/sq(sq(sq(s)));
    }
    return total*2;
}
typedef struct { R z,z2,weight,S[MAXN]; } Row;
static Row row(R x,int m) {
    R z=m%2 ? sqrtq(powi(x,m)) : powi(x,m/2);
    R z2=z*z;
    Row L={z,z2,cube(z2)*sq(1-z2)*m/(2*x),{0}};
    contacts(z,L.S);
    return L;
}
static R integrand(Angle Q,const Row *L,R h) {
    R a=L->z*h,c=L->z/h;
    R den=(1+a*(a-2*Q.c))*(1+c*(c-2*Q.c));
    R w=sq(Q.s)/den;
    return L->weight*sq(cube(w))*determinant(Q,h,L->S,a,1+L->z2,c);
}
/* kind=0 for tail, 1..floor(n/2) for gaps.
 * For a gap j use v=h/S_j, for the tail v=S_1/h.
 * For odd n the lower gap starts at h=1. */
static R gap(int order,const Point G[],int kind,int flip) {
    R total=0;
    int lower=(kind==d && n%2==1);
    Angle Q[LIMIT];
    for (int k=0;k<order;k++) Q[k]=angle(pi*(1-G[k].x/2));
    for (int i=0;i<order;i++) {
        R x=G[i].x;
        for (int j=0;j<order;j++) {
            R y=G[j].x;
            R r=flip ? x*y : x;
            R b=flip ? x : x*y;
            Row L=row(r,lower?2*n:n);
            R v0=kind==0 ? 0 : lower ? 1/L.S[d] : L.S[kind+1]/(cut*L.S[kind]);
            R v=v0+(cut-v0)*b;
            R jac=x*(cut-v0)/v;
            R h=kind==0 ? L.S[1]/v : v*L.S[kind];
            R z=0;
            for (int k=0;k<order;k++) z+=G[k].w*integrand(Q[k],&L,h);
            total+=G[i].w*G[j].w*jac*z;
        }
    }
    return 4*total;
}
/* Split both sides of h=S_j using a Duffy map. */
static R touch(int order,const Point G[],int kind,int flip) {
    int pos=kind/2+1;
    int above=kind%2==0;
    Row L[LIMIT];
    for (int k=0;k<order;k++) L[k]=row(G[k].x,n);
    R total=0;
    for (int i=0;i<order;i++) {
        R x=G[i].x;
        for (int j=0;j<order;j++) {
            R y=G[j].x;
            R a=flip ? x*y : x;
            R b=flip ? x : x*y;
            Angle Q=angle(pi*(1-a/2));
            R v=1-(1-cut)*b;
            R jac=x*(1-cut)/v;
            R z=0;
            for (int k=0;k<order;k++) {
                R h=L[k].S[pos]*(above ? 1/v : v);
                z+=G[k].w*integrand(Q,&L[k],h);
            }
            total+=G[i].w*G[j].w*jac*z;
        }
    }
    return 4*total;
}
static void show(int sector,R value,clock_t start) {
    char out[96];
    quadmath_snprintf(out,sizeof(out),"%.32Qg",(__float128)value);
    printf("%3d %s %.2fs\n",sector,out,(double)(clock()-start)/CLOCKS_PER_SEC);
    fflush(stdout);
}
int main(int argc,char **argv) {
    if (argc!=3 && argc!=5) {
        fprintf(stderr,"usage: %s n order [first_sector last_sector]\n",argv[0]);
        return 1;
    }
    n=atoi(argv[1]);
    d=n/2;
    int order=atoi(argv[2]);
    if (n<2 || n>MAXN || order<2 || order>LIMIT) {
        fprintf(stderr,"expected degree 2..%d and order 2..%d\n",MAXN,LIMIT);
        return 1;
    }
#ifdef HAAR_DD
    /* The fast mode needs the smaller exponent range of binary64. */
    if (n>10 || order>80) {
        fprintf(stderr,"use the default binary128 mode for n>10 or order>80\n");
        return 1;
    }
#endif
    int sectors=2*(n-1+(n+1)/2);
    int first=argc==3 ? 0 : atoi(argv[3]),last=argc==3 ? sectors : atoi(argv[4]);
    if (first<0 || last>sectors || first>last) {
        fprintf(stderr,"expected 0 <= first_sector <= last_sector <= %d\n",sectors);
        return 1;
    }
    Point G[LIMIT];
    gl(order,G);
    for(int j=1;j<=d;j++) {
        R q=pi*j/(2*n);
        cot2[j]=sq(cosq(q)/sinq(q));
    }
    cut=.62Q;
    if (d>=2 && cot2[d]/cot2[d-1]>sq(.55Q))
        cut=(1+sqrtq(cot2[d]/cot2[d-1]))/2;
    if (n%2==1 && 1/cot2[d]>cut) cut=(1+1/cot2[d])/2;
    R norm=536870912/(6*sq(sq(pi)));
    R sum=0;
    clock_t start=clock();
    for (int i=first;i<=last;i++) {
        int kind=(i-1)/2,flip=(i-1)%2;
        R value=i==0 ? acute(order,G) : kind<n-1 ? touch(order,G,kind,flip) : gap(order,G,kind-n+1,flip);
        value*=norm;
        sum+=value;
        show(i,value,start);
    }
    show(-1,sum,start);
    return 0;
}
