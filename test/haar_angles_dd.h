/* Optional double-double arithmetic for haar_angles.c. Compile as GNU C++17
 * with -DHAAR_DD -ffp-contract=off, round to nearest, no fast-math.
 * This is a numerical cross-check, not an interval implementation.
 */
#pragma once
extern "C" {
extern __float128 atan2q(__float128, __float128), sinq(__float128), cosq(__float128), sqrtq(__float128);
extern int quadmath_snprintf (char *, size_t, const char *, ...);
}
struct R {
    double h,l;
    constexpr R():h(0),l(0){}
    constexpr R(double x,double y):h(x),l(y){}
    constexpr R(int x):h(x),l(0){}
    constexpr R(double x):h(x),l(0){}
    constexpr R(__float128 x):h((double)x),l((double)(x-(__float128)h)){}
    explicit operator double() const { return h; }
    explicit operator __float128() const { return (__float128)h+l; }
};
/* Renormalize a two-term expansion. */
inline R fast(double h,double l) {
    double r=h+l;
    return R(r,(h-r)+l);
}
inline R operator-(R x){return R(-x.h,-x.l);}
inline R operator+(R x,R y) {
    double r=x.h+y.h;
    double v=r-x.h;
    double e=(x.h-(r-v))+(y.h-v);
    return fast(r,e+(x.l+y.l));
}
inline R operator-(R x,R y) { return x+(-y); }
inline R operator*(R x,R y) {
    /* Split each leading double into two parts before multiplication. */
    const double s=134217729;
    double r=x.h*y.h;
    double a=x.h*s,b=y.h*s;
    double ah=a-(a-x.h),al=x.h-ah;
    double bh=b-(b-y.h),bl=y.h-bh;
    double e=(((ah*bh-r)+ah*bl)+al*bh)+al*bl;
    return fast(r,e+(x.h*y.l+x.l*y.h));
}
inline R operator/(R x,R y) {
    double t=x.h/y.h;
    R r=x-y*t;
    return fast(t,r.h/y.h);
}
inline R &operator*=(R &x,R y){return x=x*y;}
inline R &operator+=(R &x,R y){return x=x+y;}
inline R &operator-=(R &x,R y){return x=x-y;}
inline bool operator<(R x,R y){return x.h<y.h||(x.h==y.h&&x.l<y.l);}
inline bool operator>(R x,R y){return y<x;}
inline bool operator==(R x,R y){return x.h==y.h&&x.l==y.l;}
inline R sinq(R x){return sinq((__float128)x);}
inline R cosq(R x){return cosq((__float128)x);}
inline R sqrtq(R x){
    double t=sqrt(x.h);
    R r=x-R(t)*R(t);
    return fast(t,r.h/(t+t));
}
inline R atan2q(R y,R x){
    /* The numerator y is positive. Reduce to the nearest multiple
     * of pi/128 and use the arctangent series through degree 19. */
    static R s[130],c[130],a[130],w[10];
    if (s[1].h==0) {
        for(int k=0;k<=128;k++){
            a[k]=3.1415926535897932384626433832795028841971694Q*k/128;
            s[k]=sinq(a[k]);c[k]=cosq(a[k]);
        }
        for(int i=1;i<=9;i++) w[i]=R(i%2?-1:1)/(2*i+1);
    }
    int k=(int)(atan2(y.h,x.h)*(128/M_PI)+.5);
    assert(k>=0 && k<=128);
    R u=(c[k]*y-s[k]*x)/(c[k]*x+s[k]*y),v=u*u;
    R p=w[9];
    for(int i=8;i>0;i--) p=w[i]+p*v;
    return a[k]+u+u*v*p;
}
