#include <algorithm>
#include <iostream>
#include <iomanip>
#include <array>
#include <cmath>
using namespace std;
using Order=array<int,6>;
struct V{double x,y,z;};
struct M{double a[9]; V operator()(V v) const {return {a[0]*v.x+a[1]*v.y+a[2]*v.z,a[3]*v.x+a[4]*v.y+a[5]*v.z,a[6]*v.x+a[7]*v.y+a[8]*v.z};}};
int main(){
  M d[6][10]; V start; cin>>start.x>>start.y>>start.z;
  for(auto &row:d)for(auto &m:row)for(auto &x:m.a)if(!(cin>>x))return 1;
  Order o={0,1,2,3,4,5},os[720]; int n=0;do{os[n++]=o;}while(next_permutation(o.begin(),o.end()));
  double best=0;int arg=0; cout<<setprecision(17);
  for(int i=0;i<1000000;i++){
    M m[6]; int t=i; for(int k=0;k<6;k++){m[k]=d[k][t%10]; t/=10;}
    auto v=[&](const Order&a){V r=start;for(int j=5;j>=0;--j)r=m[a[j]](r);return r.z;};
    double ref=v(os[0]), gap=2; int near=0;
    for(int j=1;j<n;j++){double g=abs(ref-v(os[j]));if(g<gap){gap=g;near=j;}if(gap<best-1e-10)break;}
    if(gap>best){best=gap;arg=i;cerr<<i<<" "<<best<<endl;}
    unsigned short id=near;cout.write((const char*)&id,sizeof(id));
  }
  cerr<<"candidate "<<arg<<" "<<setprecision(17)<<best<<endl;
}
