// Independent integer oracle. Run with c++ -std=c++17 -O2 check.cpp && ./a.out
#include <array>
#include <iostream>
using V = std::array<int, 3>;
using M = std::array<V, 3>;
V apply_matrix(const M& a, const V& x, bool transpose) {
  V out{};
  for (int i=0;i<3;++i)
    for (int j=0;j<3;++j)
      out[i] += (transpose ? a[j][i] : a[i][j])*x[j];
  return out;
}
int main() {
  int proper=0, reflected=0, rejected=0, partial=0, wrong_inverse=0;
  for(int k=0;k<19683;++k) {
    M a{};
    int t=k;
    for(auto& row:a) for(int& x:row) {x=t%3-1; t/=3;}
    // Integral orthogonal matrices have one nonzero per row and column.
    bool permutation=true;
    for(int i=0;i<3;++i) {
      int row=0,col=0;
      for(int j=0;j<3;++j) {row+=a[i][j]!=0;col+=a[j][i]!=0;}
      permutation &= row==1 && col==1;
    }
    bool all=true, basis=true, first_two=true, twice=true;
    for(int j=0;j<27;++j) {
      V x{j%3-1,(j/3)%3-1,j/9-1};
      auto y=apply_matrix(a,x,false);
      bool ok=apply_matrix(a,y,true)==x;
      all &= ok;
      twice &= apply_matrix(a,y,false)==x;
      if(x==V{1,0,0} || x==V{0,1,0}) first_two &= ok;
      if(x==V{1,0,0} || x==V{0,1,0} || x==V{0,0,1}) basis &= ok;
    }
    if(all!=basis || basis!=permutation) return 1;
    partial += first_two && !all;
    wrong_inverse += twice != all;
    if(!all) {++rejected;continue;}
    int d=0;
    for(int i=0;i<3;++i) {
      int j=(i+1)%3,l=(i+2)%3;
      d+=a[0][i]*(a[1][j]*a[2][l]-a[1][l]*a[2][j]);
    }
    if(d==1) ++proper; else if(d==-1) ++reflected; else return 2;
  }
  std::cout<<"proper "<<proper<<" reflected "<<reflected<<" rejected "<<rejected
    <<" two_basis_false_accepts "<<partial<<" omitted_transpose_disagreements "<<wrong_inverse<<"\n";
  return !(proper==24 && reflected==24 && rejected==19635 && partial && wrong_inverse);
}
