// Enumerate compressed boards by the occupied middle rows and columns.
// The first and last three lines in each direction are kept even when empty.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

int weight(int mask) { return __builtin_popcount(static_cast<unsigned>(mask)); }
using Masks = std::array<std::vector<int>,5>;
Masks by_weight(int width) {
  Masks result;
  for (int m=0;m<(1<<width);++m)
    if(weight(m)<=4) result[weight(m)].push_back(m);
  return result;
}
using Count = std::uint64_t;
struct Core {
  int R,C,h,w,kh,kw,full;
  std::vector<int> rows;
  Masks row_masks, col_masks;
  // hist[a][b] counts board/gap patterns with exactly a,b positive gaps.
  Count hist[10][10]{};
  Core(int r,int c):R(r),C(c),h(r+6),w(c+6),kh(r+3),kw(c+3),full((1<<w)-1),
    rows(h),row_masks(by_weight(kw)), col_masks(by_weight(kh)) {}

  void gaps() {
    // A positive gap can only remove connections between ones.
    int occupied_columns=0;
    for(int i=0;i<h;++i) {
      int x=rows[i], near=(x<<1)|(x>>1);
      if(i>0) near|=rows[i-1];
      if(i+1<h) near|=rows[i+1];
      if(x & ~near) return;
      occupied_columns|=x;
    }
    int middle=((1<<C)-1)<<3;
    if((occupied_columns&middle)!=middle) return;
    // At retained cells a gap replaces an adjacent line by zeros. Cells
    // inside an inserted zero line have a same-colored neighbor on that line.
    std::array<int,14> vertical_need;
    for(int rg=0;rg<(1<<(R+1));++rg) {
      int cuts=rg<<2;
      for(int i=0;i<h;++i) {
        int x=rows[i];
        int miss=full;
        if(i>0) miss &= x^((cuts&(1<<(i-1)))?0:rows[i-1]);
        if(i+1<h) miss &= x^((cuts&(1<<i))?0:rows[i+1]);
        vertical_need[i]=miss;
      }
      for(int cg=0;cg<(1<<(C+1));++cg) {
        int after=cg<<2;
        bool ok=true;
        for(int i=0;i<h && ok;++i) {
          int x=rows[i];
          int missLeft=(x^((x&~after)<<1))|1;
          int missRight=(x^((x>>1)&~after))|(1<<(w-1));
          ok=!(vertical_need[i] & missLeft & missRight);
        }
        if(ok) ++hist[weight(rg)][weight(cg)];
      }
    }
  }
  void bottom(int i) {
    if(i==3) { gaps(); return; }
    int a=rows[i]&7,c=(rows[i]>>kw)&7;
    for(int lower:row_masks[weight(rows[i]&((1<<kw)-1))]) {
      if((lower&c&~a)||((~lower)&a&~c)) continue;
      rows[kh+i]=lower|(((lower^a^c)&7)<<kw);
      bottom(i+1);
    }
  }
  void right(int j) {
    if(j==3) {
      for(int i=3;i<kh;++i) if(rows[i]==0) return;
      bottom(0); return;
    }
    int sum=0;
    for(int i=0;i<kh;++i) sum+=(rows[i]>>j)&1;
    for(int mask:col_masks[sum]) {
      for(int i=0;i<kh;++i) rows[i]|=((mask>>i)&1)<<(kw+j);
      right(j+1);
      for(int i=0;i<kh;++i) rows[i]&=~(1<<(kw+j));
    }
  }
  void base() {
    int columns=0,emptyRows=0,rightOnes=0,bottomOnes=0;
    for(int i=0;i<kh;++i) {
      columns|=rows[i];
      emptyRows+=(i>=3 && rows[i]==0);
      rightOnes+=weight(rows[i]&7);
      if(i<3) bottomOnes+=weight(rows[i]);
    }
    if(emptyRows<=rightOnes && C-weight(columns>>3)<=bottomOnes) right(0);
  }
  void choose(int start,int left) {
    if(left==0) { base(); return; }
    for(int u=start;u<=kh*kw-left;++u) {
      rows[u/kw]|=1<<(u%kw);
      choose(u+1,left-1);
      rows[u/kw]&=~(1<<(u%kw));
    }
  }
};
int main() {
  for(int r=0;r<=8;++r) for(int c=r;c+r<=8;++c) {
    Core b(r,c);b.choose(0,4);
    for(int a=0;a<=r+1;++a) for(int d=0;d<=c+1;++d) if(b.hist[a][d]) {
      std::cout<<r<<" "<<c<<" "<<a<<" "<<d<<" "<<b.hist[a][d]<<"\n";
      if(r!=c) std::cout<<c<<" "<<r<<" "<<d<<" "<<a<<" "<<b.hist[a][d]<<"\n";
    }
    std::cout.flush();
  }
}
