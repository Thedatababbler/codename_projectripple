// Independent C1 single-cut repair experiment audit. Both endpoints remain fixed.
#include <array>
#include <iostream>
#include <vector>
#include <algorithm>
#include <unordered_set>
using std::vector; using Mask=unsigned;
int main(){
 vector<int> orig(29);for(int &v:orig)if(!(std::cin>>v))return 2;
 int cases=0,legalcores=0,box=0,live=0;unsigned long long nodes=0;
 for(int i=1;i<29;++i)for(int t=1;t<orig[i]-orig[i-1];++t){
  ++cases;auto a=orig;for(int j=i;j<29;++j)a[j]-=t;int len=a.back();const Mask internal=((1u<<28)-2);
  std::array<vector<Mask>,624> ds;vector<Mask> debt;
  for(int b=0;b<29;++b)for(int c=0;c<b;++c){
   Mask m=((1u<<b)|(1u<<c))&internal;auto& ls=ds[a[b]-a[c]];
   for(auto old:ls)debt.push_back(m|old);
   ls.push_back(m);
  }
  std::sort(debt.begin(),debt.end(),[](Mask x,Mask y){return __builtin_popcount(x)<__builtin_popcount(y);});
  std::unordered_set<Mask> visited,all;
  auto supersets=[&](auto&& self,Mask m,int j,int count)->void{
   if(count==5){all.insert(m);return;}
   for(int k=j;k<28;++k)if(!(m&(1u<<k)))self(self,m|(1u<<k),k+1,count+1);
  };
  auto hit=[&](auto&& self,Mask m)->void{
   if(!visited.insert(m).second)return;
   int k=__builtin_popcount(m);
   for(auto x:debt)if(!(m&x)){
    if(k<5)while(x){auto b=x&-x;x^=b;self(self,m|b);}
    return;
   }
   supersets(supersets,m,1,k);
  };
  hit(hit,0);
  if(!all.empty())++live;
  for(Mask m:all){
   ++legalcores;
   std::array<unsigned char,624> used{};used[0]=1;vector<int> core;
   for(int j=0;j<29;++j)if(!(m&(1u<<j))){
    for(int z:core){auto d=a[j]-z;if(used[d])return 3;used[d]=1;}
    core.push_back(a[j]);
   }
   vector<int> single;
   for(int x=1;x<len;++x){
    std::array<bool,624> local{};bool ok=true;
    for(int y:core){int d=abs(x-y);if(used[d]||local[d]){ok=false;break;}local[d]=true;}
    if(ok)single.push_back(x);
   }
   if(single.size()<5)continue;
   ++box;
   auto extend=[&](auto&& self,int at,int n)->bool{
    ++nodes;if(!n)return true;
    for(int pos=at;pos+n<=int(single.size());++pos){
     int x=single[pos];vector<int> ds;bool ok=true;
     for(int y:core){int d=abs(x-y);if(used[d]){ok=false;break;}used[d]=1;ds.push_back(d);}
     if(ok){core.push_back(x);if(self(self,pos+1,n-1))return true;core.pop_back();}
     for(int d:ds)used[d]=0;
    }
    return false;
   };
   if(extend(extend,0,5))return 4;
  }
 }
 std::cout<<cases<<" "<<live<<" "<<legalcores<<" "<<box<<" "<<nodes<<"\n";return 0;
}
