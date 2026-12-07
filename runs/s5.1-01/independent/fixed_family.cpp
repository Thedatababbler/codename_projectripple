// Independent extension check. Test forbidden triples of columns directly by their common row masks.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
constexpr int universe=8192;
int pop[universe], target, removed_count;
vector<int> seed,keep,deleted,additions;
uint64_t families=0,solutions=0,subproblems=0;
int first_found=0;
vector<vector<int>> case_rows;
array<vector<int>,14> blocks;
bool compatible(int m) {
    for(int a:additions) {
        int ab=m&a;
        if(pop[ab]<3) continue;
        for(int k:keep) if(pop[ab&k]>=3) return false;
    }
    for(size_t i=0;i<additions.size();++i)
        for(size_t j=0;j<i;++j) if(pop[m&additions[i]&additions[j]]>=3) return false;
    return true;
}
bool search(int count,int required,int maxw,int maxmask) {
    ++subproblems;
    if(count==0) return required<=0;
    for(int w=maxw;w>=0 && count*w>=required;--w) {
        for(int m:blocks[w]) {
            if(w==maxw && m>maxmask) break;
            if(!compatible(m)) continue;
            additions.push_back(m);
            if(search(count-1,required-w,w,m)) return true;
            additions.pop_back();
        }
    }
    return false;
}
void check_base() {
    ++families;keep.clear();additions.clear();
    int weight=0;
    for(int i=0;i<(int)seed.size();++i)
        if(!binary_search(deleted.begin(),deleted.end(),i)) {keep.push_back(seed[i]);weight+=pop[seed[i]];}
    // If two retained columns share these rows, including any three of them in a new column is illegal.
    vector<int> pair_intersections;
    for(size_t i=0;i<keep.size();++i)for(size_t j=0;j<i;++j)if(pop[keep[i]&keep[j]]>=3)pair_intersections.push_back(keep[i]&keep[j]);
    for(auto &v:blocks) v.clear();
    for(int m=0;m<universe;++m) {
        bool valid=true;
        for(int p:pair_intersections) if(pop[m&p]>=3) {valid=false;break;}
        if(valid) blocks[pop[m]].push_back(m);
    }
    auto before=subproblems;
    bool feasible=search(23-keep.size(),target-weight,13,8191);
    auto row=deleted;row.push_back(feasible);row.push_back(static_cast<int>(subproblems-before));case_rows.push_back(row);
    if(feasible) {++solutions;if(!first_found++){cerr<<"example";for(int m:keep)cerr<<" "<<m;for(int m:additions)cerr<<" "<<m;cerr<<"\n";}}
}
void visit(int next,int left) {
    if(!left) {check_base();return;}
    for(int i=next;i<=(int)seed.size()-left;++i) {deleted.push_back(i);visit(i+1,left-1);deleted.pop_back();}
}
int main(){
    cin>>target>>removed_count;int v;while(cin>>v)seed.push_back(v);
    if(seed.size()!=22 || removed_count<0 || removed_count>6)return 2;
    for(int i=0;i<universe;++i)pop[i]=__builtin_popcount(i);
    for(size_t i=0;i<seed.size();++i)for(size_t j=0;j<i;++j)for(size_t k=0;k<j;++k)if(pop[seed[i]&seed[j]&seed[k]]>=3)return 3;
    visit(0,removed_count);
    cout<<"{\"cases\":"<<families<<",\"feasible\":"<<solutions<<",\"search_nodes\":"<<subproblems<<",\"target\":"<<target<<",\"deleted\":"<<removed_count<<",\"rows\":[";
    for(size_t i=0;i<case_rows.size();++i){if(i)cout<<",";cout<<"[";for(size_t j=0;j<case_rows[i].size();++j){if(j)cout<<",";cout<<case_rows[i][j];}cout<<"]";}cout<<"]}\n";
}
