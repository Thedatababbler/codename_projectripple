// Independent audit only. Candidate columns are represented by row sets;
// existing triple loads and forbidden triples are recomputed for every core.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using std::array;
using std::vector;
using Mask=uint32_t;
static int pop(Mask x){return __builtin_popcount(x);}
struct Core {
    vector<Mask> base, pool, chosen, solution;
    array<array<Mask,24>,24> forbidden{};
    unsigned long long visited=0,prefixes=0;
    int target;
    Core(vector<Mask> b,int t): base(std::move(b)),target(t){
        for(int i=0;i<24;++i)for(int j=i+1;j<24;++j)for(int k=j+1;k<24;++k){
            Mask triple=(1u<<i)|(1u<<j)|(1u<<k);int cap=0;
            for(auto c:base)cap+=((c & triple)==triple);
            if(cap>2)throw std::runtime_error("invalid fixed columns");
            if(cap==2)forbidden[i][j]|=1u<<k;
        }
    }
    void generate(Mask m,int lo,Mask banned){
        pool.push_back(m);
        for(int k=lo;k<24;++k){
            if(banned>>k&1)continue;
            Mask ext=banned;
            for(int j=0;j<k;++j)if(m>>j&1)ext|=forbidden[j][k];
            generate(m|(1u<<k),k+1,ext);
        }
    }
    bool solve(int start,int need){
        ++visited;
        int nleft=25-int(base.size()+chosen.size());
        if(!nleft){if(need<=0){solution=base;solution.insert(solution.end(),chosen.begin(),chosen.end());return true;}return false;}
        for(int i=start;i<int(pool.size());++i){
            auto v=pool[i];int w=pop(v);if(nleft*w<need)break;
            ++prefixes;bool ok=true;
            for(int j=0;j<int(chosen.size())&&ok;++j){
                Mask ab=v&chosen[j];
                for(auto c:base)if(pop(ab&c)>=3){ok=false;break;}
                for(int k=0;k<j&&ok;++k)if(pop(ab&chosen[k])>=3)ok=false;
            }
            if(!ok)continue;
            chosen.push_back(v);
            if(solve(i,need-w))return true;
            chosen.pop_back();
        }
        return false;
    }
    bool run(){
        generate(0,0,0);std::sort(pool.begin(),pool.end(),[](Mask a,Mask b){return pop(a)!=pop(b)?pop(a)>pop(b):a<b;});
        int baseweight=0;for(auto c:base)baseweight+=pop(c);
        return solve(0,target-baseweight);
    }
};
int main(){
    int n,target;
    while(std::cin>>n>>target){
        if(n<22||n>25||target<0||target>600)return 2;
        vector<Mask> c(n);for(auto &x:c)if(!(std::cin>>x)||x>=(1u<<24))return 2;
        Core g(c,target);bool found=g.run();std::cout<<found<<" "<<g.pool.size()<<" "<<g.visited<<" "<<g.prefixes;
        if(found)for(auto x:g.solution)std::cout<<" "<<x;
        std::cout<<"\n";
    }
}
