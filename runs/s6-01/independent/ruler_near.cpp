// Post-run checker for a specified finite intersection neighborhood.
// Input: 29 coordinates, length limit, number of changed marks, window policy.
// Policy 0 allows any translate, 1 fixes output coordinates to [0,limit].
// Policy 2 also requires retaining 0 and inserting the target at the right end.
// All policies classify by EXACT original membership; combine deletion sizes
// 0..k to judge claims about "at least 29-k", and transform orientation if needed.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using Mask=uint32_t;
using std::vector;
int main(){
    vector<int> s(29);for(auto& v:s)if(!(std::cin>>v))return 2;
    int limit,k,policy;if(!(std::cin>>limit>>k>>policy)||k<0||k>10)return 2;
    const Mask universe=(1u<<29)-1;
    std::unordered_map<Mask,vector<int>> available;
    std::array<vector<Mask>,1300> pairs;
    for(int i=0;i<29;++i)for(int j=0;j<i;++j){
        int delta=s[i]-s[j];if(delta<=0||delta>=int(pairs.size())||!pairs[delta].empty())return 2;
        pairs[delta].push_back((1u<<i)|(1u<<j));
    }
    unsigned long long assignments=0,nodes=0,cores=0;bool solved=false;
    int lo=policy?0:s.front()-limit,hi=policy?limit:s.back()+limit;
    vector<int> positions;
    if(policy==2)positions.push_back(limit);
    for(int x=lo;x<=hi;++x)if(policy!=2||x!=limit)positions.push_back(x);
    std::unordered_set<Mask> end_cores;
    for(int x:positions){
        if(std::find(s.begin(),s.end(),x)!=s.end())continue;
        vector<Mask> clauses;std::array<Mask,1900> same{};
        for(int j=0;j<29;++j){
            int z=abs(x-s[j]);Mask bit=1u<<j;
            if(z>limit||(policy&&(s[j]>limit||s[j]<0))){clauses.push_back(bit);continue;}
            if(same[z])clauses.push_back(same[z]|bit);
            same[z]=bit;
            for(auto match:pairs[z])clauses.push_back(match|bit);
            for(int i=0;i<j;++i)if(s[j]-s[i]>limit)clauses.push_back((1u<<i)|bit);
        }
        std::sort(clauses.begin(),clauses.end(),[](auto a,auto b){int pa=__builtin_popcount(a),pb=__builtin_popcount(b);return pa!=pb?pa<pb:a<b;});
        clauses.erase(std::unique(clauses.begin(),clauses.end()),clauses.end());
        std::unordered_set<Mask> visited,hits;
        auto expand=[&](auto&& self,Mask d,int start,int left)->void{
            if(!left){if(policy!=2||(!(d&1u)&&(x==limit||end_cores.count(d))))hits.insert(d);return;}
            for(int j=start;j<29;++j)if(!(d&(1u<<j)))self(self,d|(1u<<j),j+1,left-1);
        };
        auto branch=[&](auto&& self,Mask d)->void{
            if(!visited.insert(d).second)return;
            unsigned used=__builtin_popcount(d);Mask h=0;
            for(Mask clause:clauses)if(!(clause&d)){
                h=clause;break;
            }
            if(!h){expand(expand,d,0,k-used);return;}
            if(used>=unsigned(k))return;
            while(h){Mask z=h&-h;h^=z;self(self,d|z);}
        };
        branch(branch,0);
        if(policy==2&&x==limit)end_cores=hits;
        for(auto h:hits){available[h].push_back(x);++assignments;}
    }
    vector<int> witness;
    for(const auto &row:available){
        Mask D=row.first;const vector<int>& can=row.second;
        if(int(can.size())<k)continue;
        vector<int> chosen;for(int i=0;i<29;++i)if((universe^D)&(1u<<i))chosen.push_back(s[i]);
        if(chosen.back()-chosen.front()>limit)continue;
        ++cores;std::array<bool,1300> diffs{};
        for(unsigned j=0;j<chosen.size();++j)for(unsigned i=0;i<j;++i)diffs[chosen[j]-chosen[i]]=true;
        auto extend=[&](auto&& self,int start,int left)->bool{
            ++nodes;if(!left){if(policy==2&&std::find(chosen.begin(),chosen.end(),limit)==chosen.end())return false;witness=chosen;return true;}
            for(int i=start;i<=int(can.size())-left;++i){
                int x=can[i];vector<int> fresh;bool ok=true;
                for(int y:chosen){
                    int dist=abs(x-y);
                    if(dist>limit||diffs[dist]){ok=false;break;}
                    diffs[dist]=true;fresh.push_back(dist);
                }
                if(ok){chosen.push_back(x);if(self(self,i+1,left-1))return true;chosen.pop_back();}
                for(int dist:fresh)diffs[dist]=false;
            }
            return false;
        };
        if(extend(extend,0,k)){solved=true;break;}
    }
    std::cout<<k<<" "<<assignments<<" "<<available.size()<<" "<<cores<<" "<<nodes<<" "<<solved;
    for(int x:witness)std::cout<<" "<<x;
    std::cout<<"\n";
}
