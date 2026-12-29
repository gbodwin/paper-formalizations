// PatchCode fields followed by a literal residual graph. X=W={0,...,6},
// U={0,...,3}, q=2, f=1. Test local correctness, with no rate claim.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
#ifdef NDEBUG
#error Enable assertions
#endif
constexpr unsigned n=7,edges=21,U=15,INF=64;
using Adj=array<unsigned,n>;
using Key=array<uint8_t,19>;
using Matrix=array<unsigned,n*n>;
struct Entry {Key code; unsigned graph;};
unsigned bit(unsigned v){return 1u<<v;}
Adj adjacency(unsigned G){
    Adj A{};
    unsigned k=0;
    for(unsigned i=0;i<n;i++) for(unsigned j=i+1;j<n;j++,k++)
        if(G&bit(k)){A[i]|=bit(j); A[j]|=bit(i);}
    assert(k==edges);
    return A;
}
Key encode(unsigned G){
    Adj A=adjacency(G);
    Key key{};
    unsigned pos=0;
    array<unsigned,4> near{};
    for(unsigned i=0;i<4;i++) for(unsigned j=i;j<4;j++){
        unsigned common=A[i]&A[j];
        if(popcount(common)>2){near[i]|=bit(j);near[j]|=bit(i);}
        else key[pos]=common;
        pos++;
    }
    // Any group has size >=3. At most one can be extracted here.
    unsigned group=0;
    for(unsigned g=U;g>0;--g){
        if(popcount(g)<3)continue;
        bool ok=true;
        for(unsigned i=0;i<4;i++)if((g&bit(i)) && ((near[i]&g)!=g))ok=false;
        if(ok){group=g;break;}
    }
    key[pos++]=group;
    for(unsigned y=0;y<n;y++){
        unsigned row=A[y]&U, literal=0;
        for(unsigned i=0;i<4;i++)
            if((row&~group&bit(i)) && (row&near[i])==row)literal|=bit(i);
        assert(popcount(literal)<=2);
        key[pos++]=literal|(popcount(row&group)<<4);
    }
    // In lexicographic order the last three unordered edges are 45,46,56.
    key[pos++]=G>>18;
    assert(pos==key.size());
    return key;
}
Matrix distances(unsigned G){
    Adj A=adjacency(G);
    Matrix out{};
    for(unsigned x=0;x<n;x++) for(unsigned y=0;y<n;y++)
        out[x*n+y]=x==y?0:(A[x]&bit(y))?1:INF;
    for(unsigned k=0;k<n;k++) for(unsigned i=0;i<n;i++) for(unsigned j=0;j<n;j++)
        out[i*n+j]=min(out[i*n+j],out[i*n+k]+out[k*n+j]);
    return out;
}
bool valid(unsigned actual,unsigned answer){
    if(actual==INF || answer==INF)return actual==answer;
    return actual<=answer && answer<=3*actual;
}
int main(){
    vector<Entry> entries;
    entries.reserve(bit(edges));
    for(unsigned g=0;g<bit(edges);g++)entries.push_back({encode(g),g});
    sort(entries.begin(),entries.end(),[](const Entry& x,const Entry& y){return x.code<y.code;});
    uint64_t classes=0,collisions=0,members=0,largest=0,checks=0,nonexact=0;
    uint64_t arbitraryErrors=0,targetOnlyErrors=0,diagonal=0,unreachable=0,strict=0,onlyOne=0;
    for(size_t start=0,end;start<entries.size();start=end){
        end=start+1;
        while(end<entries.size() && entries[start].code==entries[end].code)++end;
        classes++;
        largest=max<uint64_t>(largest,end-start);
        // Every singleton code has an exact compatible reader by definition.
        if(end==start+1)continue;
        collisions++;
        members+=end-start;
        for(unsigned fault=0;fault<=edges;fault++){
            unsigned mask=fault?bit(fault-1):0;
            Matrix reader{},fullMax{};
            vector<Matrix> legal,all;
            for(size_t i=start;i<end;i++){
                unsigned g=entries[i].graph;
                Matrix d=distances(g&~mask);
                for(unsigned k=0;k<n*n;k++)fullMax[k]=max(fullMax[k],d[k]);
                all.push_back(d);
                if(mask && !(g&mask))continue;
                legal.push_back(d);
                for(unsigned k=0;k<n*n;k++)reader[k]=max(reader[k],d[k]);
            }
            onlyOne+=legal.size()==1;
            // Relaxing the source requirement too tests a genuinely different domain.
            for(const auto& d:all) for(unsigned k=0;k<n*n;k++)
                arbitraryErrors+=!valid(d[k],fullMax[k]);
            for(const auto& d:legal) for(unsigned k=0;k<n*n;k++){
                assert(valid(d[k],reader[k]));
                checks++;
                diagonal+=k/n==k%n;
                unreachable+=d[k]==INF;
                nonexact+=d[k]!=reader[k];
                strict+=d[k]>0 && 3*d[k]==reader[k];
                targetOnlyErrors+=!valid(d[k],fullMax[k]);
            }
        }
    }
    cout<<"Graphs "<<entries.size()<<", distinct records "<<classes<<", nonsingletons "<<collisions
        <<", graphs in nonsingletons "<<members<<", largest class "<<largest<<"\n"
        <<"Legal ordered queries in nonsingletons "<<checks<<", diagonal "<<diagonal
        <<", disconnected "<<unreachable<<", nonexact "<<nonexact<<", positive stretch exactly three "<<strict<<"\n"
        <<"Class/failure cases with one compatible graph "<<onlyOne
        <<", violations when also maximizing over illegal graphs "<<targetOnlyErrors<<"\n"
        <<"Violations under arbitrary labels on both sides "<<arbitraryErrors<<endl;
    assert(collisions && nonexact && strict && onlyOne && targetOnlyErrors==0 && arbitraryErrors>0 && unreachable && diagonal);
}
