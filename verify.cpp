// Finite proof checker for the projected five-point transversal argument.
// C++20. No graph library, solver, floating point or generated lookup tables.
// All colour numbers and all adjacency/edge masks are zero-based.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using mask=unsigned;
using lists=vector<mask>;
static int wt(mask m){ return popcount(m); }
static mask bit(int i){ return 1u<<i; }
static mask full(int n){return bit(n)-1;}
static void test(bool b,const char* why){if(!b){cerr<<"FAIL "<<why<<endl;exit(1);}}
static mask support(const lists& L){mask x=0;for(auto a:L)x|=a;return x;}
static int occ(const lists& L,mask i){int t=0;for(auto a:L)t+=(a&i)!=0;return t;}
static mask atmost(const lists& L,int m){
    mask x=0;for(int i=0;i<5;i++)if(occ(L,bit(i))<=m)x|=bit(i);
    return x&support(L);
}
static bool hall(const lists& L){
    for(mask w=1;w<=full(L.size());w++){
        mask u=0;for(int j=0;j<int(L.size());j++)if(w&bit(j))u|=L[j];
        if(wt(u)<=wt(w))return false;
    }
    return true;
}
// Isomorphism of rows is computed without permuting the five colours:
// sort the five column words for each permutation of the incidences.
static mask signature(const lists& L, bool pinned=false){
    int d=L.size();array<int,4> order={0,1,2,3};mask best=~0u;
    do{
        array<mask,5> cols={};
        for(int i=0;i<5;i++)for(int j=0;j<d;j++)
            if(L[order[j]]&bit(i)) cols[i]|=bit(j);
        sort(cols.begin(),cols.end());
        mask x=d;for(auto y:cols)x=(x<<4)|y;
        best=min(best,x);
    }while(next_permutation(order.begin()+pinned,order.begin()+d));
    return best;
}
struct Match {mask edges,ends;int size;};
static mask endpoints[28],meet[256],active[1024];
static vector<mask> pay[5];
static vector<Match> matches;
static void build_matching_table(int from,Match M){
    if(M.size)matches.push_back(M);
    for(int e=from;e<28;e++)if(!(endpoints[e]&M.ends))
        build_matching_table(e+1,{M.edges|bit(e),M.ends|endpoints[e],M.size+1});
}
static void init(){
    int e=0;
    for(int j=1;j<=7;j++)for(int i=0;i<j;i++)endpoints[e++]=bit(i)|bit(j);
    for(mask u=0;u<256;u++){
        for(int i=0;i<28;i++)if(u&endpoints[i])meet[u]|=bit(i);
        if(wt(u)<=4)pay[wt(u)].push_back(meet[u]);
    }
    for(mask q=0;q<1024;q++)for(int i=0;i<10;i++)if(q&bit(i))active[q]|=endpoints[i];
    build_matching_table(0,{0,0,0});
    test(matches.size()==763,"K8 matchings");
    sort(matches.begin(),matches.end(),[](auto a,auto b){return a.size<b.size;});
}
// Eligible matching test. All possible matchings of K8, all witnessing
// vertex sets by exact size. A smaller vertex cover can always be padded.
static bool payable(mask req,int size){
    if(size>=7||wt(req)<=size)return true;
    if(size>4){
        for(int u=0;u<256;u++)if(wt(u)==size&&!(req&~meet[u]))return true;
        return false;
    }
    for(mask m:pay[size])if(!(req&~m))return true;
    return false;
}
static bool remove1(mask G,int k){
    for(auto M:matches)if(M.size>=k&&!(M.edges&~G))
        if(payable((G^M.edges)&meet[M.ends],M.size))return true;
    return false;
}
static bool remove2(mask G,int k){
    for(auto M:matches)if(M.size>=k-1&&!(M.edges&~G)&&!(G&~meet[M.ends])){
        mask H=G^M.edges;
        if(payable(H,M.size+2)&&remove1(H,k))return true;
    }
    return false;
}
struct Type{lists L;int b;};
static vector<Type> profiles;
static bool two_overlap(const lists& L){
    for(auto x:L)for(auto y:L)if(wt(x)==2&&wt(y)==2&&wt(x|y)==3)return true;
    return false;
}
// All completions of the retained first-round slots are represented by
// the set of occupied colour masks. Propagate it one slot at a time.
static bool half(const lists& L,mask Q){
    int good=0;
    array<int,5> g={0,1,2,3,4};
    do{
        mask on=0,fail=0;
        for(int i=0;i<int(L.size());i++)
            if(L[i]&bit(g[i]))on|=bit(g[i]);else fail|=bit(i);
        mask attainable=bit(on);
        for(int j=0;j<int(L.size());j++)if(fail&bit(j)){
            for(mask old=attainable;old;old&=old-1){
                mask base=countr_zero(old);
                for(mask t=L[j]&~base;t;t&=t-1)
                    attainable|=bit(base|(t&-t));
            }
        }
        bool ok=true;
        for(mask w=attainable;w;w&=w-1)if(!(Q&~meet[countr_zero(w)]))ok=false;
        good+=ok;
    }while(next_permutation(g.begin(),g.end()));
    return good>=60;
}
static int total=0,survive=0,large=0,bonus=0,bonus2=0;
static void classify(const lists& L){
    if(!hall(L))return;
    int d=L.size();mask key=signature(L);
    static set<mask> done;
    if(!done.insert(key).second)return;
    const mask U=support(L);
    bool two=false;for(auto a:L)two|=wt(a)==2;
    if(d==4){
        test(U==31,"full union d4");
        if(atmost(L,1))return;
        profiles.push_back({L,5});return;
    }
    mask G0=0;
    for(int j=0;j<d;j++)G0|=(meet[bit(j+5)]&meet[L[j]]);
    mask bs=0;
    for(mask Q=0;Q<1024;Q++){
        total++;
        mask G=G0|Q;
        if(remove1(G,1))continue;
        survive++;
        mask B=U|active[Q];int b=wt(B);
        test(b>=4||(d==2&&b==3&&L[0]==B&&L[1]==B),"b<=3");
        test(d!=3||(B==U&&!atmost(L,1)),"degree 3 support");
        test(wt(L[0])>=3||d>1,"one list");
        test(!two_overlap(L),"overlap at low degree");
        if(two&&b>d+1){test(half(L,Q),"half bonus");bonus2++;}
        if(d==3&&b==5&&any_of(L.begin(),L.end(),[](mask a){return a!=31;})){
            test(remove2(G,4),"4 in two phases");large++;
        }
        if(b>d+1){
            bool blocked=false;
            for(mask C=0;C<32;C++)if(wt(C)==d&&!(Q&~meet[C]))blocked=true;
            if(blocked){test(remove2(G,3),"3 in two phases");bonus++;}
        }
        if(b==d+1)test(B==U&&!atmost(L,1),"tight support");
        bs|=bit(b);
    }
    for(int b=d+1;b<=5;b++)if(bs&bit(b)){
        profiles.push_back({L,b});
    }
}
template<class F>static void each(int d,lists& x,int lo,bool sorted,F& fun){
    if(int(x.size())==d){fun(x);return;}
    for(mask a=lo;a<=31;a++)if(wt(a)>=2){
        x.push_back(a);each(d,x,sorted?a:3,sorted,fun);x.pop_back();
    }
}
static void stars(){
    lists x;
    for(int d=1;d<=4;d++)each(d,x,3,true,classify);
    cout<<"graphs "<<total<<" retained "<<survive<<" threshold14 "<<large<<" bonus "<<bonus<<" half "<<bonus2<<" profiles "<<profiles.size()<<endl;
    test(total==102400&&survive==6017&&large==2146&&bonus==3852&&bonus2==421&&profiles.size()==175,"star totals");
}

// Encode a list system as slots containing blocks of five bits. A chosen
// assignment is a subword with one bit in each slot. Iterate injections
// as permutation prefixes, then guess an omitted colour, computing its
// actual unpaid incidences. In two phases guess which of the visits to
// this colour was paid in the first phase.
static mask spread(mask c){return c*33825u;} // 1 + 32 + 1024 + 32768
struct Move {mask first,second,omit,outstanding;};
struct Root{
    int d;
    mask L,allowed,light,medium;
    lists rows;
    vector<mask> assignments;
    vector<Move> one,two;
    Root(lists A, bool adjacent):d((int)A.size()),L(adjacent?A[0]:0),allowed(0),
       light(atmost(A,2)),medium(atmost(A,3)),rows(A){
        if(L){light&=L;medium&=L;}
        for(int j=0;j<d;j++)allowed|=A[j]<<(5*j);
        array<int,5> g={0,1,2,3,4};
        do{
            mask word=0;
            for(int j=0;j<d;j++)word|=bit(g[j]+5*j);
            if(!(word&~allowed))assignments.push_back(word);
            reverse(g.begin()+d,g.end());
        }while(next_permutation(g.begin(),g.end()));
        test(!assignments.empty(),"no injection");
        mask ext=allowed&~(adjacent?31u:0u);
        for(mask i=1;i<=16;i<<=1)if(support(A)&i){
            mask target=ext&spread(i);
            if(wt(target)>2)continue;
            for(mask x:assignments){
                mask missing=target&~x;
                if(adjacent&&wt(missing)<=1)one.push_back({x,0,i,missing});
                if(wt(missing)>1)continue;
                for(mask y:assignments)if(!(x&y)&&!(missing&~y))
                    two.push_back({x,y,i,0});
            }
        }
    }
};
// No cross-subsidy between roots is needed in this test.
static bool twophase(const Root& A,const Root& B){
    mask head=A.L?31:0;
    for(auto x:A.two)for(auto y:B.two){
        if(((x.first^y.first)|(x.second^y.second))&head)continue;
        if(((x.first&y.first)|(x.second&y.second))&~head)continue;
        if(x.omit==y.omit&&(x.omit&A.L&~x.first))continue;
        return true;
    }
    return false;
}
static bool ordinary(const Root& A,const Root& B,mask common){
    mask across=0;
    for(int j=1;j<A.d;j++)if(common&bit(j-1))across|=31u<<(5*j);
    for(auto x:A.one)if(!(x.outstanding&~across))for(auto y:B.one){
        if(x.omit==y.omit&&(x.omit&A.L))continue;
        if((x.first^y.first)&31)continue;
        if(x.first&y.first&across)continue;
        if(x.outstanding&~y.first)continue;
        if(y.outstanding&~(x.first&across))continue;
        return true;
    }
    return false;
}
// Generate both root types independently of graph classification. There
// is no assumption that a permitted tight root occurs in some link.
static bool poss(const lists& L){
    return wt(support(L))==int(L.size())+1&&!atmost(L,1)&&hall(L);
}
struct Count{
    int single=0,base=0,expanded=0,subsets=0,failure=0;
};
// On a shared external slot, only the other second assignment can help.
// Guess one omission in each root and one ordered pair of injections at
// each. The two sets of unpaid incidences must be supplied across.
static vector<Move> shared_moves(const Root& A,mask across){
    vector<Move> v;
    mask ext=A.allowed&~(A.L?31u:0u);
    for(mask i=1;i<=16;i<<=1)if(i&support(A.rows)){
        mask target=ext&spread(i);
        if(wt(target)>3)continue;
        for(mask x:A.assignments)for(mask y:A.assignments)if(!(x&y)){
            mask missing=target&~(x|y);
            if(!(missing&~across)&&wt(missing)<=1)v.push_back({x,y,i,missing});
        }
    }
    return v;
}
static bool more(const Root& A,const Root& B,mask across){
    auto X=shared_moves(A,across);
    if(X.empty())return false;
    auto Y=shared_moves(B,across);
    for(auto x:X)for(auto y:Y){
        if(A.L&&(((x.first^y.first)|(x.second^y.second))&31))continue;
        if(x.omit==y.omit&&(x.omit&A.L&~x.first))continue;
        if(((x.first&y.first)|(x.second&y.second))&across)continue;
        if((x.outstanding&~y.second)||(y.outstanding&~x.second))continue;
        return true;
    }
    return false;
}
static void phases(const Root& A,const Root& B,Count& cnt){
    cnt.base++;
    if(twophase(A,B))return;
    cnt.expanded++;
    const bool adj=!!A.L;
    const bool sa=!!atmost(A.rows,2),sb=!!atmost(B.rows,2);
    mask allowed=0,cert=0;
    for(int i=adj;i<A.d;i++){
        mask a=A.rows[i],b=B.rows[i];
        if(!(a&b)||wt(a|b)<3)continue;
        allowed|=bit(i);
        if(wt(a)==2&&wt(b)==2)cert|=bit(i);
    }
    for(mask m=0;m<bit(A.d);m++)if(!(m&~allowed)){
        cnt.subsets++;
        mask across=0;
        for(int i=adj;i<A.d;i++)if(m&bit(i))across|=31u<<(5*i);
        if(more(A,B,across))continue;
        cnt.failure++;
        int witnesses=wt(m&cert);
        if(sa&&sb)test(A.d==4&&B.d==4&&witnesses>=(adj?1:2),"witness count");
        else test(adj&&((sa&&A.d==4)||(sb&&B.d==4))&&witnesses>=1,"medium without witness");
    }
}
static void isolated(){
    // Both ordered degrees. The left root is reduced by the column
    // signature, but for the right we use all possible ordered lists.
    Count cnt;
    for(int d=2;d<=4;d++){
        vector<Root> As;
        for(auto& P:profiles)if(P.b==int(P.L.size())+1&&atmost(P.L,2)){
            if(int(P.L.size())==d){
                Root one(P.L,false);
                test(!one.two.empty(),"isolated soft star");
                cnt.single++;
            }
            if(P.L.size()>=3&&int(P.L.size())<=d)As.emplace_back(P.L,false);
        }
        if(d<=2)continue;
        auto pairtest=[&](const lists& x){
            if(!poss(x)||!atmost(x,2))return;
            Root B(x,false);
            for(auto& A:As)phases(A,B,cnt);
        };
        lists empty;
        each(d,empty,3,false,pairtest);
    }
    cout<<"soft single "<<cnt.single<<" nonadjacent pairs "<<cnt.base<<" fallback "<<cnt.expanded<<" alignments "<<cnt.subsets<<" exceptions "<<cnt.failure<<endl;
    test(cnt.single==126&&cnt.base==14820060&&cnt.expanded==5476&&cnt.subsets==79520,"isolated totals");
}
static void adjacent(int ell){
    vector<Root> As;
    set<mask> seen;
    auto firstroot=[&](const lists& L){
        if(poss(L)&&seen.insert(signature(L,true)).second)As.emplace_back(L,true);
    };
    Count cnt;
    auto check=[&](const lists& L){
        if(!poss(L))return;
        Root B(L,true);
        for(auto& A:As)if(A.d<=B.d){
            if(ell>=3&&A.light&&B.light&&wt(A.light|B.light)>1){
                mask forbid=0;
                for(int j=1;j<A.d;j++)if(wt(A.rows[j]|B.rows[j])<=2)forbid|=bit(j-1);
                for(mask m=0;m<bit(A.d-1);m++)if(!(m&forbid)){
                    test(ordinary(A,B,m),"opposite soft colours");cnt.single++;
                }
            }else if(A.d>=3&&((atmost(A.rows,2)&&atmost(L,2))||
                    (ell>=4&&A.medium&&B.medium&&wt(A.medium|B.medium)>1))){
                phases(A,B,cnt);
            }
        }
    };
    lists x={full(ell)};
    for(int d=2;d<=4;d++)if(d+1>=ell){
        for(mask u=3;u<=31;u++)if(wt(u)>=2){
            x.push_back(u);each(d,x,u,true,firstroot);x.pop_back();
        }
    }
    for(int d=2;d<=4;d++)if(d+1>=ell)each(d,x,3,false,check);
    cout<<"adjacent ell="<<ell<<" first="<<As.size()<<" ordinary="<<cnt.single<<" two="<<cnt.base
        <<" fallback "<<cnt.expanded<<" alignments "<<cnt.subsets<<" exceptions "<<cnt.failure<<endl;
    const int expected[4][4]={{0,245808,2472,17000},{2447612,282008,430,1740},{4290530,321958,31,226},{3616289,192705,37,286}};
    const auto& row=expected[ell-2];
    test(cnt.single==row[0]&&cnt.base==row[1]&&cnt.expanded==row[2]&&cnt.subsets==row[3],"root totals");
}

// Read integer witnesses independently. No calls to the original search.
#include <fstream>
#include <sstream>
using Key=array<int,3>;
struct Record{
    array<int,3> R={};
    map<int,int> V;
};
struct Row{int table=0;array<int,7> weight={};};
using Wide=long long;
constexpr int scale=100000;
static vector<Record> tables;
static map<Key,Row> rows;
static int next_integer(istringstream& f){
    int x;
    test(bool(f>>x)&&x>=-scale&&x<=scale,"integer outside bounds");
    return x;
}
static void read_certificate(const char* path){
    ifstream f(path);string line;
    test(f.good(),"cannot open certificate");
    while(getline(f,line)){
        istringstream g(line);string k;
        test(bool(g>>k),"empty line");
        if(k=="R"){
            Record b;
            for(int& i:b.R){i=next_integer(g);test(i>=0,"negative soft edge correction");}
            tables.push_back(b);
        }else if(k=="V"&&!tables.empty()){
            int u=next_integer(g);int val=next_integer(g);
            test(tables.back().V.emplace(u,val).second,"duplicate endpoint value");
        }else if(k=="C"&&!tables.empty()){
            Key index;for(int& i:index)i=next_integer(g);
            Row r;r.table=tables.size()-1;
            for(int& i:r.weight){i=next_integer(g);test(i>=0,"negative multiplier");}
            test(rows.emplace(index,r).second,"duplicate parameter row");
        }else test(false,"bad tag");
        test(!(g>>k),"trailing entry");
    }
    test(f.eof()&&tables.size()==4&&rows.size()==17,"table count");
    for(int p=11;p<=19;p++)
        for(int s=1;s<=(p>=14&&p<=16?3:1);s+=2)
            for(int g=0;g<=(p<=14);g++){
                Key key={p,s,g};
                test(rows.count(key),"uncovered parameter row");
                auto m=rows.at(key).weight;
                for(int j=0;j<4;j++)test(!m[j]||p<=14+2*(j%2),"medium indicator range");
                test(!m[4]||p<=15,"third-degree bound");
                test(!m[5]||p<=17,"fourth-degree bound");
                test(!m[6]||p==18,"parity range");
            }
}
static int drop(const lists& L,int slot,mask i){
    if(occ(L,i)==4)return 0;
    int total=0;
    mask a=L[slot];int ell=wt(a);
    for(mask c=1;c<=16;c<<=1)if(!(c&a)) // colour on failed edge
        for(int j=0;j<int(L.size());j++)if(j!=slot&&(L[j]&i))
            for(mask name=1;name<=16;name<<=1)
                if(name!=i&&name!=c&&(name&L[j]))
                    total+=2+!!(name&a);
    return total/(5-ell);
}
static int sign(int a){return (a>0)-(a<0);}
static void inequalities(){
    int pairs=0,num=0,margin=scale;
    for(int ti=0;ti<int(tables.size());ti++){
        const Record& tab=tables[ti];set<int> keys;
        for(const auto& P:profiles){
            const auto& L=P.L;const int b=P.b,d=L.size();bool two=false;
            bool t=b==d+1,soft=t&&atmost(L,2);
            int score=0;array<int,4> U={};
            for(int j=0;j<d;j++){
                mask a=L[j];int ell=wt(a);two|=ell==2;
                score+=scale*ell/5-scale/2;
                if(ell<5)for(mask i=1;i<=16;i<<=1)if(a&i){
                    int z=drop(L,j,i);
                    test(z>=0&&z<=99,"coding of z");
                    int key=ell*1000+occ(L,i)*100+z;
                    test(tab.V.count(key),"missing V");
                    score+=tab.V.at(key);keys.insert(key);
                }
                if(ell>=3)score+=sign((t?wt(atmost(L,2)&a):0)-1)*tab.R[ell-3];
                if(ell>=4)for(int D:{3,4})
                    U[2*(ell-4)+D-3]+=sign((t&&d>=D?wt(atmost(L,3)&a):0)-1);
            }
            for(const auto& [key,row]:rows)if(row.table==ti){
                const auto [p,s,g]=key;
                auto m=row.weight;
                if(soft&&p<10+d)continue;
                if(!g&&!t&&(p<=12||(p<=14&&two)))continue;
                if(p<14&&d==3&&b==5&&L!=lists(3,31))continue;
                if(s==3&&soft&&((d==3&&p<=15)||(d==4&&!two_overlap(L))))continue;
                const int deg3=p<=14?1:4,deg4=p==17?5:s;
                // At p=18 only e=27 uses the parity correction.
                // All cases e>=28 and p>=18 also pass the last row.
                const int h=p==19?56:4*p-18+2*(p==11&&g==0);
                Wide adjusted=score-m[6]*(4-d);
                for(int j=0;j<4;j++)adjusted+=m[j]*U[j];
                if(soft&&d>=3)adjusted+=m[d+1];
                Wide total=(9-g*(p<=12?2:1))*scale+deg3*m[4]+deg4*m[5]-2*m[6];
                test(total>0,"positive right side");
                Wide gap=h*adjusted-d*total;
                test(gap>0,"positive vertex margin");
                margin=min(margin,int(gap/(d*h)));num++;
            }
        }
        test(keys.size()==tab.V.size()&&keys.size()==54,"coefficient support");
        for(int u:keys)for(int v:keys)if(u/1000==v/1000){
            int l=u/1000,a=(u/100)%10,b=(v/100)%10;
            Wide k=tab.V.at(u)+tab.V.at(v);
            if(a+b>=6)test(k<=0,"paired correction");
            else{
                int D6=6*(l+a+b-2)-(u%100)-(v%100);
                test(D6>0&&10*D6*k<=6*scale*(5-l)*(6-a-b),"conditional drop");
            }
            pairs++;
        }
    }
    cout<<"edge inequalities "<<pairs<<" stars "<<num<<" margin per degree "<<margin<<"/100000"<<endl;
    test(num==1660&&margin==91,"numerical totals");
}
int main(int argc,char** argv){
    test(argc==2||(argc==3&&string(argv[2])=="--numeric"),"usage: verify certificate.txt [--numeric]");
    read_certificate(argv[1]);
    init();stars();
    if(argc==2){
        isolated();
        for(int i=2;i<=5;i++)adjacent(i);
    }
    inequalities();
    cout<<"OK"<<endl;
}
