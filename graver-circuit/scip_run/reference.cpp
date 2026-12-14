#include <algorithm>
#include <iostream>
#include <vector>
#include <fstream>
#include <string>
using namespace std;
int main(int argc,char** argv){
    for(int k=1;k<argc;k++){
        ifstream f(argv[k]);
        int n,B;
        if(!(f>>n>>B)||n!=1000||B<0) return 1;
        if(B>2000000){
            vector<int> weight(1000001,B+1);
            weight[0]=0;
            int total=0;
            for(int j=0;j<n;j++){
                int p,w;
                if(!(f>>p>>w)||w<=0||p<0||p>1000) return 1;
                total+=p;
                for(int v=total;v>=p;v--) weight[v]=min(weight[v],weight[v-p]+w);
            }
            while(weight[total]>B) total--;
            cout<<argv[k]<<","<<total<<endl;
            continue;
        }
        vector<int> dp(B+1);
        for(int j=0;j<n;j++){
            int p,w;
            if(!(f>>p>>w)||w<=0||p<0||p>100000) return 1;
            for(int b=B;b>=w;b--) dp[b]=max(dp[b],dp[b-w]+p);
        }
        cout<<argv[k]<<","<<dp[B]<<endl;
    }
}
