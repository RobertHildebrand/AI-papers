import matplotlib;matplotlib.use("Agg")
import csv,matplotlib.pyplot as plt
def data(file):return list(csv.DictReader(open('data/'+file)))
p=data('Frozen-140.csv')
fig,ax=plt.subplots(figsize=(7.7,2.35))
for a,scale,label,c,style in [([float(r['sb_proof_s']) for r in p if r['sb_proved']=='1'],1,'Authors, paired','#af572c','-'),([float(r['new_proof_s']) for r in p if r['new_proved']=='1'],1,'Development, paired','#16365e','--'),([float(r['proof_s']) for r in data('Trials.csv')],12,'Portfolio mean','#027a75','-')]:
 print(label,len(a))
 ax.step([.05]+sorted(a)+[120],[0]+[(i+1)/scale for i in range(len(a))]+[len(a)/scale],where='post',color=c,ls=style,label=label)
ax.set(xscale='log',xlim=(.05,120),ylim=(0,145),xlabel='Seconds per instance (log scale)',ylabel='Proofs',yticks=[0,35,70,105,140])
ax.set_xticks([.1,1,5,20,60,120],labels=['0.1','1','5','20','60','120'])
ax.spines[['top','right']].set_visible(False);ax.legend(frameon=False,loc='lower right',fontsize=9)
ax.grid(alpha=.16);fig.tight_layout(pad=.5);fig.savefig('profile.pdf')
