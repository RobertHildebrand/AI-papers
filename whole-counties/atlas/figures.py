from render import *
ink='#112543';teal='#147383';rust='#b64828';light='#dde6ec'
plt.rcParams.update({'font.size':9,'text.color':ink,'axes.labelcolor':ink,'xtick.color':ink,'ytick.color':ink,'pdf.fonttype':42})
def save(fig,name):
 fig.savefig(root/(name+'.pdf'),dpi=315,facecolor='white')
 plt.close(fig)
def tx():
 data=readrings('TX');c=np.load(cache/'TX.npz')['counties']
 fig,axes=plt.subplots(1,2,figsize=(7,3.5));fig.subplots_adjust(left=.01,right=.99,bottom=.02,top=.87,wspace=.03)
 for ax,old in zip(axes,[True,False]):
  x=labels('TX_SH',old);touch=sorted(set(x[c==42]));assert len(touch)==6+old
  pal=['#237987','#e5a546','#9c83bc','#7ec9bb','#cf6b5c','#729ad2','#b5ba57']
  cols=[pal[touch.index(i)] if i in touch else '#e4e9ed' for i in range(150)]
  paths=data['old' if old else 'TX_SH'];box=(-106,-1,1087,1214)
  paint(ax,paths,data['county'],cols,box,.49)
  for j in (42,90):
   ax.add_artist(PathPatch(data['county'][j],fc='none',ec=ink,lw=1.18))
  for y,name in [(1178,'Grayson'),(1127,'Collin')]:
   ax.text(-60,y,name,ha='center',va='center',color=ink,weight='bold',fontsize=8,bbox=dict(facecolor='white',alpha=.91,edgecolor='none',pad=1.7))
  ax.set_title(('Before   /   7 districts in Collin' if old else 'After   /   6 districts in Collin'),fontsize=10,loc='center',weight='bold',color=ink,pad=8)
  ax.set_rasterization_zorder(2)
 save(fig,'collin')
def charts():
 fig,axs=plt.subplots(1,2,figsize=(7,2.23));fig.subplots_adjust(left=.16,right=.94,bottom=.21,top=.76,wspace=.85)
 for ax in axs:
  ax.spines[:].set_visible(False);ax.tick_params(length=0);ax.set_ylim(-.65,4.6);ax.invert_yaxis()
  ax.grid(axis='x',color=light,linewidth=.7);ax.set_axisbelow(True)
 a,b=axs
 a.set_title('Secondary optima proved',loc='left',weight='bold',fontsize=10,pad=11,color=ink)
 for i,(t,v) in enumerate(zip(['Initial','Support tests','Tree bounds','Neighborhood','Components'],[88,123,136,137,138])):
  a.barh(i,140,color=light,height=.54);a.barh(i,v,color=teal,height=.54)
  a.text(v-3,i,str(v),ha='right',va='center',color='white',weight='bold')
 a.set_yticks(range(5),['Initial','Support tests','Tree bounds','Neighborhood','Components']);a.set_xticks([0,70,140]);a.set_xlim(0,140)
 b.set_title('Total unresolved splits',loc='left',weight='bold',fontsize=10,pad=11,color=ink)
 for i,v in enumerate([182,32,8,7,2]):
  b.barh(i,v,color=rust,height=.54);b.text(v+5,i,str(v),va='center',color=rust,weight='bold')
 b.set_xlim(0,220);b.set_xticks([0,100,200]);b.set_yticks(range(5),['Initial','Support tests','Tree bounds','Neighborhood','Components'])
 save(fig,'progress')
def fl():
 D=readrings('FL')
 fig,(a,b)=plt.subplots(1,2,figsize=(7,3.5),gridspec_kw={'width_ratios':[1.3,1]})
 fig.subplots_adjust(left=.01,right=.95,top=.87,bottom=.14,wspace=.32)
 paint(a,D['FL_CD'],D['county'],colors(D['FL_CD']),thin=.34);a.set_rasterization_zorder(2)
 a.set_title('Florida   /   28 districts',weight='bold',color=ink,fontsize=10,pad=12)
 b.set_title('Split counts',weight='bold',color=ink,fontsize=10,pad=12)
 b.spines[:].set_visible(False);b.set_xlim(-.3,4.3);b.set_ylim(-.5,2.5);b.set_xticks(range(5));b.set_yticks([2,1,0],['Florida CD','California CD','Kansas SH']);b.tick_params(length=0);b.grid(axis='x',color=light);b.set_axisbelow(True)
 for y,k in zip([2,1,0],['FL_CD','CA_CD','KS_SH']):
  r=rows[k];l,u,e=map(int,[r['lower'],r['upper'],r['unrestricted']])
  b.plot([l-e,u-e],[y,y],lw=2,color=teal);b.scatter([l-e,u-e],[y,y],edgecolor=teal,c=['white',teal],s=38,zorder=4)
  b.text((l+u)*.5-e,y+.18,f'{l}–{u} splits' if l!=u else f'{u} splits',ha='center',fontsize=8)
 b.set_xlabel('Extra splits above unrestricted minimum',fontsize=8,labelpad=7)
 save(fig,'intervals')
if __name__=='__main__':tx();charts();fl()
