import rail
from rail import *
from PIL import Image,ImageDraw,ImageFont
from ctypes import CDLL,c_int
from functools import lru_cache
import subprocess,sys
lib=CDLL('./draw.so')
lib.render.argtypes=[c_int,c_int,np.ctypeslib.ndpointer(np.uint8,flags='C_CONTIGUOUS'),c_int,np.ctypeslib.ndpointer(np.float64,flags='C_CONTIGUOUS')]
lib.render.restype=None
@lru_cache(None)
def font(n,b=True):
 for file in ['/System/Library/Fonts/Supplemental/Arial'+(' Bold' if b else '')+'.ttf','DejaVuSans'+('-Bold' if b else '')+'.ttf']:
    try:return ImageFont.truetype(file,n)
    except OSError:pass
 return ImageFont.load_default(n)
bg='#081a2b';white='#f3f7fa';gray='#a8bccb';colors=['#91baff','#52dfbd','#ffbc6e']
blue='#51baff';red='#ff8657'
def rgb(h):return list(bytes.fromhex(h[1:]))
teal='#4ce2bd'; gold='#ffc061'
def make(mode):
 rail.scale_mass=.70
 count=2 if mode==0 else 4
 duration=156 if mode==0 else 84
 for i in range(count):
    for j in range(2):
        k=(i if mode==0 else j)
        n=duration//2;hold=15 if not mode else 6
        r=np.clip(np.arange(n)/(n-hold-1),0,1)
        x=r*r*(3-2*r)
        if mode==0:
            rev=bool(i%2)^bool(j)
            p,R=roll(i,1-x if j else x)
            if rev:
                G=D@R[:,6].transpose(0,2,1)
                p=(p-p[:,6:])@G.transpose(0,2,1)+[.78*(i+1-i%2),0,0]
                R=G[:,None]@R
            elif i==1:p[:,:,0]+=.78
            anchors=[6 if rev else 0]
            after=[6-anchors[0]] if not j else anchors
        else:
            p,R=lin(x-.5 if not j else .5-x,mode==2)
            axis=R[0,0,:,2]
            p+=((i*.28+.14*(x+j))[:,None,None])*axis
            anchors=[0,4] if not j else [2,6]
            after=[2,6] if not j else [0,4]
        f,w=stat(p,R,anchors)
        ff,ww=stat(p[-1:],R[-1:],after)
        b,t,d,u,A,W=geo(p,R)
        assert np.max(abs(p[:,anchors]-p[0,anchors]))<1e-10
        for h0 in range(n):
            u=max(0,(h0-n+hold+1)/hold);u=u*u*(3-2*u)
            yield i,j,p[h0],R[h0],b[h0],t[h0],(1-u)*f[h0]+u*ff[0],(1-u)*w[h0]+u*ww[0],anchors,after,u
def screen(mode,item):
 i,j,p,R,b,t,f,w,anchors,after,u=item
 im=Image.new('RGB',(1440,900),bg);dr=ImageDraw.Draw(im)
 def txt(x,y,s,size=20,col=white,anchor='lm'):dr.text((x,y),str(s),font=font(size),fill=col,anchor=anchor)
 txt(42,49,['01    End-over-end walk','02    Horizontal crawl','03    Vertical climb'][mode],34)
 txt(1392,50,'6 STAGES    /    5 kg PAYLOAD    /    30% LIGHTER PLATES',18,gray,'rm')
 dr.line((42,95,1392,95),'#325067',2)
 L=1060;H=690;S=2;sc=[193,211,145][mode]
 def xy(v):
    a=np.asarray(v)
    xx,yy,zz=a[...,0],a[...,1],a[...,2]
    return np.stack([xx*sc+[365,94,523][mode],[640,315,650][mode]-(zz*.995+yy*.10)*sc,(zz*.10-yy*.995)*sc],-1)*S
 view=Image.new('RGB',(L*S,H*S),bg);pen=ImageDraw.Draw(view)
 objs=[]
 def rod(a,z,r,c):objs.append([*xy(a),*xy(z),r*sc*S,*rgb(c),48])
 for l in range(7):
    v=R[l,:,2];q=p[l]
    rod(q-(l>0)*off*v,q+(l<6)*off*v,.177,teal if l==0 else gold if l==6 else '#bbcede')
 for l in range(6):
    for h,(a,z) in enumerate(zip(b[l],t[l])):
        m=a+.30*(z-a)/np.linalg.norm(z-a)
        rod(a,z,.009,'#e1ebf7');rod(a,m,.016,blue if f[l,h]<0 else red)
        for q in [a,z]:rod(q,q,.018,'#d9e8f1')
 def line(a,z,c,width):pen.line([tuple(S*np.array(a)),tuple(S*np.array(z))],c,width*S)
 if mode==0:
    line([15,643],[1040,643],'#4b637b',4)
    for x in range(3):
        a=365+x*.78*sc;line([a-41,645],[a+41,645],'#9baec4',8)
 elif mode==1:
    line([20,446],[1040,446],'#3e556b',12)
    for h in range(61):
        a=94+.07*sc*(h+1);line([a,438],[a,454],gray,2)
 else:
    line([657,12],[657,677],'#3e556b',12)
    for h in range(66):
        a=650-.995*.07*sc*(h+1);line([648,a],[666,a],gray,2)
 a=np.array(view);lib.render(L*S,H*S,a,len(objs),np.array(objs,float))
 im.paste(Image.fromarray(a).resize((L,H),Image.Resampling.LANCZOS),(0,107))
 active=set(anchors if u<1 else [])|set(after if u>0 else [])
 for l in range(7):
    x,y=xy(p[l])[:2]/S;y+=107
    if l in active:
        if mode==1:dr.line((x,y+40,x,553),teal,7)
        elif mode==2:dr.line((x+26,y,657,y),teal,7)
        else:dr.line((x-41,y+5,x+41,y+5),teal,7)
    x+=-65 if mode==2 else 0;y+=-80 if mode==1 else 0
    col=teal if l in active else '#314e68'
    dr.ellipse((x-14,y-14,x+14,y+14),fill=col)
    txt(x,y,l,16,bg if l in active else white,'mm')
 txt(1080,148,'LATCHED PLATES',17,gray)
 txt(1080,193,'  ·  '.join(map(str,sorted(active))),28,teal)
 txt(1080,270,'PEAK LEG FORCE',17,gray)
 txt(1080,317,f'{abs(f).max():.1f} N',36)
 txt(1080,367,f'{abs(f).max()/8.89644:.1f}% of limit',19,gray)
 txt(1080,445,'SUPPORT REACTIONS',17,gray)
 for l in range(7):
    v=w[l,5];y=494+40*l
    txt(1080,y,l,17,gray)
    dr.rectangle((1110,y-6,1280,y+6),fill='#24445b')
    if v>0:dr.rectangle((1110,y-6,1110+v*.21,y+6),fill=teal)
    txt(1390,y,f'{v:.0f} N',17,white,'rm')
 txt(48,837,f'Cycle {i+1} / {[2,4,4][mode]}     •     '+('Transfer' if 0<u<1 and anchors!=after else ['Lift' if j else 'Reach','Extend' if not j else 'Recover','Extend' if not j else 'Recover'][mode]),22)
 txt(625,837,'−  Compression',19,blue);txt(820,837,'+  Tension',19,red);txt(1392,837,'Ideal rigid fixtures',18,gray,'rm')
 return im
if __name__=='__main__':
 preview='preview' in sys.argv
 if not preview:proc=subprocess.Popen(['ffmpeg','-loglevel','error','-y','-f','rawvideo','-pix_fmt','rgb24','-s','1440x900','-r','24','-i','-','-vcodec','libx264','-preset','fast','-crf','17','-pix_fmt','yuv420p','-movflags','+faststart','Gaits.mp4'],stdin=subprocess.PIPE)
 rows=[]
 for mode in range(3):
    last=None
    for n,item in enumerate(make(mode)):
        i,j,p,R,b,t,f,w,*_=item
        if last is not None and n%[78,42,42][mode]==0: print(mode,n,abs(p-last).max(),abs(f-lastf).max());assert abs(p-last).max()<1e-10 and abs(f-lastf).max()<1e-7
        last=p;lastf=f
        if n==[66,138,136][mode]:screen(mode,item).resize((864,540)).save(f'm{mode}.png')
        if not preview:proc.stdin.write(screen(mode,item).tobytes())
        rows.append(np.r_[mode,n/24,p.ravel(),f.ravel(),w[:,5]])
 if not preview:
    proc.stdin.close();assert proc.wait()==0
    np.savetxt('gaits.csv',rows,delimiter=',',fmt='%.8g',comments='',header='mode,seconds,'+','.join([f'p{k}{c}' for k in range(7) for c in 'xyz']+[f'N_{k}_{l}' for k in range(1,7) for l in range(1,7)]+[f'vertical_N_{k}' for k in range(7)]))
