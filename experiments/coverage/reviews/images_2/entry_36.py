"""Entry 36 at 30 m: CoRE Stack moves each image to 30 m (bilinear) and then takes the mean over the images; question 11 can only take the mean of each pixel first.
A 30 m pixel halfway between two MODIS pixels, two images of January, stored numbers 10, 20 and M, 40; valid, start, mean, scale 1."""
import sys; from own import *; from compare import run
q=dict(kind=11,way=('one',0,31),step=('valid',0,32700),by='start',what='mean',least=1,a=1000,b=1,a2=1000,b2=1,weights=[1,1],images=[(0,8,[80,None]),(8,8,[160,320])])
c,bad=run(sys.argv[1],[q]); a=answer(q); print('question 11, both pixels with weight 1: cell',a[4],'pixels',a[8],a[12],'thousandths a day;',len(bad),'differ from the program')
print('image by image: first image',F(80,8),'or missing; second',F(160+320,16)); print('mean over images, a pixel that is missing left out:',F(10+30,2),'; an image with a missing pixel left out:',30)
