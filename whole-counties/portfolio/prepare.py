"""Replace geographic identifiers with ordinal labels. Input order is unchanged."""
def encode(ids):
 def ordinal(n):
  lut={}
  return [lut.setdefault(i[:n],len(lut)) for i in ids]
 return ordinal(5),ordinal(11),ordinal(12)
