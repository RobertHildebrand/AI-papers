/- Exact local DFS certificates. Standalone Lean 4.34.0-rc2.
   The graph reduction and the unbounded family are proved on paper.
   All integers in a certificate have been scaled by den. -/
import Std
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
namespace ScoredDFS
structure Cert where
  k : Nat
  den : Int
  q : Int
  a : List Int
  weights : List (List Int)

def Cert.check (c : Cert) : Bool := Id.run do
  let k := c.k
  let d := c.den
  let q := c.q
  let mixed := c.weights.length == 2
  let gs := (List.range c.weights.length).map (k + ·)
  let T := k + c.weights.length - 3
  let a := fun (t : Nat) => c.a[t]?.getD 0
  let w := fun (g : Nat) => c.weights[g-k]?.getD []
  let b := fun (g i : Nat) => (w g)[i]?.getD 0
  if k < 4 || (!mixed && c.weights.length != 1) || d ≤ 0 || q < 0 ||
     3*q ≥ d || c.a.length != T+1 then return false
  for t in [1:T] do
    if 2*a t > a (t-1) + a (t+1) then return false
  for g in gs do
    if (w g).length != g-1 || (w g).sum > q + a 0 then return false
    for i in [0:g-1] do
      for j in [1:g-i] do
        let v := ((w g).take i).sum - q + (↑(j-1) : Int)*a 0 + a (g-1-i-j)
        for t in [0:T+1] do
          if v > a t + (↑t : Int)*b g i then return false
    if d + a (g-3) > q then return false
    for h in gs do
      if d + a (g-3) + a (h-3) + b h 0 > 2*q + a 1 + b g 0 then return false
      if a (g-2) > (↑(h-1) : Int)*b g 0 then return false
      if mixed && d + a (g-2) > q + (↑T : Int)*b g 0 + (↑(h-1) : Int)*b (k+1) 0 then return false
    if mixed then
      for t in [0:T+1] do
        if d + a (g-2) > 2*q + (↑T : Int)*b g 0 + a t + (↑t : Int)*b (k+1) 0 then return false
  return true

def Cert.ratio (c : Cert) (num den : Int) : Bool :=
  let width : Int := 3*(↑c.k : Int)-4
  let extra := ((↑c.k : Int)-2)*c.den+2*c.q
  den > 0 && (width*c.den + extra)*den == num*width*c.den

def mixed4 : Cert := ⟨4, 26, 8, [-9, -18, -18, -15], [[2, -3, 0], [4, -2, -3, 0]]⟩
theorem mixed4_ok : (mixed4.check && mixed4.ratio 69 52) = true := by decide +kernel
#print axioms mixed4_ok

def regular5 : Cert := ⟨5, 169, 27, [-71, -142, -142, -133], [[-9, -15, -20, 0]]⟩
theorem regular5_ok : (regular5.check && regular5.ratio 220 169) = true := by decide +kernel
#print axioms regular5_ok

def mixed5 : Cert := ⟨5, 3684, 1005, [-1134, -2268, -2679, -2679, -1887], [[213, -264, -215, 137], [411, -198, -264, -215, 137]]⟩
theorem mixed5_ok : (mixed5.check && mixed5.ratio 8931 6754) = true := by decide +kernel
#print axioms mixed5_ok

def regular6 : Cert := ⟨6, 518, 80, [-227, -454, -454, -438, -406], [[-16, -32, -44, -55, 0]]⟩
theorem regular6_ok : (regular6.check && regular6.ratio 2371 1813) = true := by decide +kernel
#print axioms regular6_ok

def mixed6 : Cert := ⟨6, 11217, 2803, [-3820, -7640, -8732, -9096, -8414, -7650], [[749, -684, -764, -682, 364], [1092, -343, -684, -764, -682, 364]]⟩
theorem mixed6_ok : (mixed6.check && mixed6.ratio 103756 78519) = true := by decide +kernel
#print axioms mixed6_ok

def regular7 : Cert := ⟨7, 12078, 1825, [-5264, -10528, -10528, -10528, -10253, -9528], [[-275, -525, -725, -870, -1044, 0]]⟩
theorem regular7_ok : (regular7.check && regular7.ratio 134683 102663) = true := by decide +kernel
#print axioms regular7_ok

def mixed7 : Cert := ⟨7, 23966, 5596, [-7863, -15726, -18024, -20050, -19420, -18370, -14590], [[1396, -1050, -1386, -1258, -1050, 1081], [2026, -630, -1050, -1386, -1258, -1050, 1081]]⟩
theorem mixed7_ok : (mixed7.check && mixed7.ratio 269222 203711) = true := by decide +kernel
#print axioms mixed7_ok

def regular8 : Cert := ⟨8, 23080, 3400, [-6949, -13898, -18947, -20630, -20155, -19680, -18655], [[-475, -775, -1025, -1275, -1207, -475, 1683]]⟩
theorem regular8_ok : (regular8.check && regular8.ratio 3793 2885) = true := by decide +kernel
#print axioms regular8_ok

def mixed8 : Cert := ⟨8, 411450, 89970, [-99615, -199230, -286620, -315750, -344880, -335520, -321480, -255960], [[19770, -14040, -17940, -16075, -13871, 3381, 29130], [29130, -9360, -14040, -17940, -16075, -13871, 3381, 29130]]⟩
theorem mixed8_ok : (mixed8.check && mixed8.ratio 90647 68575) = true := by decide +kernel
#print axioms mixed8_ok

end ScoredDFS
