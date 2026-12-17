import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
namespace Examples
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
theorem A2 (l0 l1 m1 : Bool) (x0 x1 H : ℝ)
    (_h0 : x0 ≥ 0)
    (_h1 : x1 ≥ 0)
    (h2 : ((if l0 then 0 else x0) + (if l1 then 0 else x1)) = 10)
    (h3 : ((if l0 then x0 else 0) + (if l1 then x1 else 0)) = 3)
    (h4 : 2 + (x0) + ((if false = false then (if l0 then 5 else 1) * x0 else 0) + (if m1 = false then (if l1 then 5 else 1) * x1 else 0)) ≤ H)
    (h5 : 4 + (x0 + x1) + ((if m1 = m1 then (if l1 then 5 else 1) * x1 else 0)) ≤ H) :
    (if false = false ∧ m1 = true then 503/23 else 109/5 : ℝ) ≤ H := by
  cases l0 <;> cases l1 <;> cases m1 <;>
    norm_num at * <;> linarith
#print axioms A2
theorem A3 (l0 l1 l2 m1 m2 : Bool) (x0 x1 x2 H : ℝ)
    (_h0 : x0 ≥ 0)
    (_h1 : x1 ≥ 0)
    (h2 : x2 ≥ 0)
    (h3 : ((if l0 then 0 else x0) + (if l1 then 0 else x1) + (if l2 then 0 else x2)) = 10)
    (h4 : ((if l0 then x0 else 0) + (if l1 then x1 else 0) + (if l2 then x2 else 0)) = 3)
    (h5 : 2 + (x0) + ((if false = false then (if l0 then 5 else 1) * x0 else 0) + (if m1 = false then (if l1 then 5 else 1) * x1 else 0) + (if m2 = false then (if l2 then 5 else 1) * x2 else 0)) ≤ H)
    (h6 : 4 + (x0 + x1) + ((if m1 = m1 then (if l1 then 5 else 1) * x1 else 0) + (if m2 = m1 then (if l2 then 5 else 1) * x2 else 0)) ≤ H)
    (h7 : 6 + (x0 + x1 + x2) + ((if m2 = m2 then (if l2 then 5 else 1) * x2 else 0)) ≤ H) :
    (if false = false ∧ m1 = true ∧ m2 = false then 503/23 else 109/5 : ℝ) ≤ H := by
  cases l0 <;> cases l1 <;> cases l2 <;> cases m1 <;> cases m2 <;>
    norm_num at * <;> linarith
#print axioms A3
theorem A4 (l0 l1 l2 l3 m1 m2 m3 : Bool) (x0 x1 x2 x3 H : ℝ)
    (_h0 : x0 ≥ 0)
    (_h1 : x1 ≥ 0)
    (h2 : x2 ≥ 0)
    (h3 : x3 ≥ 0)
    (h4 : ((if l0 then 0 else x0) + (if l1 then 0 else x1) + (if l2 then 0 else x2) + (if l3 then 0 else x3)) = 10)
    (h5 : ((if l0 then x0 else 0) + (if l1 then x1 else 0) + (if l2 then x2 else 0) + (if l3 then x3 else 0)) = 3)
    (h6 : 2 + (x0) + ((if false = false then (if l0 then 5 else 1) * x0 else 0) + (if m1 = false then (if l1 then 5 else 1) * x1 else 0) + (if m2 = false then (if l2 then 5 else 1) * x2 else 0) + (if m3 = false then (if l3 then 5 else 1) * x3 else 0)) ≤ H)
    (h7 : 4 + (x0 + x1) + ((if m1 = m1 then (if l1 then 5 else 1) * x1 else 0) + (if m2 = m1 then (if l2 then 5 else 1) * x2 else 0) + (if m3 = m1 then (if l3 then 5 else 1) * x3 else 0)) ≤ H)
    (h8 : 6 + (x0 + x1 + x2) + ((if m2 = m2 then (if l2 then 5 else 1) * x2 else 0) + (if m3 = m2 then (if l3 then 5 else 1) * x3 else 0)) ≤ H)
    (h9 : 8 + (x0 + x1 + x2 + x3) + ((if m3 = m3 then (if l3 then 5 else 1) * x3 else 0)) ≤ H) :
    (if false = false ∧ m1 = true ∧ m2 = false ∧ m3 = true then 503/23 else 109/5 : ℝ) ≤ H := by
  cases l0 <;> cases l1 <;> cases l2 <;> cases l3 <;> cases m1 <;> cases m2 <;> cases m3 <;>
    norm_num at * <;> linarith
#print axioms A4
theorem Afree :
  ((3 : ℝ) ≥ 0) ∧
  ((28/5 : ℝ) ≥ 0) ∧
  ((18/5 : ℝ) ≥ 0) ∧
  ((4/5 : ℝ) ≥ 0) ∧
  (((if true then 0 else (3 : ℝ)) + (if false then 0 else (28/5 : ℝ)) + (if false then 0 else (18/5 : ℝ)) + (if false then 0 else (4/5 : ℝ))) = 10) ∧
  (((if true then (3 : ℝ) else 0) + (if false then (28/5 : ℝ) else 0) + (if false then (18/5 : ℝ) else 0) + (if false then (4/5 : ℝ) else 0)) = 3) ∧
  (2 + ((3 : ℝ)) + ((if false = false then (if true then 5 else 1) * (3 : ℝ) else 0) + (if true = false then (if false then 5 else 1) * (28/5 : ℝ) else 0) + (if true = false then (if false then 5 else 1) * (18/5 : ℝ) else 0) + (if false = false then (if false then 5 else 1) * (4/5 : ℝ) else 0)) ≤ (109/5 : ℝ)) ∧
  (4 + ((3 : ℝ) + (28/5 : ℝ)) + ((if true = true then (if false then 5 else 1) * (28/5 : ℝ) else 0) + (if true = true then (if false then 5 else 1) * (18/5 : ℝ) else 0) + (if false = true then (if false then 5 else 1) * (4/5 : ℝ) else 0)) ≤ (109/5 : ℝ)) ∧
  (6 + ((3 : ℝ) + (28/5 : ℝ) + (18/5 : ℝ)) + ((if true = true then (if false then 5 else 1) * (18/5 : ℝ) else 0) + (if false = true then (if false then 5 else 1) * (4/5 : ℝ) else 0)) ≤ (109/5 : ℝ)) ∧
  (8 + ((3 : ℝ) + (28/5 : ℝ) + (18/5 : ℝ) + (4/5 : ℝ)) + ((if false = false then (if false then 5 else 1) * (4/5 : ℝ) else 0)) ≤ (109/5 : ℝ)) := by norm_num
theorem Arestricted :
  ((65/23 : ℝ) ≥ 0) ∧
  ((163/23 : ℝ) ≥ 0) ∧
  ((67/23 : ℝ) ≥ 0) ∧
  ((4/23 : ℝ) ≥ 0) ∧
  (((if true then 0 else (65/23 : ℝ)) + (if false then 0 else (163/23 : ℝ)) + (if false then 0 else (67/23 : ℝ)) + (if true then 0 else (4/23 : ℝ))) = 10) ∧
  (((if true then (65/23 : ℝ) else 0) + (if false then (163/23 : ℝ) else 0) + (if false then (67/23 : ℝ) else 0) + (if true then (4/23 : ℝ) else 0)) = 3) ∧
  (2 + ((65/23 : ℝ)) + ((if false = false then (if true then 5 else 1) * (65/23 : ℝ) else 0) + (if true = false then (if false then 5 else 1) * (163/23 : ℝ) else 0) + (if false = false then (if false then 5 else 1) * (67/23 : ℝ) else 0) + (if true = false then (if true then 5 else 1) * (4/23 : ℝ) else 0)) ≤ (503/23 : ℝ)) ∧
  (4 + ((65/23 : ℝ) + (163/23 : ℝ)) + ((if true = true then (if false then 5 else 1) * (163/23 : ℝ) else 0) + (if false = true then (if false then 5 else 1) * (67/23 : ℝ) else 0) + (if true = true then (if true then 5 else 1) * (4/23 : ℝ) else 0)) ≤ (503/23 : ℝ)) ∧
  (6 + ((65/23 : ℝ) + (163/23 : ℝ) + (67/23 : ℝ)) + ((if false = false then (if false then 5 else 1) * (67/23 : ℝ) else 0) + (if true = false then (if true then 5 else 1) * (4/23 : ℝ) else 0)) ≤ (503/23 : ℝ)) ∧
  (8 + ((65/23 : ℝ) + (163/23 : ℝ) + (67/23 : ℝ) + (4/23 : ℝ)) + ((if true = true then (if true then 5 else 1) * (4/23 : ℝ) else 0)) ≤ (503/23 : ℝ)) := by norm_num
theorem B2 (l0 l1 m1 : Bool) (x0 x1 H : ℝ)
    (_h0 : x0 ≥ 0)
    (_h1 : x1 ≥ 0)
    (h2 : ((if l0 then 0 else x0) + (if l1 then 0 else x1)) = 5)
    (h3 : ((if l0 then x0 else 0) + (if l1 then x1 else 0)) = 5)
    (h4 : 2 + (x0) + ((if false = false then (if l0 then 2 else 1.5) * x0 else 0) + (if m1 = false then (if l1 then 2 else 1.5) * x1 else 0)) ≤ H)
    (h5 : 4 + (x0 + x1) + ((if m1 = m1 then (if l1 then 2 else 1.5) * x1 else 0)) ≤ H) :
    (if False then 515/28 else 371/20 : ℝ) ≤ H := by
  cases l0 <;> cases l1 <;> cases m1 <;>
    norm_num at * <;> linarith
#print axioms B2
theorem B3 (l0 l1 l2 m1 m2 : Bool) (x0 x1 x2 H : ℝ)
    (_h0 : x0 ≥ 0)
    (_h1 : x1 ≥ 0)
    (h2 : x2 ≥ 0)
    (h3 : ((if l0 then 0 else x0) + (if l1 then 0 else x1) + (if l2 then 0 else x2)) = 5)
    (h4 : ((if l0 then x0 else 0) + (if l1 then x1 else 0) + (if l2 then x2 else 0)) = 5)
    (h5 : 2 + (x0) + ((if false = false then (if l0 then 2 else 1.5) * x0 else 0) + (if m1 = false then (if l1 then 2 else 1.5) * x1 else 0) + (if m2 = false then (if l2 then 2 else 1.5) * x2 else 0)) ≤ H)
    (h6 : 4 + (x0 + x1) + ((if m1 = m1 then (if l1 then 2 else 1.5) * x1 else 0) + (if m2 = m1 then (if l2 then 2 else 1.5) * x2 else 0)) ≤ H)
    (h7 : 6 + (x0 + x1 + x2) + ((if m2 = m2 then (if l2 then 2 else 1.5) * x2 else 0)) ≤ H) :
    (if (l0 ≠ l1 ∧ l1 ≠ l2) then 515/28 else 371/20 : ℝ) ≤ H := by
  cases l0 <;> cases l1 <;> cases l2 <;> cases m1 <;> cases m2 <;>
    norm_num at * <;> linarith
#print axioms B3
theorem B4 (l0 l1 l2 l3 m1 m2 m3 : Bool) (x0 x1 x2 x3 H : ℝ)
    (_h0 : x0 ≥ 0)
    (_h1 : x1 ≥ 0)
    (h2 : x2 ≥ 0)
    (h3 : x3 ≥ 0)
    (h4 : ((if l0 then 0 else x0) + (if l1 then 0 else x1) + (if l2 then 0 else x2) + (if l3 then 0 else x3)) = 5)
    (h5 : ((if l0 then x0 else 0) + (if l1 then x1 else 0) + (if l2 then x2 else 0) + (if l3 then x3 else 0)) = 5)
    (h6 : 2 + (x0) + ((if false = false then (if l0 then 2 else 1.5) * x0 else 0) + (if m1 = false then (if l1 then 2 else 1.5) * x1 else 0) + (if m2 = false then (if l2 then 2 else 1.5) * x2 else 0) + (if m3 = false then (if l3 then 2 else 1.5) * x3 else 0)) ≤ H)
    (h7 : 4 + (x0 + x1) + ((if m1 = m1 then (if l1 then 2 else 1.5) * x1 else 0) + (if m2 = m1 then (if l2 then 2 else 1.5) * x2 else 0) + (if m3 = m1 then (if l3 then 2 else 1.5) * x3 else 0)) ≤ H)
    (h8 : 6 + (x0 + x1 + x2) + ((if m2 = m2 then (if l2 then 2 else 1.5) * x2 else 0) + (if m3 = m2 then (if l3 then 2 else 1.5) * x3 else 0)) ≤ H)
    (h9 : 8 + (x0 + x1 + x2 + x3) + ((if m3 = m3 then (if l3 then 2 else 1.5) * x3 else 0)) ≤ H) :
    (if (l0 ≠ l1 ∧ l1 ≠ l2) ∨ (l0 ≠ l1 ∧ l2 ≠ l3) ∨ (l1 ≠ l2 ∧ l2 ≠ l3) then 515/28 else 371/20 : ℝ) ≤ H := by
  cases l0 <;> cases l1 <;> cases l2 <;> cases l3 <;> cases m1 <;> cases m2 <;> cases m3 <;>
    norm_num at * <;> linarith
#print axioms B4
theorem Bfree :
  ((269/56 : ℝ) ≥ 0) ∧
  ((103/28 : ℝ) ≥ 0) ∧
  ((37/28 : ℝ) ≥ 0) ∧
  ((11/56 : ℝ) ≥ 0) ∧
  (((if true then 0 else (269/56 : ℝ)) + (if false then 0 else (103/28 : ℝ)) + (if false then 0 else (37/28 : ℝ)) + (if true then 0 else (11/56 : ℝ))) = 5) ∧
  (((if true then (269/56 : ℝ) else 0) + (if false then (103/28 : ℝ) else 0) + (if false then (37/28 : ℝ) else 0) + (if true then (11/56 : ℝ) else 0)) = 5) ∧
  (2 + ((269/56 : ℝ)) + ((if false = false then (if true then 2 else 1.5) * (269/56 : ℝ) else 0) + (if true = false then (if false then 2 else 1.5) * (103/28 : ℝ) else 0) + (if false = false then (if false then 2 else 1.5) * (37/28 : ℝ) else 0) + (if true = false then (if true then 2 else 1.5) * (11/56 : ℝ) else 0)) ≤ (515/28 : ℝ)) ∧
  (4 + ((269/56 : ℝ) + (103/28 : ℝ)) + ((if true = true then (if false then 2 else 1.5) * (103/28 : ℝ) else 0) + (if false = true then (if false then 2 else 1.5) * (37/28 : ℝ) else 0) + (if true = true then (if true then 2 else 1.5) * (11/56 : ℝ) else 0)) ≤ (515/28 : ℝ)) ∧
  (6 + ((269/56 : ℝ) + (103/28 : ℝ) + (37/28 : ℝ)) + ((if false = false then (if false then 2 else 1.5) * (37/28 : ℝ) else 0) + (if true = false then (if true then 2 else 1.5) * (11/56 : ℝ) else 0)) ≤ (515/28 : ℝ)) ∧
  (8 + ((269/56 : ℝ) + (103/28 : ℝ) + (37/28 : ℝ) + (11/56 : ℝ)) + ((if true = true then (if true then 2 else 1.5) * (11/56 : ℝ) else 0)) ≤ (515/28 : ℝ)) := by norm_num
theorem Brestricted :
  ((5 : ℝ) ≥ 0) ∧
  ((18/5 : ℝ) ≥ 0) ∧
  ((31/30 : ℝ) ≥ 0) ∧
  ((11/30 : ℝ) ≥ 0) ∧
  (((if true then 0 else (5 : ℝ)) + (if false then 0 else (18/5 : ℝ)) + (if false then 0 else (31/30 : ℝ)) + (if false then 0 else (11/30 : ℝ))) = 5) ∧
  (((if true then (5 : ℝ) else 0) + (if false then (18/5 : ℝ) else 0) + (if false then (31/30 : ℝ) else 0) + (if false then (11/30 : ℝ) else 0)) = 5) ∧
  (2 + ((5 : ℝ)) + ((if false = false then (if true then 2 else 1.5) * (5 : ℝ) else 0) + (if true = false then (if false then 2 else 1.5) * (18/5 : ℝ) else 0) + (if false = false then (if false then 2 else 1.5) * (31/30 : ℝ) else 0) + (if true = false then (if false then 2 else 1.5) * (11/30 : ℝ) else 0)) ≤ (371/20 : ℝ)) ∧
  (4 + ((5 : ℝ) + (18/5 : ℝ)) + ((if true = true then (if false then 2 else 1.5) * (18/5 : ℝ) else 0) + (if false = true then (if false then 2 else 1.5) * (31/30 : ℝ) else 0) + (if true = true then (if false then 2 else 1.5) * (11/30 : ℝ) else 0)) ≤ (371/20 : ℝ)) ∧
  (6 + ((5 : ℝ) + (18/5 : ℝ) + (31/30 : ℝ)) + ((if false = false then (if false then 2 else 1.5) * (31/30 : ℝ) else 0) + (if true = false then (if false then 2 else 1.5) * (11/30 : ℝ) else 0)) ≤ (371/20 : ℝ)) ∧
  (8 + ((5 : ℝ) + (18/5 : ℝ) + (31/30 : ℝ) + (11/30 : ℝ)) + ((if true = true then (if false then 2 else 1.5) * (11/30 : ℝ) else 0)) ≤ (371/20 : ℝ)) := by norm_num
end Examples
