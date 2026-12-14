import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Exact Quadratic Arithmetic (`ℤ[√5]`, `ℤ[√5, √17]`), the 600-Cell Root System `V60`,
# and the Binary Icosahedral Group `2I` (Order 120)

This module defines:
- `Z5` (`a + b√5`) and `Z5_17` (`a + b√5 + c√17 + d√85`) with exact ring homomorphisms into `ℝ` and `ℂ`
  and elementary injectivity proofs.
- `Q4Z5`: scaled quaternions `4 * q ∈ ℤ[√5]⁴`, eliminating all rational denominators inside `2I`.
- `V60_Z5` (60 projective 600-cell roots), `G120_Z5` (`2I = ±V60`, 120 unit quaternions),
  and `R15_idx` (the 15 `H₃` roots with `x₄ = 0`).
- Fast pure-kernel group closure of `2I` via two generators (`gen1`, `gen2`) and 120 BFS words,
  giving exact `gmul`, `gconj`, `gneg` on `Fin 120`.
-/

namespace Icosic3000

set_option maxRecDepth 8192

open Complex

/-! ### 1. Exact `ℤ[√5]` arithmetic -/

@[ext]
structure Z5 where
  a : ℤ
  b : ℤ
  deriving DecidableEq, Repr

namespace Z5

def zero : Z5 := ⟨0, 0⟩
def one : Z5 := ⟨1, 0⟩
def ofInt (n : ℤ) : Z5 := ⟨n, 0⟩
def add (x y : Z5) : Z5 := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : Z5) : Z5 := ⟨x.a - y.a, x.b - y.b⟩
def neg (x : Z5) : Z5 := ⟨-x.a, -x.b⟩
def mul (x y : Z5) : Z5 := ⟨x.a * y.a + 5 * x.b * y.b, x.a * y.b + x.b * y.a⟩
def div4 (x : Z5) : Z5 := ⟨x.a / 4, x.b / 4⟩
def smul (k : ℤ) (x : Z5) : Z5 := ⟨k * x.a, k * x.b⟩

def pow : Z5 → ℕ → Z5
  | _, 0 => one
  | x, n + 1 => mul x (pow x n)

instance : Zero Z5 := ⟨zero⟩
instance : One Z5 := ⟨one⟩
instance : Add Z5 := ⟨add⟩
instance : Sub Z5 := ⟨sub⟩
instance : Neg Z5 := ⟨neg⟩
instance : Mul Z5 := ⟨mul⟩

noncomputable def toR (x : Z5) : ℝ := (x.a : ℝ) + (x.b : ℝ) * Real.sqrt 5
noncomputable def toC (x : Z5) : ℂ := ((x.toR : ℝ) : ℂ)

lemma sqrt5_sq_R : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
lemma sqrt5_sq_C : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by exact_mod_cast sqrt5_sq_R

lemma toR_zero : (0 : Z5).toR = 0 := by
  change ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * Real.sqrt 5 = 0; norm_num
lemma toR_one : (1 : Z5).toR = 1 := by
  change ((1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * Real.sqrt 5 = 1; norm_num
lemma toR_ofInt (n : ℤ) : (ofInt n).toR = (n : ℝ) := by simp [toR, ofInt]
lemma toR_add (x y : Z5) : (x + y).toR = x.toR + y.toR := by
  change ((x.a + y.a : ℤ) : ℝ) + ((x.b + y.b : ℤ) : ℝ) * Real.sqrt 5 = _
  unfold toR; push_cast; ring
lemma toR_sub (x y : Z5) : (x - y).toR = x.toR - y.toR := by
  change ((x.a - y.a : ℤ) : ℝ) + ((x.b - y.b : ℤ) : ℝ) * Real.sqrt 5 = _
  unfold toR; push_cast; ring
lemma toR_neg (x : Z5) : (-x).toR = -x.toR := by
  change ((-x.a : ℤ) : ℝ) + ((-x.b : ℤ) : ℝ) * Real.sqrt 5 = _
  unfold toR; push_cast; ring
lemma toR_mul (x y : Z5) : (x * y).toR = x.toR * y.toR := by
  change ((x.a * y.a + 5 * x.b * y.b : ℤ) : ℝ) + ((x.a * y.b + x.b * y.a : ℤ) : ℝ) * Real.sqrt 5 =
    ((x.a : ℝ) + (x.b : ℝ) * Real.sqrt 5) * ((y.a : ℝ) + (y.b : ℝ) * Real.sqrt 5)
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  push_cast
  linear_combination -(x.b : ℝ) * (y.b : ℝ) * h5
lemma toR_smul (k : ℤ) (x : Z5) : (smul k x).toR = (k : ℝ) * x.toR := by
  change ((k * x.a : ℤ) : ℝ) + ((k * x.b : ℤ) : ℝ) * Real.sqrt 5 = _
  unfold toR; push_cast; ring
lemma toR_pow (x : Z5) (n : ℕ) : (x.pow n).toR = x.toR ^ n := by
  induction n with
  | zero => exact toR_one
  | succ n ih =>
    change (x * x.pow n).toR = x.toR ^ (n + 1)
    rw [toR_mul, ih, pow_succ']

lemma toC_zero : (0 : Z5).toC = 0 := by simp [toC, toR_zero]
lemma toC_one : (1 : Z5).toC = 1 := by simp [toC, toR_one]
lemma toC_ofInt (n : ℤ) : (ofInt n).toC = (n : ℂ) := by simp [toC, toR_ofInt]
lemma toC_add (x y : Z5) : (x + y).toC = x.toC + y.toC := by simp [toC, toR_add]
lemma toC_sub (x y : Z5) : (x - y).toC = x.toC - y.toC := by simp [toC, toR_sub]
lemma toC_neg (x : Z5) : (-x).toC = -x.toC := by simp [toC, toR_neg]
lemma toC_mul (x y : Z5) : (x * y).toC = x.toC * y.toC := by simp [toC, toR_mul]
lemma toC_smul (k : ℤ) (x : Z5) : (smul k x).toC = (k : ℂ) * x.toC := by simp [toC, toR_smul]
lemma toC_pow (x : Z5) (n : ℕ) : (x.pow n).toC = x.toC ^ n := by simp [toC, toR_pow]

lemma toR_div4 (x : Z5) (ha : x.a % 4 = 0) (hb : x.b % 4 = 0) :
    (x.div4).toR = x.toR / 4 := by
  have ha' : (x.a / 4 : ℤ) * 4 = x.a := by omega
  have hb' : (x.b / 4 : ℤ) * 4 = x.b := by omega
  have haR : ((x.a / 4 : ℤ) : ℝ) * 4 = (x.a : ℝ) := by exact_mod_cast ha'
  have hbR : ((x.b / 4 : ℤ) : ℝ) * 4 = (x.b : ℝ) := by exact_mod_cast hb'
  unfold div4 toR
  linear_combination (haR + hbR * Real.sqrt 5) / 4

lemma toC_div4 (x : Z5) (ha : x.a % 4 = 0) (hb : x.b % 4 = 0) :
    (x.div4).toC = x.toC / 4 := by
  simp [toC, toR_div4 x ha hb]

private lemma mod5_sq_zero (a : ℤ) (h : (a ^ 2) % 5 = 0) : a % 5 = 0 := by
  have h1 : ((a % 5) * (a % 5)) % 5 = 0 := by simpa [sq, Int.mul_emod] using h
  have hrange : 0 ≤ a % 5 ∧ a % 5 < 5 :=
    ⟨Int.emod_nonneg a (by norm_num), Int.emod_lt_of_pos a (by norm_num)⟩
  rcases (show a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 by omega) with r | r | r | r | r
  · exact r
  · rw [r] at h1; norm_num at h1
  · rw [r] at h1; norm_num at h1
  · rw [r] at h1; norm_num at h1
  · rw [r] at h1; norm_num at h1

private lemma sq_eq_five_sq_zero : ∀ n : ℕ, ∀ a b : ℤ,
    a.natAbs + b.natAbs ≤ n → a ^ 2 = 5 * b ^ 2 → a = 0 ∧ b = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hle hsq
    have ha5 : a % 5 = 0 := mod5_sq_zero a (by rw [hsq]; exact Int.mul_emod_right 5 _)
    set a' := a / 5
    have ha_eq : a = 5 * a' := by omega
    have hb_sq : b ^ 2 = 5 * a' ^ 2 := by rw [ha_eq] at hsq; nlinarith
    have hb5 : b % 5 = 0 := mod5_sq_zero b (by rw [hb_sq]; exact Int.mul_emod_right 5 _)
    set b' := b / 5
    have hb_eq : b = 5 * b' := by omega
    by_cases h0 : a = 0 ∧ b = 0
    · exact h0
    · have hlt : a'.natAbs + b'.natAbs < n := by omega
      have hsq' : a' ^ 2 = 5 * b' ^ 2 := by rw [hb_eq] at hb_sq; nlinarith
      have ⟨ha0, hb0⟩ := ih (a'.natAbs + b'.natAbs) hlt a' b' le_rfl hsq'
      omega

lemma toR_eq_zero_iff (x : Z5) : x.toR = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hsq : (x.a : ℝ) ^ 2 = 5 * (x.b : ℝ) ^ 2 := by
      unfold toR at h
      have h1 : (x.a : ℝ) = -((x.b : ℝ) * Real.sqrt 5) := by linarith
      have h2 := congrArg (fun t => t ^ 2) h1
      have h5 : (Real.sqrt 5) ^ 2 = 5 := sqrt5_sq_R
      linear_combination h2 + (x.b : ℝ) ^ 2 * h5
    have hsqZ : x.a ^ 2 = 5 * x.b ^ 2 := by exact_mod_cast hsq
    have ⟨ha, hb⟩ := sq_eq_five_sq_zero (x.a.natAbs + x.b.natAbs) x.a x.b le_rfl hsqZ
    ext <;> assumption
  · rintro rfl; exact toR_zero

lemma toC_eq_zero_iff (x : Z5) : x.toC = 0 ↔ x = 0 := by
  unfold toC
  rw [Complex.ofReal_eq_zero]
  exact toR_eq_zero_iff x

lemma toC_injective : Function.Injective toC := by
  intro x y h
  have hsub : (x - y).toC = 0 := by rw [toC_sub, h, sub_self]
  have h0 : x - y = 0 := (toC_eq_zero_iff (x - y)).mp hsub
  have ha : x.a - y.a = 0 := congrArg Z5.a h0
  have hb : x.b - y.b = 0 := congrArg Z5.b h0
  ext <;> omega

end Z5

/-! ### 2. Exact `ℤ[√5, √17]` arithmetic -/

@[ext]
structure Z5_17 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq, Repr

namespace Z5_17

def zero : Z5_17 := ⟨0, 0, 0, 0⟩
def one : Z5_17 := ⟨1, 0, 0, 0⟩
def ofInt (n : ℤ) : Z5_17 := ⟨n, 0, 0, 0⟩
def ofZ5 (z : Z5) : Z5_17 := ⟨z.a, z.b, 0, 0⟩
def add (x y : Z5_17) : Z5_17 := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
def sub (x y : Z5_17) : Z5_17 := ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩
def neg (x : Z5_17) : Z5_17 := ⟨-x.a, -x.b, -x.c, -x.d⟩
def mul (x y : Z5_17) : Z5_17 :=
  ⟨x.a * y.a + 5 * x.b * y.b + 17 * x.c * y.c + 85 * x.d * y.d,
   x.a * y.b + x.b * y.a + 17 * x.c * y.d + 17 * x.d * y.c,
   x.a * y.c + x.c * y.a + 5 * x.b * y.d + 5 * x.d * y.b,
   x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b⟩
def smul (k : ℤ) (x : Z5_17) : Z5_17 := ⟨k * x.a, k * x.b, k * x.c, k * x.d⟩

def pow : Z5_17 → ℕ → Z5_17
  | _, 0 => one
  | x, n + 1 => mul x (pow x n)

instance : Zero Z5_17 := ⟨zero⟩
instance : One Z5_17 := ⟨one⟩
instance : Add Z5_17 := ⟨add⟩
instance : Sub Z5_17 := ⟨sub⟩
instance : Neg Z5_17 := ⟨neg⟩
instance : Mul Z5_17 := ⟨mul⟩

noncomputable def toR (x : Z5_17) : ℝ :=
  (x.a : ℝ) + (x.b : ℝ) * Real.sqrt 5
    + ((x.c : ℝ) + (x.d : ℝ) * Real.sqrt 5) * Real.sqrt 17

noncomputable def toC (x : Z5_17) : ℂ := ((x.toR : ℝ) : ℂ)

lemma sqrt17_sq_R : (Real.sqrt 17) ^ 2 = 17 := Real.sq_sqrt (by norm_num)

lemma toR_zero : (0 : Z5_17).toR = 0 := by
  change ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * Real.sqrt 5
    + (((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * Real.sqrt 5) * Real.sqrt 17 = 0; norm_num
lemma toR_one : (1 : Z5_17).toR = 1 := by
  change ((1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * Real.sqrt 5
    + (((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * Real.sqrt 5) * Real.sqrt 17 = 1; norm_num
lemma toR_ofInt (n : ℤ) : (ofInt n).toR = (n : ℝ) := by simp [toR, ofInt]
lemma toR_ofZ5 (z : Z5) : (ofZ5 z).toR = z.toR := by simp [toR, ofZ5, Z5.toR]
lemma toR_add (x y : Z5_17) : (x + y).toR = x.toR + y.toR := by
  change ((x.a + y.a : ℤ) : ℝ) + ((x.b + y.b : ℤ) : ℝ) * Real.sqrt 5
    + (((x.c + y.c : ℤ) : ℝ) + ((x.d + y.d : ℤ) : ℝ) * Real.sqrt 5) * Real.sqrt 17 = _
  unfold toR; push_cast; ring
lemma toR_sub (x y : Z5_17) : (x - y).toR = x.toR - y.toR := by
  change ((x.a - y.a : ℤ) : ℝ) + ((x.b - y.b : ℤ) : ℝ) * Real.sqrt 5
    + (((x.c - y.c : ℤ) : ℝ) + ((x.d - y.d : ℤ) : ℝ) * Real.sqrt 5) * Real.sqrt 17 = _
  unfold toR; push_cast; ring
lemma toR_neg (x : Z5_17) : (-x).toR = -x.toR := by
  change ((-x.a : ℤ) : ℝ) + ((-x.b : ℤ) : ℝ) * Real.sqrt 5
    + (((-x.c : ℤ) : ℝ) + ((-x.d : ℤ) : ℝ) * Real.sqrt 5) * Real.sqrt 17 = _
  unfold toR; push_cast; ring
lemma toR_mul (x y : Z5_17) : (x * y).toR = x.toR * y.toR := by
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have h17 : Real.sqrt 17 * Real.sqrt 17 = 17 := Real.mul_self_sqrt (by norm_num)
  change ((x.a * y.a + 5 * x.b * y.b + 17 * x.c * y.c + 85 * x.d * y.d : ℤ) : ℝ)
    + ((x.a * y.b + x.b * y.a + 17 * x.c * y.d + 17 * x.d * y.c : ℤ) : ℝ) * Real.sqrt 5
    + (((x.a * y.c + x.c * y.a + 5 * x.b * y.d + 5 * x.d * y.b : ℤ) : ℝ)
      + ((x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b : ℤ) : ℝ) * Real.sqrt 5) * Real.sqrt 17
    = x.toR * y.toR
  unfold toR; push_cast
  linear_combination
    -((x.b : ℝ) * (y.b : ℝ) + (x.b : ℝ) * (y.d : ℝ) * Real.sqrt 17
      + (x.d : ℝ) * (y.b : ℝ) * Real.sqrt 17 + 17 * (x.d : ℝ) * (y.d : ℝ)) * h5
    -((x.c : ℝ) * (y.c : ℝ) + (x.c : ℝ) * (y.d : ℝ) * Real.sqrt 5
      + (x.d : ℝ) * (y.c : ℝ) * Real.sqrt 5
      + (x.d : ℝ) * (y.d : ℝ) * (Real.sqrt 5 * Real.sqrt 5)) * h17
lemma toR_smul (k : ℤ) (x : Z5_17) : (smul k x).toR = (k : ℝ) * x.toR := by
  change ((k * x.a : ℤ) : ℝ) + ((k * x.b : ℤ) : ℝ) * Real.sqrt 5
    + (((k * x.c : ℤ) : ℝ) + ((k * x.d : ℤ) : ℝ) * Real.sqrt 5) * Real.sqrt 17 = _
  unfold toR; push_cast; ring
lemma toR_pow (x : Z5_17) (n : ℕ) : (x.pow n).toR = x.toR ^ n := by
  induction n with
  | zero => exact toR_one
  | succ n ih =>
    change (x * x.pow n).toR = x.toR ^ (n + 1)
    rw [toR_mul, ih, pow_succ']

lemma toC_zero : (0 : Z5_17).toC = 0 := by simp [toC, toR_zero]
lemma toC_one : (1 : Z5_17).toC = 1 := by simp [toC, toR_one]
lemma toC_ofInt (n : ℤ) : (ofInt n).toC = (n : ℂ) := by simp [toC, toR_ofInt]
lemma toC_ofZ5 (z : Z5) : (ofZ5 z).toC = z.toC := by simp [toC, Z5.toC, toR_ofZ5]
lemma toC_add (x y : Z5_17) : (x + y).toC = x.toC + y.toC := by simp [toC, toR_add]
lemma toC_sub (x y : Z5_17) : (x - y).toC = x.toC - y.toC := by simp [toC, toR_sub]
lemma toC_neg (x : Z5_17) : (-x).toC = -x.toC := by simp [toC, toR_neg]
lemma toC_mul (x y : Z5_17) : (x * y).toC = x.toC * y.toC := by simp [toC, toR_mul]
lemma toC_smul (k : ℤ) (x : Z5_17) : (smul k x).toC = (k : ℂ) * x.toC := by simp [toC, toR_smul]
lemma toC_pow (x : Z5_17) (n : ℕ) : (x.pow n).toC = x.toC ^ n := by simp [toC, toR_pow]

private lemma mod17_pair_zero (a b : ℤ)
    (h1 : (a ^ 2 + 5 * b ^ 2) % 17 = 0) (h2 : (a * b) % 17 = 0) :
    a % 17 = 0 ∧ b % 17 = 0 := by
  have h1' : ((a % 17) ^ 2 + 5 * (b % 17) ^ 2) % 17 = 0 := by
    have ha := Int.emod_add_mul_ediv a 17
    have hb := Int.emod_add_mul_ediv b 17
    have hEq : a ^ 2 + 5 * b ^ 2 = (a % 17) ^ 2 + 5 * (b % 17) ^ 2 +
        17 * ((a + a % 17) * (a / 17) + 5 * (b + b % 17) * (b / 17)) := by
      linear_combination (a + a % 17) * ha.symm + 5 * (b + b % 17) * hb.symm
    rw [hEq, Int.add_mul_emod_self_left] at h1
    exact h1
  have h2' : ((a % 17) * (b % 17)) % 17 = 0 := by simpa [Int.mul_emod] using h2
  have har : 0 ≤ a % 17 ∧ a % 17 < 17 :=
    ⟨Int.emod_nonneg a (by norm_num), Int.emod_lt_of_pos a (by norm_num)⟩
  have hbr : 0 ≤ b % 17 ∧ b % 17 < 17 :=
    ⟨Int.emod_nonneg b (by norm_num), Int.emod_lt_of_pos b (by norm_num)⟩
  have hcheck : ∀ i j : Fin 17,
      ((i.val : ℤ) ^ 2 + 5 * (j.val : ℤ) ^ 2) % 17 = 0 →
      ((i.val : ℤ) * (j.val : ℤ)) % 17 = 0 →
      i.val = 0 ∧ j.val = 0 := by decide
  have ha_nat : (a % 17).toNat < 17 := by omega
  have hb_nat : (b % 17).toNat < 17 := by omega
  have ha_eq : ((a % 17).toNat : ℤ) = a % 17 := by omega
  have hb_eq : ((b % 17).toNat : ℤ) = b % 17 := by omega
  have ⟨hi, hj⟩ := hcheck ⟨(a % 17).toNat, ha_nat⟩ ⟨(b % 17).toNat, hb_nat⟩
    (by simpa [ha_eq, hb_eq] using h1') (by simpa [ha_eq, hb_eq] using h2')
  have hi0 : (a % 17).toNat = 0 := hi
  have hj0 : (b % 17).toNat = 0 := hj
  omega

private lemma descent_5_17 : ∀ n : ℕ, ∀ a b c d : ℤ,
    a.natAbs + b.natAbs + c.natAbs + d.natAbs ≤ n →
    a ^ 2 + 5 * b ^ 2 = 17 * (c ^ 2 + 5 * d ^ 2) →
    a * b = 17 * (c * d) →
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b c d hle h1 h2
    have ⟨ha17, hb17⟩ := mod17_pair_zero a b
      (by rw [h1]; exact Int.mul_emod_right 17 _)
      (by rw [h2]; exact Int.mul_emod_right 17 _)
    set a' := a / 17
    set b' := b / 17
    have ha_eq : a = 17 * a' := by omega
    have hb_eq : b = 17 * b' := by omega
    have h1' : c ^ 2 + 5 * d ^ 2 = 17 * (a' ^ 2 + 5 * b' ^ 2) := by
      rw [ha_eq, hb_eq] at h1; nlinarith
    have h2' : c * d = 17 * (a' * b') := by
      rw [ha_eq, hb_eq] at h2; nlinarith
    have ⟨hc17, hd17⟩ := mod17_pair_zero c d
      (by rw [h1']; exact Int.mul_emod_right 17 _)
      (by rw [h2']; exact Int.mul_emod_right 17 _)
    set c' := c / 17
    set d' := d / 17
    have hc_eq : c = 17 * c' := by omega
    have hd_eq : d = 17 * d' := by omega
    by_cases h0 : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0
    · exact h0
    · have hlt : a'.natAbs + b'.natAbs + c'.natAbs + d'.natAbs < n := by omega
      have h1'' : a' ^ 2 + 5 * b' ^ 2 = 17 * (c' ^ 2 + 5 * d' ^ 2) := by
        rw [hc_eq, hd_eq] at h1'; nlinarith
      have h2'' : a' * b' = 17 * (c' * d') := by
        rw [hc_eq, hd_eq] at h2'; nlinarith
      have ⟨ha0, hb0, hc0, hd0⟩ := ih _ hlt a' b' c' d' le_rfl h1'' h2''
      omega

lemma toR_eq_zero_iff (x : Z5_17) : x.toR = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hsq : ((x.a : ℝ) + (x.b : ℝ) * Real.sqrt 5) ^ 2 =
        17 * ((x.c : ℝ) + (x.d : ℝ) * Real.sqrt 5) ^ 2 := by
      unfold toR at h
      have h1 : (x.a : ℝ) + (x.b : ℝ) * Real.sqrt 5 =
          -(((x.c : ℝ) + (x.d : ℝ) * Real.sqrt 5) * Real.sqrt 17) := by linarith
      have h2 := congrArg (fun t => t ^ 2) h1
      have h17 : (Real.sqrt 17) ^ 2 = 17 := sqrt17_sq_R
      linear_combination h2 + ((x.c : ℝ) + (x.d : ℝ) * Real.sqrt 5) ^ 2 * h17
    have h5 : (Real.sqrt 5) ^ 2 = 5 := Z5.sqrt5_sq_R
    have hz5 : (⟨x.a ^ 2 + 5 * x.b ^ 2 - 17 * (x.c ^ 2 + 5 * x.d ^ 2),
        2 * (x.a * x.b - 17 * (x.c * x.d))⟩ : Z5).toR = 0 := by
      unfold Z5.toR; push_cast
      linear_combination hsq - ((x.b : ℝ) ^ 2 - 17 * (x.d : ℝ) ^ 2) * h5
    have hz5_0 := (Z5.toR_eq_zero_iff _).mp hz5
    have h1 : x.a ^ 2 + 5 * x.b ^ 2 = 17 * (x.c ^ 2 + 5 * x.d ^ 2) := by
      have h := congrArg Z5.a hz5_0
      change x.a ^ 2 + 5 * x.b ^ 2 - 17 * (x.c ^ 2 + 5 * x.d ^ 2) = 0 at h
      omega
    have h2 : x.a * x.b = 17 * (x.c * x.d) := by
      have h := congrArg Z5.b hz5_0
      change 2 * (x.a * x.b - 17 * (x.c * x.d)) = 0 at h
      omega
    have ⟨ha, hb, hc, hd⟩ := descent_5_17 _ x.a x.b x.c x.d le_rfl h1 h2
    ext <;> assumption
  · rintro rfl; exact toR_zero

lemma toC_eq_zero_iff (x : Z5_17) : x.toC = 0 ↔ x = 0 := by
  unfold toC
  rw [Complex.ofReal_eq_zero]
  exact toR_eq_zero_iff x

lemma toC_injective : Function.Injective toC := by
  intro x y h
  have hsub : (x - y).toC = 0 := by rw [toC_sub, h, sub_self]
  have h0 : x - y = 0 := (toC_eq_zero_iff (x - y)).mp hsub
  have ha : x.a - y.a = 0 := congrArg Z5_17.a h0
  have hb : x.b - y.b = 0 := congrArg Z5_17.b h0
  have hc : x.c - y.c = 0 := congrArg Z5_17.c h0
  have hd : x.d - y.d = 0 := congrArg Z5_17.d h0
  ext <;> omega

end Z5_17

/-! ### 3. Quaternion algebra on `ℂ⁴` and `ℝ⁴` -/

abbrev C4 := Fin 4 → ℂ
abbrev R4 := Fin 4 → ℝ

def qmulC (a b : C4) : C4
  | 0 => a 0 * b 0 - a 1 * b 1 - a 2 * b 2 - a 3 * b 3
  | 1 => a 0 * b 1 + a 1 * b 0 + a 2 * b 3 - a 3 * b 2
  | 2 => a 0 * b 2 - a 1 * b 3 + a 2 * b 0 + a 3 * b 1
  | 3 => a 0 * b 3 + a 1 * b 2 - a 2 * b 1 + a 3 * b 0

def qconjC (a : C4) : C4
  | 0 => a 0
  | 1 => -a 1
  | 2 => -a 2
  | 3 => -a 3

def qnegC (a : C4) : C4 := fun i => -a i

def qdotC (a b : C4) : ℂ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3

def qnorm2C (a : C4) : ℂ := qdotC a a

def qmulR (a b : R4) : R4
  | 0 => a 0 * b 0 - a 1 * b 1 - a 2 * b 2 - a 3 * b 3
  | 1 => a 0 * b 1 + a 1 * b 0 + a 2 * b 3 - a 3 * b 2
  | 2 => a 0 * b 2 - a 1 * b 3 + a 2 * b 0 + a 3 * b 1
  | 3 => a 0 * b 3 + a 1 * b 2 - a 2 * b 1 + a 3 * b 0

def qconjR (a : R4) : R4
  | 0 => a 0
  | 1 => -a 1
  | 2 => -a 2
  | 3 => -a 3

def qdotR (a b : R4) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3

def toC4 (a : R4) : C4 := fun i => (a i : ℂ)

lemma toC4_qmul (a b : R4) : toC4 (qmulR a b) = qmulC (toC4 a) (toC4 b) := by
  ext i; fin_cases i <;> simp [toC4, qmulR, qmulC]

lemma toC4_qconj (a : R4) : toC4 (qconjR a) = qconjC (toC4 a) := by
  ext i; fin_cases i <;> simp [toC4, qconjR, qconjC]

lemma toC4_qdot (a b : R4) : (qdotR a b : ℂ) = qdotC (toC4 a) (toC4 b) := by
  simp [qdotR, qdotC, toC4]

lemma qmulC_assoc (a b c : C4) : qmulC (qmulC a b) c = qmulC a (qmulC b c) := by
  ext i; fin_cases i <;> simp [qmulC] <;> ring

lemma qconjC_qmul (a b : C4) : qconjC (qmulC a b) = qmulC (qconjC b) (qconjC a) := by
  ext i; fin_cases i <;> simp [qconjC, qmulC] <;> ring

lemma qconjC_qconj (a : C4) : qconjC (qconjC a) = a := by
  ext i; fin_cases i <;> simp [qconjC]

lemma qmulC_qconj_left (a : C4) (h : qnorm2C a = 1) (x : C4) :
    qmulC (qconjC a) (qmulC a x) = x := by
  unfold qnorm2C qdotC at h
  ext i; fin_cases i
  · simp [qmulC, qconjC]; linear_combination x 0 * h
  · simp [qmulC, qconjC]; linear_combination x 1 * h
  · simp [qmulC, qconjC]; linear_combination x 2 * h
  · simp [qmulC, qconjC]; linear_combination x 3 * h

lemma qmulC_qconj_right (a : C4) (h : qnorm2C a = 1) (x : C4) :
    qmulC (qmulC x a) (qconjC a) = x := by
  unfold qnorm2C qdotC at h
  ext i; fin_cases i
  · simp [qmulC, qconjC]; linear_combination x 0 * h
  · simp [qmulC, qconjC]; linear_combination x 1 * h
  · simp [qmulC, qconjC]; linear_combination x 2 * h
  · simp [qmulC, qconjC]; linear_combination x 3 * h

lemma qdotC_qmul_lr (a u x v : C4) :
    qdotC a (qmulC (qmulC u x) (qconjC v)) = qdotC (qmulC (qmulC (qconjC u) a) v) x := by
  simp [qdotC, qmulC, qconjC]; ring

lemma qnorm2C_qmul (a b : C4) : qnorm2C (qmulC a b) = qnorm2C a * qnorm2C b := by
  simp [qnorm2C, qdotC, qmulC]; ring

lemma qnorm2C_qconj (a : C4) : qnorm2C (qconjC a) = qnorm2C a := by
  simp [qnorm2C, qdotC, qconjC]

lemma qmulC_smul_left (c : ℂ) (a b : C4) :
    qmulC (fun i => c * a i) b = fun i => c * qmulC a b i := by
  ext i; fin_cases i <;> simp [qmulC] <;> ring

lemma qmulC_smul_right (c : ℂ) (a b : C4) :
    qmulC a (fun i => c * b i) = fun i => c * qmulC a b i := by
  ext i; fin_cases i <;> simp [qmulC] <;> ring

lemma qmulC_add_right (a b c : C4) :
    qmulC a (fun i => b i + c i) = fun i => qmulC a b i + qmulC a c i := by
  ext i; fin_cases i <;> simp [qmulC] <;> ring

lemma qmulC_add_left (a b c : C4) :
    qmulC (fun i => a i + b i) c = fun i => qmulC a c i + qmulC b c i := by
  ext i; fin_cases i <;> simp [qmulC] <;> ring

/-- Quaternion reflection `r_w(x) = -w x̄ w = x - 2(w · x) w` when `‖w‖² = 1`. -/
lemma qrefl_eq (w x : C4) (hw : qnorm2C w = 1) :
    qnegC (qmulC (qmulC w (qconjC x)) w) = fun i => x i - 2 * qdotC w x * w i := by
  unfold qnorm2C qdotC at hw
  ext i; fin_cases i
  · simp [qnegC, qmulC, qconjC, qdotC]; linear_combination x 0 * hw
  · simp [qnegC, qmulC, qconjC, qdotC]; linear_combination x 1 * hw
  · simp [qnegC, qmulC, qconjC, qdotC]; linear_combination x 2 * hw
  · simp [qnegC, qmulC, qconjC, qdotC]; linear_combination x 3 * hw

/-! ### 4. Scaled integer representation `Q4Z5` of `2I` (all 120 unit quaternions) -/

@[ext]
structure Q4Z5 where
  c0 : Z5
  c1 : Z5
  c2 : Z5
  c3 : Z5
  deriving DecidableEq, Repr

namespace Q4Z5

def qneg (a : Q4Z5) : Q4Z5 := ⟨-a.c0, -a.c1, -a.c2, -a.c3⟩
def qconj (a : Q4Z5) : Q4Z5 := ⟨a.c0, -a.c1, -a.c2, -a.c3⟩

def qmulRaw (a b : Q4Z5) : Q4Z5 :=
  ⟨a.c0 * b.c0 - a.c1 * b.c1 - a.c2 * b.c2 - a.c3 * b.c3,
   a.c0 * b.c1 + a.c1 * b.c0 + a.c2 * b.c3 - a.c3 * b.c2,
   a.c0 * b.c2 - a.c1 * b.c3 + a.c2 * b.c0 + a.c3 * b.c1,
   a.c0 * b.c3 + a.c1 * b.c2 - a.c2 * b.c1 + a.c3 * b.c0⟩

def div4 (a : Q4Z5) : Q4Z5 := ⟨a.c0.div4, a.c1.div4, a.c2.div4, a.c3.div4⟩

def isDiv4 (a : Q4Z5) : Bool :=
  a.c0.a % 4 == 0 && a.c0.b % 4 == 0 &&
  a.c1.a % 4 == 0 && a.c1.b % 4 == 0 &&
  a.c2.a % 4 == 0 && a.c2.b % 4 == 0 &&
  a.c3.a % 4 == 0 && a.c3.b % 4 == 0

def qmul4 (a b : Q4Z5) : Q4Z5 := (qmulRaw a b).div4

def norm2Raw (a : Q4Z5) : Z5 :=
  a.c0 * a.c0 + a.c1 * a.c1 + a.c2 * a.c2 + a.c3 * a.c3

def coord (a : Q4Z5) : Fin 4 → Z5
  | 0 => a.c0
  | 1 => a.c1
  | 2 => a.c2
  | 3 => a.c3

def key (q : Q4Z5) : ℤ :=
  (((((((q.c0.a + 8) * 16 + (q.c0.b + 8)) * 16 + (q.c1.a + 8)) * 16 + (q.c1.b + 8)) * 16
    + (q.c2.a + 8)) * 16 + (q.c2.b + 8)) * 16 + (q.c3.a + 8)) * 16 + (q.c3.b + 8)

noncomputable def toR4 (a : Q4Z5) : R4 := fun i => (a.coord i).toR / 4
noncomputable def toC4 (a : Q4Z5) : C4 := Icosic3000.toC4 a.toR4

lemma toC4_eq (a : Q4Z5) (i : Fin 4) : a.toC4 i = (a.coord i).toC / 4 := by
  simp [toC4, Icosic3000.toC4, toR4, Z5.toC]

lemma toC4_qneg (a : Q4Z5) : a.qneg.toC4 = qnegC a.toC4 := by
  ext i; fin_cases i <;> simp [toC4_eq, qneg, coord, qnegC, Z5.toC_neg] <;> ring

lemma toC4_qconj (a : Q4Z5) : a.qconj.toC4 = qconjC a.toC4 := by
  ext i; fin_cases i <;> simp [toC4_eq, qconj, coord, qconjC, Z5.toC_neg] <;> ring

lemma toC4_qmul4 (a b : Q4Z5) (h : (qmulRaw a b).isDiv4 = true) :
    (qmul4 a b).toC4 = qmulC a.toC4 b.toC4 := by
  simp only [isDiv4, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h0a, h0b⟩, h1a⟩, h1b⟩, h2a⟩, h2b⟩, h3a⟩, h3b⟩
  ext i
  fin_cases i
  · simp only [toC4_eq, qmul4, div4, coord, qmulC]
    rw [Z5.toC_div4 _ h0a h0b]
    simp [qmulRaw, Z5.toC_sub, Z5.toC_mul]; ring
  · simp only [toC4_eq, qmul4, div4, coord, qmulC]
    rw [Z5.toC_div4 _ h1a h1b]
    simp [qmulRaw, Z5.toC_add, Z5.toC_sub, Z5.toC_mul]; ring
  · simp only [toC4_eq, qmul4, div4, coord, qmulC]
    rw [Z5.toC_div4 _ h2a h2b]
    simp [qmulRaw, Z5.toC_add, Z5.toC_sub, Z5.toC_mul]; ring
  · simp only [toC4_eq, qmul4, div4, coord, qmulC]
    rw [Z5.toC_div4 _ h3a h3b]
    simp [qmulRaw, Z5.toC_add, Z5.toC_sub, Z5.toC_mul]; ring

lemma qnorm2C_of_norm2Raw (a : Q4Z5) (h : a.norm2Raw = ⟨16, 0⟩) :
    qnorm2C a.toC4 = 1 := by
  have hc : a.norm2Raw.toC = 16 := by
    rw [h]; simp [Z5.toC, Z5.toR]
  unfold norm2Raw at hc
  simp only [Z5.toC_add, Z5.toC_mul] at hc
  unfold qnorm2C qdotC
  simp only [toC4_eq, coord]
  linear_combination hc / 16

lemma toC4_injective : Function.Injective toC4 := by
  intro a b h
  have hcoord : ∀ i : Fin 4, a.coord i = b.coord i := by
    intro i
    have hi := congrFun h i
    simp only [toC4_eq] at hi
    have hi' : (a.coord i).toC = (b.coord i).toC := by linear_combination 4 * hi
    exact Z5.toC_injective hi'
  ext
  · exact congrArg Z5.a (hcoord 0)
  · exact congrArg Z5.b (hcoord 0)
  · exact congrArg Z5.a (hcoord 1)
  · exact congrArg Z5.b (hcoord 1)
  · exact congrArg Z5.a (hcoord 2)
  · exact congrArg Z5.b (hcoord 2)
  · exact congrArg Z5.a (hcoord 3)
  · exact congrArg Z5.b (hcoord 3)

end Q4Z5

/-! ### 5. The 60 projective roots `V60` and 120 unit quaternions `2I` -/

def V60_arr : Array Q4Z5 := #[
  ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨-1, 1⟩, ⟨-2, 0⟩, ⟨-1, -1⟩⟩,
  ⟨⟨0, 0⟩, ⟨-1, 1⟩, ⟨-2, 0⟩, ⟨1, 1⟩⟩,
  ⟨⟨0, 0⟩, ⟨-1, 1⟩, ⟨2, 0⟩, ⟨-1, -1⟩⟩,
  ⟨⟨0, 0⟩, ⟨-1, 1⟩, ⟨2, 0⟩, ⟨1, 1⟩⟩,
  ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨-1, -1⟩, ⟨1, -1⟩⟩,
  ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨-1, -1⟩, ⟨-1, 1⟩⟩,
  ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 1⟩, ⟨1, -1⟩⟩,
  ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 1⟩, ⟨-1, 1⟩⟩,
  ⟨⟨0, 0⟩, ⟨1, 1⟩, ⟨1, -1⟩, ⟨-2, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨1, 1⟩, ⟨1, -1⟩, ⟨2, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨1, 1⟩, ⟨-1, 1⟩, ⟨-2, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨1, 1⟩, ⟨-1, 1⟩, ⟨2, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨-1, 1⟩, ⟨-1, -1⟩, ⟨-2, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨-1, 1⟩, ⟨-1, -1⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨-1, 1⟩, ⟨-2, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩⟩,
  ⟨⟨-1, 1⟩, ⟨-2, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩⟩,
  ⟨⟨-1, 1⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-2, 0⟩⟩,
  ⟨⟨-1, 1⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨2, 0⟩⟩,
  ⟨⟨-1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨-2, 0⟩⟩,
  ⟨⟨-1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨2, 0⟩⟩,
  ⟨⟨-1, 1⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩⟩,
  ⟨⟨-1, 1⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩⟩,
  ⟨⟨-1, 1⟩, ⟨1, 1⟩, ⟨-2, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨-1, 1⟩, ⟨1, 1⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨1, -1⟩⟩,
  ⟨⟨2, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩⟩,
  ⟨⟨2, 0⟩, ⟨-2, 0⟩, ⟨-2, 0⟩, ⟨-2, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨-2, 0⟩, ⟨-2, 0⟩, ⟨2, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨-2, 0⟩, ⟨2, 0⟩, ⟨-2, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨-2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨1, -1⟩, ⟨-1, -1⟩, ⟨0, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨1, -1⟩, ⟨1, 1⟩, ⟨0, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨-1, -1⟩⟩,
  ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨1, 1⟩⟩,
  ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨-1, -1⟩⟩,
  ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨1, 1⟩⟩,
  ⟨⟨2, 0⟩, ⟨-1, 1⟩, ⟨-1, -1⟩, ⟨0, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨-1, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨-2, 0⟩, ⟨-2, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨-2, 0⟩, ⟨2, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨-2, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨1, -1⟩⟩,
  ⟨⟨2, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩⟩,
  ⟨⟨1, 1⟩, ⟨-2, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩⟩,
  ⟨⟨1, 1⟩, ⟨-2, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩⟩,
  ⟨⟨1, 1⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨-2, 0⟩⟩,
  ⟨⟨1, 1⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨2, 0⟩⟩,
  ⟨⟨1, 1⟩, ⟨0, 0⟩, ⟨-2, 0⟩, ⟨1, -1⟩⟩,
  ⟨⟨1, 1⟩, ⟨0, 0⟩, ⟨-2, 0⟩, ⟨-1, 1⟩⟩,
  ⟨⟨1, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, -1⟩⟩,
  ⟨⟨1, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨-1, 1⟩⟩,
  ⟨⟨1, 1⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨-2, 0⟩⟩,
  ⟨⟨1, 1⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩⟩,
  ⟨⟨1, 1⟩, ⟨2, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩⟩,
  ⟨⟨1, 1⟩, ⟨2, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩⟩,
  ⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
]

lemma V60_arr_size : V60_arr.size = 60 := rfl

def V60_Z5 (i : Fin 60) : Q4Z5 := V60_arr[i.val]'(by rw [V60_arr_size]; exact i.isLt)

def G120_Z5 (i : Fin 120) : Q4Z5 :=
  if h : i.val < 60 then V60_Z5 ⟨i.val, h⟩
  else (V60_Z5 ⟨i.val - 60, by omega⟩).qneg

noncomputable def V60_R (i : Fin 60) : R4 := (V60_Z5 i).toR4
noncomputable def V60_C (i : Fin 60) : C4 := (V60_Z5 i).toC4
noncomputable def G120_R (i : Fin 120) : R4 := (G120_Z5 i).toR4
noncomputable def G120_C (i : Fin 120) : C4 := (G120_Z5 i).toC4

def idx_1 : Fin 120 := ⟨59, by decide⟩
def idx_neg1 : Fin 120 := ⟨119, by decide⟩
def idx_i : Fin 120 := ⟨14, by decide⟩
def idx_j : Fin 120 := ⟨1, by decide⟩
def idx_k : Fin 120 := ⟨0, by decide⟩
def gen1 : Fin 120 := ⟨44, by decide⟩
def gen2 : Fin 120 := ⟨3, by decide⟩

def perm1_arr : Array (Fin 120) := #[
  ⟨91, by decide⟩, ⟨101, by decide⟩, ⟨37, by decide⟩, ⟨76, by decide⟩, ⟨67, by decide⟩, ⟨109, by decide⟩, ⟨23, by decide⟩, ⟨10, by decide⟩, ⟨99, by decide⟩, ⟨111, by decide⟩, ⟨4, by decide⟩, ⟨88, by decide⟩, ⟨80, by decide⟩, ⟨107, by decide⟩, ⟨90, by decide⟩, ⟨52, by decide⟩, ⟨18, by decide⟩, ⟨48, by decide⟩, ⟨3, by decide⟩, ⟨55, by decide⟩, ⟨25, by decide⟩, ⟨66, by decide⟩, ⟨95, by decide⟩, ⟨21, by decide⟩, ⟨87, by decide⟩, ⟨12, by decide⟩, ⟨93, by decide⟩, ⟨50, by decide⟩, ⟨36, by decide⟩, ⟨59, by decide⟩, ⟨42, by decide⟩, ⟨32, by decide⟩, ⟨0, by decide⟩, ⟨57, by decide⟩, ⟨62, by decide⟩, ⟨53, by decide⟩, ⟨11, by decide⟩, ⟨34, by decide⟩, ⟨77, by decide⟩, ⟨45, by decide⟩, ⟨79, by decide⟩, ⟨43, by decide⟩, ⟨14, by decide⟩, ⟨1, by decide⟩, ⟨89, by decide⟩, ⟨8, by decide⟩, ⟨75, by decide⟩, ⟨56, by decide⟩, ⟨38, by decide⟩, ⟨54, by decide⟩, ⟨24, by decide⟩, ⟨58, by decide⟩, ⟨46, by decide⟩, ⟨22, by decide⟩, ⟨5, by decide⟩, ⟨40, by decide⟩, ⟨13, by decide⟩, ⟨26, by decide⟩, ⟨9, by decide⟩, ⟨44, by decide⟩, ⟨31, by decide⟩, ⟨41, by decide⟩, ⟨97, by decide⟩, ⟨16, by decide⟩, ⟨7, by decide⟩, ⟨49, by decide⟩, ⟨83, by decide⟩, ⟨70, by decide⟩, ⟨39, by decide⟩, ⟨51, by decide⟩, ⟨64, by decide⟩, ⟨28, by decide⟩, ⟨20, by decide⟩, ⟨47, by decide⟩, ⟨30, by decide⟩, ⟨112, by decide⟩, ⟨78, by decide⟩, ⟨108, by decide⟩, ⟨63, by decide⟩, ⟨115, by decide⟩, ⟨85, by decide⟩, ⟨6, by decide⟩, ⟨35, by decide⟩, ⟨81, by decide⟩, ⟨27, by decide⟩, ⟨72, by decide⟩, ⟨33, by decide⟩, ⟨110, by decide⟩, ⟨96, by decide⟩, ⟨119, by decide⟩, ⟨102, by decide⟩, ⟨92, by decide⟩, ⟨60, by decide⟩, ⟨117, by decide⟩, ⟨2, by decide⟩, ⟨113, by decide⟩, ⟨71, by decide⟩, ⟨94, by decide⟩, ⟨17, by decide⟩, ⟨105, by decide⟩, ⟨19, by decide⟩, ⟨103, by decide⟩, ⟨74, by decide⟩, ⟨61, by decide⟩, ⟨29, by decide⟩, ⟨68, by decide⟩, ⟨15, by decide⟩, ⟨116, by decide⟩, ⟨98, by decide⟩, ⟨114, by decide⟩, ⟨84, by decide⟩, ⟨118, by decide⟩, ⟨106, by decide⟩, ⟨82, by decide⟩, ⟨65, by decide⟩, ⟨100, by decide⟩, ⟨73, by decide⟩, ⟨86, by decide⟩, ⟨69, by decide⟩, ⟨104, by decide⟩
]
lemma perm1_arr_size : perm1_arr.size = 120 := rfl
def perm1 (i : Fin 120) : Fin 120 := perm1_arr[i.val]'(by rw [perm1_arr_size]; exact i.isLt)

def perm2_arr : Array (Fin 120) := #[
  ⟨118, by decide⟩, ⟨28, by decide⟩, ⟨26, by decide⟩, ⟨119, by decide⟩, ⟨54, by decide⟩, ⟨105, by decide⟩, ⟨75, by decide⟩, ⟨107, by decide⟩, ⟨32, by decide⟩, ⟨70, by decide⟩, ⟨9, by decide⟩, ⟨111, by decide⟩, ⟨22, by decide⟩, ⟨101, by decide⟩, ⟨79, by decide⟩, ⟨6, by decide⟩, ⟨33, by decide⟩, ⟨57, by decide⟩, ⟨100, by decide⟩, ⟨14, by decide⟩, ⟨108, by decide⟩, ⟨50, by decide⟩, ⟨72, by decide⟩, ⟨44, by decide⟩, ⟨115, by decide⟩, ⟨89, by decide⟩, ⟨62, by decide⟩, ⟨39, by decide⟩, ⟨61, by decide⟩, ⟨25, by decide⟩, ⟨94, by decide⟩, ⟨52, by decide⟩, ⟨68, by decide⟩, ⟨76, by decide⟩, ⟨30, by decide⟩, ⟨46, by decide⟩, ⟨113, by decide⟩, ⟨56, by decide⟩, ⟨103, by decide⟩, ⟨87, by decide⟩, ⟨18, by decide⟩, ⟨13, by decide⟩, ⟨109, by decide⟩, ⟨38, by decide⟩, ⟨83, by decide⟩, ⟨5, by decide⟩, ⟨95, by decide⟩, ⟨7, by decide⟩, ⟨20, by decide⟩, ⟨42, by decide⟩, ⟨81, by decide⟩, ⟨11, by decide⟩, ⟨91, by decide⟩, ⟨36, by decide⟩, ⟨64, by decide⟩, ⟨24, by decide⟩, ⟨97, by decide⟩, ⟨77, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨58, by decide⟩, ⟨88, by decide⟩, ⟨86, by decide⟩, ⟨59, by decide⟩, ⟨114, by decide⟩, ⟨45, by decide⟩, ⟨15, by decide⟩, ⟨47, by decide⟩, ⟨92, by decide⟩, ⟨10, by decide⟩, ⟨69, by decide⟩, ⟨51, by decide⟩, ⟨82, by decide⟩, ⟨41, by decide⟩, ⟨19, by decide⟩, ⟨66, by decide⟩, ⟨93, by decide⟩, ⟨117, by decide⟩, ⟨40, by decide⟩, ⟨74, by decide⟩, ⟨48, by decide⟩, ⟨110, by decide⟩, ⟨12, by decide⟩, ⟨104, by decide⟩, ⟨55, by decide⟩, ⟨29, by decide⟩, ⟨2, by decide⟩, ⟨99, by decide⟩, ⟨1, by decide⟩, ⟨85, by decide⟩, ⟨34, by decide⟩, ⟨112, by decide⟩, ⟨8, by decide⟩, ⟨16, by decide⟩, ⟨90, by decide⟩, ⟨106, by decide⟩, ⟨53, by decide⟩, ⟨116, by decide⟩, ⟨43, by decide⟩, ⟨27, by decide⟩, ⟨78, by decide⟩, ⟨73, by decide⟩, ⟨49, by decide⟩, ⟨98, by decide⟩, ⟨23, by decide⟩, ⟨65, by decide⟩, ⟨35, by decide⟩, ⟨67, by decide⟩, ⟨80, by decide⟩, ⟨102, by decide⟩, ⟨21, by decide⟩, ⟨71, by decide⟩, ⟨31, by decide⟩, ⟨96, by decide⟩, ⟨4, by decide⟩, ⟨84, by decide⟩, ⟨37, by decide⟩, ⟨17, by decide⟩, ⟨60, by decide⟩, ⟨63, by decide⟩
]
lemma perm2_arr_size : perm2_arr.size = 120 := rfl
def perm2 (i : Fin 120) : Fin 120 := perm2_arr[i.val]'(by rw [perm2_arr_size]; exact i.isLt)

def conj_arr : Array (Fin 120) := #[
  ⟨60, by decide⟩, ⟨61, by decide⟩, ⟨62, by decide⟩, ⟨63, by decide⟩, ⟨64, by decide⟩, ⟨65, by decide⟩, ⟨66, by decide⟩, ⟨67, by decide⟩, ⟨68, by decide⟩, ⟨69, by decide⟩, ⟨70, by decide⟩, ⟨71, by decide⟩, ⟨72, by decide⟩, ⟨73, by decide⟩, ⟨74, by decide⟩, ⟨26, by decide⟩, ⟨25, by decide⟩, ⟨24, by decide⟩, ⟨23, by decide⟩, ⟨22, by decide⟩, ⟨21, by decide⟩, ⟨20, by decide⟩, ⟨19, by decide⟩, ⟨18, by decide⟩, ⟨17, by decide⟩, ⟨16, by decide⟩, ⟨15, by decide⟩, ⟨46, by decide⟩, ⟨45, by decide⟩, ⟨44, by decide⟩, ⟨43, by decide⟩, ⟨42, by decide⟩, ⟨41, by decide⟩, ⟨40, by decide⟩, ⟨39, by decide⟩, ⟨38, by decide⟩, ⟨37, by decide⟩, ⟨36, by decide⟩, ⟨35, by decide⟩, ⟨34, by decide⟩, ⟨33, by decide⟩, ⟨32, by decide⟩, ⟨31, by decide⟩, ⟨30, by decide⟩, ⟨29, by decide⟩, ⟨28, by decide⟩, ⟨27, by decide⟩, ⟨58, by decide⟩, ⟨57, by decide⟩, ⟨56, by decide⟩, ⟨55, by decide⟩, ⟨54, by decide⟩, ⟨53, by decide⟩, ⟨52, by decide⟩, ⟨51, by decide⟩, ⟨50, by decide⟩, ⟨49, by decide⟩, ⟨48, by decide⟩, ⟨47, by decide⟩, ⟨59, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨86, by decide⟩, ⟨85, by decide⟩, ⟨84, by decide⟩, ⟨83, by decide⟩, ⟨82, by decide⟩, ⟨81, by decide⟩, ⟨80, by decide⟩, ⟨79, by decide⟩, ⟨78, by decide⟩, ⟨77, by decide⟩, ⟨76, by decide⟩, ⟨75, by decide⟩, ⟨106, by decide⟩, ⟨105, by decide⟩, ⟨104, by decide⟩, ⟨103, by decide⟩, ⟨102, by decide⟩, ⟨101, by decide⟩, ⟨100, by decide⟩, ⟨99, by decide⟩, ⟨98, by decide⟩, ⟨97, by decide⟩, ⟨96, by decide⟩, ⟨95, by decide⟩, ⟨94, by decide⟩, ⟨93, by decide⟩, ⟨92, by decide⟩, ⟨91, by decide⟩, ⟨90, by decide⟩, ⟨89, by decide⟩, ⟨88, by decide⟩, ⟨87, by decide⟩, ⟨118, by decide⟩, ⟨117, by decide⟩, ⟨116, by decide⟩, ⟨115, by decide⟩, ⟨114, by decide⟩, ⟨113, by decide⟩, ⟨112, by decide⟩, ⟨111, by decide⟩, ⟨110, by decide⟩, ⟨109, by decide⟩, ⟨108, by decide⟩, ⟨107, by decide⟩, ⟨119, by decide⟩
]
lemma conj_arr_size : conj_arr.size = 120 := rfl
def gconj (i : Fin 120) : Fin 120 := conj_arr[i.val]'(by rw [conj_arr_size]; exact i.isLt)

def neg_arr : Array (Fin 120) := #[
  ⟨60, by decide⟩, ⟨61, by decide⟩, ⟨62, by decide⟩, ⟨63, by decide⟩, ⟨64, by decide⟩, ⟨65, by decide⟩, ⟨66, by decide⟩, ⟨67, by decide⟩, ⟨68, by decide⟩, ⟨69, by decide⟩, ⟨70, by decide⟩, ⟨71, by decide⟩, ⟨72, by decide⟩, ⟨73, by decide⟩, ⟨74, by decide⟩, ⟨75, by decide⟩, ⟨76, by decide⟩, ⟨77, by decide⟩, ⟨78, by decide⟩, ⟨79, by decide⟩, ⟨80, by decide⟩, ⟨81, by decide⟩, ⟨82, by decide⟩, ⟨83, by decide⟩, ⟨84, by decide⟩, ⟨85, by decide⟩, ⟨86, by decide⟩, ⟨87, by decide⟩, ⟨88, by decide⟩, ⟨89, by decide⟩, ⟨90, by decide⟩, ⟨91, by decide⟩, ⟨92, by decide⟩, ⟨93, by decide⟩, ⟨94, by decide⟩, ⟨95, by decide⟩, ⟨96, by decide⟩, ⟨97, by decide⟩, ⟨98, by decide⟩, ⟨99, by decide⟩, ⟨100, by decide⟩, ⟨101, by decide⟩, ⟨102, by decide⟩, ⟨103, by decide⟩, ⟨104, by decide⟩, ⟨105, by decide⟩, ⟨106, by decide⟩, ⟨107, by decide⟩, ⟨108, by decide⟩, ⟨109, by decide⟩, ⟨110, by decide⟩, ⟨111, by decide⟩, ⟨112, by decide⟩, ⟨113, by decide⟩, ⟨114, by decide⟩, ⟨115, by decide⟩, ⟨116, by decide⟩, ⟨117, by decide⟩, ⟨118, by decide⟩, ⟨119, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩, ⟨16, by decide⟩, ⟨17, by decide⟩, ⟨18, by decide⟩, ⟨19, by decide⟩, ⟨20, by decide⟩, ⟨21, by decide⟩, ⟨22, by decide⟩, ⟨23, by decide⟩, ⟨24, by decide⟩, ⟨25, by decide⟩, ⟨26, by decide⟩, ⟨27, by decide⟩, ⟨28, by decide⟩, ⟨29, by decide⟩, ⟨30, by decide⟩, ⟨31, by decide⟩, ⟨32, by decide⟩, ⟨33, by decide⟩, ⟨34, by decide⟩, ⟨35, by decide⟩, ⟨36, by decide⟩, ⟨37, by decide⟩, ⟨38, by decide⟩, ⟨39, by decide⟩, ⟨40, by decide⟩, ⟨41, by decide⟩, ⟨42, by decide⟩, ⟨43, by decide⟩, ⟨44, by decide⟩, ⟨45, by decide⟩, ⟨46, by decide⟩, ⟨47, by decide⟩, ⟨48, by decide⟩, ⟨49, by decide⟩, ⟨50, by decide⟩, ⟨51, by decide⟩, ⟨52, by decide⟩, ⟨53, by decide⟩, ⟨54, by decide⟩, ⟨55, by decide⟩, ⟨56, by decide⟩, ⟨57, by decide⟩, ⟨58, by decide⟩, ⟨59, by decide⟩
]
lemma neg_arr_size : neg_arr.size = 120 := rfl
def gneg (i : Fin 120) : Fin 120 := neg_arr[i.val]'(by rw [neg_arr_size]; exact i.isLt)

def sortedIdx_arr : Array (Fin 120) := #[
  ⟨119, by decide⟩, ⟨104, by decide⟩, ⟨103, by decide⟩, ⟨102, by decide⟩, ⟨101, by decide⟩, ⟨105, by decide⟩, ⟨106, by decide⟩, ⟨94, by decide⟩, ⟨93, by decide⟩, ⟨96, by decide⟩, ⟨95, by decide⟩, ⟨98, by decide⟩, ⟨97, by decide⟩, ⟨100, by decide⟩, ⟨99, by decide⟩, ⟨87, by decide⟩, ⟨88, by decide⟩, ⟨92, by decide⟩, ⟨91, by decide⟩, ⟨90, by decide⟩, ⟨89, by decide⟩, ⟨117, by decide⟩, ⟨118, by decide⟩, ⟨110, by decide⟩, ⟨109, by decide⟩, ⟨113, by decide⟩, ⟨114, by decide⟩, ⟨111, by decide⟩, ⟨112, by decide⟩, ⟨116, by decide⟩, ⟨115, by decide⟩, ⟨107, by decide⟩, ⟨108, by decide⟩, ⟨17, by decide⟩, ⟨18, by decide⟩, ⟨15, by decide⟩, ⟨16, by decide⟩, ⟨19, by decide⟩, ⟨20, by decide⟩, ⟨21, by decide⟩, ⟨22, by decide⟩, ⟨25, by decide⟩, ⟨26, by decide⟩, ⟨23, by decide⟩, ⟨24, by decide⟩, ⟨74, by decide⟩, ⟨68, by decide⟩, ⟨69, by decide⟩, ⟨66, by decide⟩, ⟨67, by decide⟩, ⟨71, by decide⟩, ⟨70, by decide⟩, ⟨73, by decide⟩, ⟨72, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨61, by decide⟩, ⟨60, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨65, by decide⟩, ⟨64, by decide⟩, ⟨63, by decide⟩, ⟨62, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨7, by decide⟩, ⟨6, by decide⟩, ⟨9, by decide⟩, ⟨8, by decide⟩, ⟨14, by decide⟩, ⟨84, by decide⟩, ⟨83, by decide⟩, ⟨86, by decide⟩, ⟨85, by decide⟩, ⟨82, by decide⟩, ⟨81, by decide⟩, ⟨80, by decide⟩, ⟨79, by decide⟩, ⟨76, by decide⟩, ⟨75, by decide⟩, ⟨78, by decide⟩, ⟨77, by decide⟩, ⟨48, by decide⟩, ⟨47, by decide⟩, ⟨55, by decide⟩, ⟨56, by decide⟩, ⟨52, by decide⟩, ⟨51, by decide⟩, ⟨54, by decide⟩, ⟨53, by decide⟩, ⟨49, by decide⟩, ⟨50, by decide⟩, ⟨58, by decide⟩, ⟨57, by decide⟩, ⟨29, by decide⟩, ⟨30, by decide⟩, ⟨31, by decide⟩, ⟨32, by decide⟩, ⟨28, by decide⟩, ⟨27, by decide⟩, ⟨39, by decide⟩, ⟨40, by decide⟩, ⟨37, by decide⟩, ⟨38, by decide⟩, ⟨35, by decide⟩, ⟨36, by decide⟩, ⟨33, by decide⟩, ⟨34, by decide⟩, ⟨46, by decide⟩, ⟨45, by decide⟩, ⟨41, by decide⟩, ⟨42, by decide⟩, ⟨43, by decide⟩, ⟨44, by decide⟩, ⟨59, by decide⟩
]
lemma sortedIdx_arr_size : sortedIdx_arr.size = 120 := rfl
def sortedIdx (i : Fin 120) : Fin 120 := sortedIdx_arr[i.val]'(by rw [sortedIdx_arr_size]; exact i.isLt)

def invSortedIdx_arr : Array (Fin 120) := #[
  ⟨60, by decide⟩, ⟨61, by decide⟩, ⟨54, by decide⟩, ⟨55, by decide⟩, ⟨56, by decide⟩, ⟨57, by decide⟩, ⟨71, by decide⟩, ⟨70, by decide⟩, ⟨73, by decide⟩, ⟨72, by decide⟩, ⟨68, by decide⟩, ⟨69, by decide⟩, ⟨66, by decide⟩, ⟨67, by decide⟩, ⟨74, by decide⟩, ⟨35, by decide⟩, ⟨36, by decide⟩, ⟨33, by decide⟩, ⟨34, by decide⟩, ⟨37, by decide⟩, ⟨38, by decide⟩, ⟨39, by decide⟩, ⟨40, by decide⟩, ⟨43, by decide⟩, ⟨44, by decide⟩, ⟨41, by decide⟩, ⟨42, by decide⟩, ⟨104, by decide⟩, ⟨103, by decide⟩, ⟨99, by decide⟩, ⟨100, by decide⟩, ⟨101, by decide⟩, ⟨102, by decide⟩, ⟨111, by decide⟩, ⟨112, by decide⟩, ⟨109, by decide⟩, ⟨110, by decide⟩, ⟨107, by decide⟩, ⟨108, by decide⟩, ⟨105, by decide⟩, ⟨106, by decide⟩, ⟨115, by decide⟩, ⟨116, by decide⟩, ⟨117, by decide⟩, ⟨118, by decide⟩, ⟨114, by decide⟩, ⟨113, by decide⟩, ⟨88, by decide⟩, ⟨87, by decide⟩, ⟨95, by decide⟩, ⟨96, by decide⟩, ⟨92, by decide⟩, ⟨91, by decide⟩, ⟨94, by decide⟩, ⟨93, by decide⟩, ⟨89, by decide⟩, ⟨90, by decide⟩, ⟨98, by decide⟩, ⟨97, by decide⟩, ⟨119, by decide⟩, ⟨59, by decide⟩, ⟨58, by decide⟩, ⟨65, by decide⟩, ⟨64, by decide⟩, ⟨63, by decide⟩, ⟨62, by decide⟩, ⟨48, by decide⟩, ⟨49, by decide⟩, ⟨46, by decide⟩, ⟨47, by decide⟩, ⟨51, by decide⟩, ⟨50, by decide⟩, ⟨53, by decide⟩, ⟨52, by decide⟩, ⟨45, by decide⟩, ⟨84, by decide⟩, ⟨83, by decide⟩, ⟨86, by decide⟩, ⟨85, by decide⟩, ⟨82, by decide⟩, ⟨81, by decide⟩, ⟨80, by decide⟩, ⟨79, by decide⟩, ⟨76, by decide⟩, ⟨75, by decide⟩, ⟨78, by decide⟩, ⟨77, by decide⟩, ⟨15, by decide⟩, ⟨16, by decide⟩, ⟨20, by decide⟩, ⟨19, by decide⟩, ⟨18, by decide⟩, ⟨17, by decide⟩, ⟨8, by decide⟩, ⟨7, by decide⟩, ⟨10, by decide⟩, ⟨9, by decide⟩, ⟨12, by decide⟩, ⟨11, by decide⟩, ⟨14, by decide⟩, ⟨13, by decide⟩, ⟨4, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨31, by decide⟩, ⟨32, by decide⟩, ⟨24, by decide⟩, ⟨23, by decide⟩, ⟨27, by decide⟩, ⟨28, by decide⟩, ⟨25, by decide⟩, ⟨26, by decide⟩, ⟨30, by decide⟩, ⟨29, by decide⟩, ⟨21, by decide⟩, ⟨22, by decide⟩, ⟨0, by decide⟩
]
lemma invSortedIdx_arr_size : invSortedIdx_arr.size = 120 := rfl
def invSortedIdx (i : Fin 120) : Fin 120 := invSortedIdx_arr[i.val]'(by rw [invSortedIdx_arr_size]; exact i.isLt)

def bfsWord_arr : Array (List Bool) := #[
  [false, false, true, false, true, false, false, true, false],
  [false, true, false, true, false, false, true, false, false],
  [true, false, false, true, false, true],
  [true],
  [true, false, true, false, false, true, false, true, false, false, true],
  [true, false, true, false, false, true, false, true, false],
  [false, false, true, false],
  [true, false, true, false, false, true, false, true, false, false, true, false, false],
  [false, false, true, false, false, true, false, true, false],
  [true, true, false, true, false, false, true, false, true, false, false, true, false],
  [true, false, true, false, false, true, false, true, false, false, true, false],
  [false, true, false, false, true, false, true, false, false],
  [true, true, false, true, false, false],
  [false, true, false, true, false, false, true, false, true],
  [true, true, true, false, true, false, false, true],
  [true, true, true, false, false, true, false],
  [true, true, false, true],
  [true, false, true, false, true],
  [true, true, false, false, true],
  [true, true, false, true, false, false, true],
  [false, false, true, false, false],
  [true, true, false, true, false],
  [true, true, true, false, true, false, false],
  [true, true, true, false],
  [true, true, false, true, false, true, false],
  [true, true, true, false, false],
  [true, true, false, false, true, false, true],
  [false, false, true, false, true, false],
  [true, false, true, false, true, false, false, true, false, false],
  [true, true, false, false],
  [false, true, false, true, false, false, true],
  [true, false, true, false, false, true, false],
  [false, true, false, true, false, false, true, false],
  [true, true, true, false, true],
  [false, false, true, false, false, true, false, true],
  [false, true, false, true, false, false],
  [true, false, false, true, false, true, false, false],
  [false, true, false, false, true, false, true],
  [false, false, true, false, true, false, true],
  [true, false, false, true, false, true, false],
  [true, false, false, true],
  [false, false, true, false, false, true, false, true, false, true],
  [false, false, true, false, true, false, false, true],
  [true, false, true, false, false, true, false, false],
  [false],
  [false, true, false, false, true, false, true, false],
  [true, false, true, false, true, false, false],
  [false, true, false, false, true, false, true, false, false, true, false, false],
  [false, true, false, true, false, true],
  [true, true, true, false, false, true, false, true, false, false, true],
  [true, true, true, false, true, false],
  [true, true, true, false, true, false, false, true, false, true, false, false],
  [true, true, false, true, false, false, true, false],
  [false, false, true, false, true, false, false],
  [true, true, false, true, false, false, true, false, true, false, false, true],
  [true, false, true, false, true, false],
  [true, false, true, false, false, true, false, true],
  [true, true, false, true, false, true],
  [true, true, true, false, false, true, false, true, false, false, true, false],
  [],
  [true, true, false, false, true, false, true, false, false, true, false],
  [false, true, false, false, true, false, true, false, true],
  [true, true, true, false, false, true, false, true],
  [true, true, true],
  [true, true, true, false, true, false, false, true, false, true, false, false, true],
  [true, true, true, false, true, false, false, true, false, true, false],
  [true, true, false, false, true, false],
  [true, false, false, true, false, true, false, false, true, false, true],
  [true, false, true, false, true, false, false, true, false],
  [false, true, false, false, true, false, true, false, false, true, false],
  [false, true, false, false, true, false, true, false, false, true, false, true],
  [true, true, false, true, false, false, true, false, true, false, false],
  [false, true, false, false],
  [true, false, false, true, false, true, false, false, true, false, false],
  [true, false, true, false, false, true],
  [true, false, false, true, false],
  [false, true],
  [true, true, true, false, true, false, true],
  [false, false, true],
  [false, true, false, false, true],
  [true, true, false, false, true, false, false],
  [false, true, false],
  [true, false, true, false, false],
  [true, false],
  [false, true, false, true, false],
  [true, false, false],
  [false, false, true, false, true],
  [true, true, false, false, true, false, true, false],
  [false, false, true, false, false, true, false, true, false, false],
  [false, false],
  [true, true, false, true, false, true, false, false, true],
  [true, true, true, false, true, false, false, true, false],
  [true, true, false, true, false, true, false, false, true, false],
  [true, false, true],
  [true, false, true, false, true, false, false, true],
  [true, true, false, true, false, true, false, false],
  [true, true, true, false, false, true, false, true, false, false],
  [true, true, false, true, false, false, true, false, true],
  [false, true, false, false, true, false, false],
  [true, true, true, false, false, true, false, true, false],
  [true, true, true, false, false, true],
  [false, false, true, false, true, false, false, true, false, false],
  [true, true, false, false, true, false, true, false, false, true],
  [true, false, false, true, false, true, false, true],
  [true, true, false],
  [true, true, false, true, false, false, true, false, true, false],
  [false, false, true, false, false, true, false],
  [false, false, true, false, true, false, false, true, false, true],
  [true, false, false, true, false, false],
  [true, false, false, true, false, true, false, false, true],
  [true, false, true, false],
  [true, false, true, false, false, true, false, true, false, false],
  [false, true, false, false, true, false],
  [true, true, false, false, true, false, true, false, false],
  [false, true, false, false, true, false, true, false, false, true],
  [false, false, true, false, false, true],
  [true, true, true, false, true, false, false, true, false, true],
  [false, true, false, true],
  [true, false, false, true, false, true, false, false, true, false],
  [true, true]
]
lemma bfsWord_arr_size : bfsWord_arr.size = 120 := rfl
def bfsWord (i : Fin 120) : List Bool := bfsWord_arr[i.val]'(by rw [bfsWord_arr_size]; exact i.isLt)

/-- Exact group multiplication on `Fin 120` via BFS word folding (O(120) kernel checks!). -/
def gmul (a b : Fin 120) : Fin 120 :=
  (bfsWord a).foldr (fun bit acc => if bit then perm2 acc else perm1 acc) b

noncomputable def evalWordC (w : List Bool) : C4 :=
  w.foldr (fun bit acc => qmulC (G120_C (if bit then gen2 else gen1)) acc) (G120_C idx_1)

lemma G120_norm2Raw (i : Fin 120) : (G120_Z5 i).norm2Raw = ⟨16, 0⟩ := by
  revert i; decide

lemma G120_qnorm2C (i : Fin 120) : qnorm2C (G120_C i) = 1 :=
  Q4Z5.qnorm2C_of_norm2Raw (G120_Z5 i) (G120_norm2Raw i)

lemma V60_qnorm2C (i : Fin 60) : qnorm2C (V60_C i) = 1 := by
  have h := G120_qnorm2C ⟨i.val, by omega⟩
  simpa [G120_C, G120_Z5, V60_C, i.isLt] using h

private lemma sortedIdx_inv (i : Fin 120) : sortedIdx (invSortedIdx i) = i := by
  revert i; decide

private lemma sorted_keys_step (i : Fin 119) :
    (G120_Z5 (sortedIdx ⟨i.val, by omega⟩)).key <
      (G120_Z5 (sortedIdx ⟨i.val + 1, by omega⟩)).key := by
  revert i; decide

private lemma sorted_keys_strictMono :
    StrictMono (fun i : Fin 120 => (G120_Z5 (sortedIdx i)).key) := by
  intro a b hab
  have h : ∀ d : ℕ, ∀ x y : Fin 120, x.val + d = y.val → 0 < d →
      (G120_Z5 (sortedIdx x)).key < (G120_Z5 (sortedIdx y)).key := by
    intro d
    induction d with
    | zero => intro _ _ _ h0; omega
    | succ d ih =>
      intro x y hxy _
      cases d with
      | zero =>
        have hstep := sorted_keys_step ⟨x.val, by omega⟩
        have hy : (⟨x.val + 1, by omega⟩ : Fin 120) = y := Fin.ext (by omega)
        have hx : (⟨x.val, by omega⟩ : Fin 120) = x := Fin.ext rfl
        rw [hx, hy] at hstep
        exact hstep
      | succ d' =>
        have hmid : (x.val + (d' + 1)) < 120 := by omega
        have h1 := ih x ⟨x.val + (d' + 1), hmid⟩ rfl (by omega)
        have hstep := sorted_keys_step ⟨x.val + (d' + 1), by omega⟩
        have hy : (⟨x.val + (d' + 1) + 1, by omega⟩ : Fin 120) = y := Fin.ext (by omega)
        rw [hy] at hstep
        exact lt_trans h1 hstep
  exact h (b.val - a.val) a b (by omega) (by omega)

lemma G120_Z5_injective : Function.Injective G120_Z5 := by
  intro i j hij
  have hkey : (G120_Z5 (sortedIdx (invSortedIdx i))).key =
      (G120_Z5 (sortedIdx (invSortedIdx j))).key := by
    rw [sortedIdx_inv, sortedIdx_inv, hij]
  have hinv := sorted_keys_strictMono.injective hkey
  have := congrArg sortedIdx hinv
  rwa [sortedIdx_inv, sortedIdx_inv] at this

lemma G120_C_injective : Function.Injective G120_C :=
  Q4Z5.toC4_injective.comp G120_Z5_injective

private lemma G120_Z5_idx_1 : G120_Z5 idx_1 = ⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩ := by decide
private lemma G120_Z5_idx_neg1 : G120_Z5 idx_neg1 = ⟨⟨-4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩ := by decide
private lemma G120_Z5_idx_i : G120_Z5 idx_i = ⟨⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩ := by decide
private lemma G120_Z5_idx_j : G120_Z5 idx_j = ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩⟩ := by decide
private lemma G120_Z5_idx_k : G120_Z5 idx_k = ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩⟩ := by decide

lemma G120_C_idx_1 : G120_C idx_1 = fun i => if i = 0 then 1 else 0 := by
  ext i; unfold G120_C; rw [G120_Z5_idx_1]
  fin_cases i <;> simp [Q4Z5.toC4_eq, Q4Z5.coord, Z5.toC, Z5.toR]

lemma G120_C_idx_neg1 : G120_C idx_neg1 = fun i => if i = 0 then -1 else 0 := by
  ext i; unfold G120_C; rw [G120_Z5_idx_neg1]
  fin_cases i <;> simp [Q4Z5.toC4_eq, Q4Z5.coord, Z5.toC, Z5.toR]

lemma G120_C_idx_i : G120_C idx_i = fun i => if i = 1 then 1 else 0 := by
  ext i; unfold G120_C; rw [G120_Z5_idx_i]
  fin_cases i <;> simp [Q4Z5.toC4_eq, Q4Z5.coord, Z5.toC, Z5.toR]

lemma G120_C_idx_j : G120_C idx_j = fun i => if i = 2 then 1 else 0 := by
  ext i; unfold G120_C; rw [G120_Z5_idx_j]
  fin_cases i <;> simp [Q4Z5.toC4_eq, Q4Z5.coord, Z5.toC, Z5.toR]

lemma G120_C_idx_k : G120_C idx_k = fun i => if i = 3 then 1 else 0 := by
  ext i; unfold G120_C; rw [G120_Z5_idx_k]
  fin_cases i <;> simp [Q4Z5.toC4_eq, Q4Z5.coord, Z5.toC, Z5.toR]

lemma qmulC_idx_1_left (x : C4) : qmulC (G120_C idx_1) x = x := by
  rw [G120_C_idx_1]; ext i; fin_cases i <;> simp [qmulC]

lemma qmulC_idx_1_right (x : C4) : qmulC x (G120_C idx_1) = x := by
  rw [G120_C_idx_1]; ext i; fin_cases i <;> simp [qmulC]

private lemma perm1_div4 (i : Fin 120) :
    (Q4Z5.qmulRaw (G120_Z5 gen1) (G120_Z5 i)).isDiv4 = true := by revert i; decide

private lemma perm1_eq_Z5 (i : Fin 120) :
    G120_Z5 (perm1 i) = Q4Z5.qmul4 (G120_Z5 gen1) (G120_Z5 i) := by revert i; decide

private lemma perm2_div4 (i : Fin 120) :
    (Q4Z5.qmulRaw (G120_Z5 gen2) (G120_Z5 i)).isDiv4 = true := by revert i; decide

private lemma perm2_eq_Z5 (i : Fin 120) :
    G120_Z5 (perm2 i) = Q4Z5.qmul4 (G120_Z5 gen2) (G120_Z5 i) := by revert i; decide

lemma G120_C_perm1 (i : Fin 120) : G120_C (perm1 i) = qmulC (G120_C gen1) (G120_C i) := by
  unfold G120_C
  rw [perm1_eq_Z5 i, Q4Z5.toC4_qmul4 _ _ (perm1_div4 i)]

lemma G120_C_perm2 (i : Fin 120) : G120_C (perm2 i) = qmulC (G120_C gen2) (G120_C i) := by
  unfold G120_C
  rw [perm2_eq_Z5 i, Q4Z5.toC4_qmul4 _ _ (perm2_div4 i)]

private lemma foldr_word_C (w : List Bool) (b : Fin 120) :
    G120_C (w.foldr (fun bit acc => if bit then perm2 acc else perm1 acc) b) =
      qmulC (evalWordC w) (G120_C b) := by
  induction w with
  | nil => simp [evalWordC, qmulC_idx_1_left]
  | cons bit tl ih =>
    cases bit
    · simp only [List.foldr_cons, evalWordC, Bool.false_eq_true, ↓reduceIte] at ih ⊢
      rw [G120_C_perm1, ih, qmulC_assoc]
    · simp only [List.foldr_cons, evalWordC, ↓reduceIte] at ih ⊢
      rw [G120_C_perm2, ih, qmulC_assoc]

private lemma bfsWord_eq_self (a : Fin 120) :
    (bfsWord a).foldr (fun bit acc => if bit then perm2 acc else perm1 acc) idx_1 = a := by
  revert a; decide

lemma G120_C_gmul (a b : Fin 120) : G120_C (gmul a b) = qmulC (G120_C a) (G120_C b) := by
  unfold gmul
  rw [foldr_word_C]
  have ha : evalWordC (bfsWord a) = G120_C a := by
    have h1 := foldr_word_C (bfsWord a) idx_1
    rw [bfsWord_eq_self a, qmulC_idx_1_right] at h1
    exact h1.symm
  rw [ha]

lemma G120_C_gconj (a : Fin 120) : G120_C (gconj a) = qconjC (G120_C a) := by
  have h : G120_Z5 (gconj a) = (G120_Z5 a).qconj := by revert a; decide
  unfold G120_C; rw [h, Q4Z5.toC4_qconj]

lemma G120_C_gneg (a : Fin 120) : G120_C (gneg a) = qnegC (G120_C a) := by
  have h : G120_Z5 (gneg a) = (G120_Z5 a).qneg := by revert a; decide
  unfold G120_C; rw [h, Q4Z5.toC4_qneg]

lemma gmul_assoc (a b c : Fin 120) : gmul (gmul a b) c = gmul a (gmul b c) :=
  G120_C_injective (by simp [G120_C_gmul, qmulC_assoc])

lemma gmul_idx_1_left (a : Fin 120) : gmul idx_1 a = a :=
  G120_C_injective (by simp [G120_C_gmul, qmulC_idx_1_left])

lemma gmul_idx_1_right (a : Fin 120) : gmul a idx_1 = a :=
  G120_C_injective (by simp [G120_C_gmul, qmulC_idx_1_right])

lemma gmul_gconj_left (a : Fin 120) : gmul (gconj a) a = idx_1 :=
  G120_C_injective (by
    rw [G120_C_gmul, G120_C_gconj]
    have h := qmulC_qconj_left (G120_C a) (G120_qnorm2C a) (G120_C idx_1)
    simpa [qmulC_idx_1_right] using h)

lemma gmul_gconj_right (a : Fin 120) : gmul a (gconj a) = idx_1 :=
  G120_C_injective (by
    rw [G120_C_gmul, G120_C_gconj]
    have h := qmulC_qconj_right (G120_C a) (G120_qnorm2C a) (G120_C idx_1)
    simpa [qmulC_idx_1_left] using h)

lemma gconj_gconj (a : Fin 120) : gconj (gconj a) = a :=
  G120_C_injective (by simp [G120_C_gconj, qconjC_qconj])

lemma gconj_gmul (a b : Fin 120) : gconj (gmul a b) = gmul (gconj b) (gconj a) :=
  G120_C_injective (by simp [G120_C_gconj, G120_C_gmul, qconjC_qmul])

lemma gmul_left_bijective (a : Fin 120) : Function.Bijective (gmul a) := by
  refine ⟨fun x y h => ?_, fun y => ⟨gmul (gconj a) y, by rw [← gmul_assoc, gmul_gconj_right, gmul_idx_1_left]⟩⟩
  have := congrArg (gmul (gconj a)) h
  simpa [← gmul_assoc, gmul_gconj_left, gmul_idx_1_left] using this

lemma gmul_right_bijective (a : Fin 120) : Function.Bijective (fun x => gmul x a) := by
  refine ⟨fun x y h => ?_, fun y => ⟨gmul y (gconj a), by dsimp only; rw [gmul_assoc, gmul_gconj_left, gmul_idx_1_right]⟩⟩
  have := congrArg (fun z => gmul z (gconj a)) h
  dsimp only at this
  simpa [gmul_assoc, gmul_gconj_right, gmul_idx_1_right] using this

lemma gconj_bijective : Function.Bijective gconj :=
  ⟨fun x y h => by simpa [gconj_gconj] using congrArg gconj h,
   fun y => ⟨gconj y, gconj_gconj y⟩⟩

lemma gneg_bijective : Function.Bijective gneg := by
  have h : ∀ a : Fin 120, gneg (gneg a) = a := by decide
  exact ⟨fun x y hxy => by simpa [h] using congrArg gneg hxy, fun y => ⟨gneg y, h y⟩⟩

/-! ### 6. The 15 `H₃` roots `R15` and mirror/sign-flip witnesses in `2I × 2I` -/

def R15_idx_arr : Array (Fin 60) := #[
  ⟨1, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩, ⟨16, by decide⟩, ⟨25, by decide⟩, ⟨26, by decide⟩, ⟨33, by decide⟩, ⟨34, by decide⟩, ⟨39, by decide⟩, ⟨40, by decide⟩, ⟨47, by decide⟩, ⟨48, by decide⟩, ⟨57, by decide⟩, ⟨58, by decide⟩, ⟨59, by decide⟩
]
lemma R15_idx_arr_size : R15_idx_arr.size = 15 := rfl
def R15_idx (i : Fin 15) : Fin 60 := R15_idx_arr[i.val]'(by rw [R15_idx_arr_size]; exact i.isLt)

def R15_to_e3_arr : Array (Fin 120 × Fin 120) := #[
  (⟨0, by decide⟩, ⟨0, by decide⟩), (⟨29, by decide⟩, ⟨43, by decide⟩), (⟨9, by decide⟩, ⟨68, by decide⟩), (⟨6, by decide⟩, ⟨67, by decide⟩), (⟨7, by decide⟩, ⟨66, by decide⟩), (⟨8, by decide⟩, ⟨69, by decide⟩), (⟨5, by decide⟩, ⟨64, by decide⟩), (⟨2, by decide⟩, ⟨63, by decide⟩), (⟨3, by decide⟩, ⟨62, by decide⟩), (⟨4, by decide⟩, ⟨65, by decide⟩), (⟨10, by decide⟩, ⟨71, by decide⟩), (⟨13, by decide⟩, ⟨72, by decide⟩), (⟨12, by decide⟩, ⟨73, by decide⟩), (⟨11, by decide⟩, ⟨70, by decide⟩), (⟨30, by decide⟩, ⟨44, by decide⟩)
]
lemma R15_to_e3_arr_size : R15_to_e3_arr.size = 15 := rfl
def R15_to_e3 (i : Fin 15) : Fin 120 × Fin 120 := R15_to_e3_arr[i.val]'(by rw [R15_to_e3_arr_size]; exact i.isLt)

/-- The 8 diagonal sign flips `(±x₁, ±x₂, ±x₃, 0)` realized inside `2I × 2I`. -/
def signFlip_pair (s1 s2 s3 : Bool) : Fin 120 × Fin 120 :=
  match s1, s2, s3 with
  | false, false, false => (⟨59, by decide⟩, ⟨59, by decide⟩)
  | false, false, true => (⟨14, by decide⟩, ⟨14, by decide⟩)
  | false, true, false => (⟨1, by decide⟩, ⟨1, by decide⟩)
  | false, true, true => (⟨0, by decide⟩, ⟨0, by decide⟩)
  | true, false, false => (⟨0, by decide⟩, ⟨60, by decide⟩)
  | true, false, true => (⟨1, by decide⟩, ⟨61, by decide⟩)
  | true, true, false => (⟨14, by decide⟩, ⟨74, by decide⟩)
  | true, true, true => (⟨59, by decide⟩, ⟨119, by decide⟩)

lemma R15_coord3_zero (i : Fin 15) : (V60_Z5 (R15_idx i)).c3 = 0 := by revert i; decide

lemma R15_C_coord3_zero (i : Fin 15) : V60_C (R15_idx i) 3 = 0 := by
  have h := R15_coord3_zero i
  simp [V60_C, Q4Z5.toC4_eq, Q4Z5.coord, h, Z5.toC_zero]

lemma V60_pairwise_noncollinear :
    ∀ i j : Fin 60, i ≠ j →
      ¬ (∃ c : ℂ, ∀ k : Fin 4, V60_C i k = c * V60_C j k) := by
  intro i j hij ⟨c, hc⟩
  have hnorm : qnorm2C (V60_C i) = c ^ 2 * qnorm2C (V60_C j) := by
    unfold qnorm2C qdotC
    rw [hc 0, hc 1, hc 2, hc 3]; ring
  rw [V60_qnorm2C i, V60_qnorm2C j, mul_one] at hnorm
  have hc1 : c = 1 ∨ c = -1 := by
    have : (c - 1) * (c + 1) = 0 := by linear_combination -hnorm
    rcases mul_eq_zero.mp this with h1 | h2
    · left; linear_combination h1
    · right; linear_combination h2
  rcases hc1 with rfl | rfl
  · have hEq : V60_C i = V60_C j := by ext k; simpa using hc k
    have hZ := Q4Z5.toC4_injective hEq
    have hG : G120_Z5 ⟨i.val, by omega⟩ = G120_Z5 ⟨j.val, by omega⟩ := by
      simpa [G120_C, G120_Z5, V60_C, i.isLt, j.isLt] using hZ
    have := G120_Z5_injective hG
    exact hij (Fin.ext (by simpa using congrArg Fin.val this))
  · have hEq : V60_C i = qnegC (V60_C j) := by ext k; simpa [qnegC] using hc k
    have hZ : V60_Z5 i = (V60_Z5 j).qneg := by
      apply Q4Z5.toC4_injective
      rw [Q4Z5.toC4_qneg]
      exact hEq
    have hG : G120_Z5 ⟨i.val, by omega⟩ = G120_Z5 ⟨j.val + 60, by omega⟩ := by
      have hj60 : ¬ j.val + 60 < 60 := by omega
      simp [G120_Z5, i.isLt, hj60, hZ]
    have := G120_Z5_injective hG
    have hval := congrArg Fin.val this
    dsimp at hval
    omega

end Icosic3000
