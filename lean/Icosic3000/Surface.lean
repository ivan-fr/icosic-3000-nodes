import Icosic3000.Q5
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Fin

/-!
# The `H₄`-Symmetric Icosic Surface `S₂₀ = 0 ⊂ ℙ³(ℂ)`

This module defines the homogeneous degree-20 surface
`S20(x) = P20(x) - (2428637/168000) * P12(x) * I2(x)^4 + (1381956502201/51200000000) * I2(x)^10`
and establishes:
1. Homogeneity (`S20_homog`, `S20_d_homog`, `S20_dd_homog`) and Euler's identity for `S20_dd`.
2. Analytic partial derivatives (`HasDerivAt`) for all 4 first partials and all 16 second partials.
3. Exact `2I × 2I`-invariance of `I2, P12, P20, P30, S20`, `∇S20`, and `Hess S20`,
   plus reflection invariance for `H₄` mirrors `r_w(x) = x - 2(w · x) w`.
4. Projective space `Proj3`, singular locus `IsProjSingular`, chart-independent ordinary double
   point predicate `IsA1Node`, and real conical signature-(2,1) predicate `IsRealConicalA1Node`,
   all proved invariant under `2I × 2I` and projective scaling.
-/

namespace Icosic3000

open Complex Matrix BigOperators

/-! ### 1. Basic `H₄`-invariant polynomials and the icosic surface `S₂₀` -/

noncomputable def c1_val : ℂ := (2428637 : ℂ) / 168000
noncomputable def c2_val : ℂ := (1381956502201 : ℂ) / 51200000000

def I2 (x : C4) : ℂ := qnorm2C x

noncomputable def Pk (k : ℕ) (x : C4) : ℂ :=
  ∑ i : Fin 60, (qdotC (V60_C i) x) ^ k

noncomputable def P12 (x : C4) : ℂ := Pk 12 x
noncomputable def P20 (x : C4) : ℂ := Pk 20 x
noncomputable def P30 (x : C4) : ℂ := Pk 30 x

noncomputable def S20 (x : C4) : ℂ :=
  P20 x - c1_val * P12 x * (I2 x) ^ 4 + c2_val * (I2 x) ^ 10

/-! ### 2. First and second partial derivatives -/

def I2_d (j : Fin 4) (x : C4) : ℂ := 2 * x j

noncomputable def Pk_d (k : ℕ) (j : Fin 4) (x : C4) : ℂ :=
  (k : ℂ) * ∑ i : Fin 60, (qdotC (V60_C i) x) ^ (k - 1) * V60_C i j

noncomputable def P12_d (j : Fin 4) (x : C4) : ℂ := Pk_d 12 j x
noncomputable def P20_d (j : Fin 4) (x : C4) : ℂ := Pk_d 20 j x
noncomputable def P30_d (j : Fin 4) (x : C4) : ℂ := Pk_d 30 j x

noncomputable def Pk_dd (k : ℕ) (j l : Fin 4) (x : C4) : ℂ :=
  ((k * (k - 1) : ℕ) : ℂ) * ∑ i : Fin 60, (qdotC (V60_C i) x) ^ (k - 2) * V60_C i j * V60_C i l

noncomputable def P12_dd (j l : Fin 4) (x : C4) : ℂ := Pk_dd 12 j l x
noncomputable def P20_dd (j l : Fin 4) (x : C4) : ℂ := Pk_dd 20 j l x

noncomputable def S20_d (j : Fin 4) (x : C4) : ℂ :=
  P20_d j x
    - c1_val * (P12_d j x * (I2 x) ^ 4 + 8 * P12 x * x j * (I2 x) ^ 3)
    + c2_val * 20 * x j * (I2 x) ^ 9

noncomputable def S20_dd (j l : Fin 4) (x : C4) : ℂ :=
  let δ : ℂ := if j = l then 1 else 0
  P20_dd j l x
    - c1_val * (P12_dd j l x * (I2 x) ^ 4
      + 8 * P12_d j x * x l * (I2 x) ^ 3
      + 8 * P12_d l x * x j * (I2 x) ^ 3
      + P12 x * (8 * δ * (I2 x) ^ 3 + 48 * x j * x l * (I2 x) ^ 2))
    + c2_val * (20 * δ * (I2 x) ^ 9 + 360 * x j * x l * (I2 x) ^ 8)

lemma S20_dd_symm (j l : Fin 4) (x : C4) : S20_dd j l x = S20_dd l j x := by
  unfold S20_dd P20_dd P12_dd Pk_dd
  have hδ : (if j = l then (1 : ℂ) else 0) = (if l = j then 1 else 0) := by
    by_cases h : j = l <;> simp [h, eq_comm]
  have hsum : ∀ k, (∑ i : Fin 60, (qdotC (V60_C i) x) ^ (k - 2) * V60_C i j * V60_C i l) =
      (∑ i : Fin 60, (qdotC (V60_C i) x) ^ (k - 2) * V60_C i l * V60_C i j) := fun k =>
    Finset.sum_congr rfl fun i _ => by ring
  rw [hδ, hsum 20, hsum 12]
  ring

/-! ### 3. Homogeneity and Euler's identity -/

lemma qdotC_smul_right (a : C4) (c : ℂ) (x : C4) :
    qdotC a (fun i => c * x i) = c * qdotC a x := by
  unfold qdotC; ring

lemma I2_homog (c : ℂ) (x : C4) : I2 (fun i => c * x i) = c ^ 2 * I2 x := by
  unfold I2 qnorm2C qdotC; ring

lemma Pk_homog (k : ℕ) (c : ℂ) (x : C4) : Pk k (fun i => c * x i) = c ^ k * Pk k x := by
  unfold Pk
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [qdotC_smul_right, mul_pow]

lemma P12_homog (c : ℂ) (x : C4) : P12 (fun i => c * x i) = c ^ 12 * P12 x := Pk_homog 12 c x
lemma P20_homog (c : ℂ) (x : C4) : P20 (fun i => c * x i) = c ^ 20 * P20 x := Pk_homog 20 c x
lemma P30_homog (c : ℂ) (x : C4) : P30 (fun i => c * x i) = c ^ 30 * P30 x := Pk_homog 30 c x

theorem S20_homog (c : ℂ) (x : C4) : S20 (fun i => c * x i) = c ^ 20 * S20 x := by
  unfold S20
  rw [P20_homog, P12_homog, I2_homog]
  ring

lemma Pk_d_homog (k : ℕ) (hk : 1 ≤ k) (j : Fin 4) (c : ℂ) (x : C4) :
    Pk_d k j (fun i => c * x i) = c ^ (k - 1) * Pk_d k j x := by
  unfold Pk_d
  have hsum : (∑ i : Fin 60, (qdotC (V60_C i) (fun m => c * x m)) ^ (k - 1) * V60_C i j) =
      ∑ i : Fin 60, c ^ (k - 1) * ((qdotC (V60_C i) x) ^ (k - 1) * V60_C i j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [qdotC_smul_right, mul_pow]; ring
  rw [hsum, ← Finset.mul_sum]; ring

lemma S20_d_homog (j : Fin 4) (c : ℂ) (x : C4) :
    S20_d j (fun i => c * x i) = c ^ 19 * S20_d j x := by
  unfold S20_d P20_d P12_d
  rw [Pk_d_homog 20 (by omega), Pk_d_homog 12 (by omega), P12_homog, I2_homog]
  ring

lemma Pk_dd_homog (k : ℕ) (j l : Fin 4) (c : ℂ) (x : C4) :
    Pk_dd k j l (fun i => c * x i) = c ^ (k - 2) * Pk_dd k j l x := by
  unfold Pk_dd
  have hsum : (∑ i : Fin 60, (qdotC (V60_C i) (fun m => c * x m)) ^ (k - 2) * V60_C i j * V60_C i l) =
      ∑ i : Fin 60, c ^ (k - 2) * ((qdotC (V60_C i) x) ^ (k - 2) * V60_C i j * V60_C i l) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [qdotC_smul_right, mul_pow]; ring
  rw [hsum, ← Finset.mul_sum]; ring

lemma S20_dd_homog (j l : Fin 4) (c : ℂ) (x : C4) :
    S20_dd j l (fun i => c * x i) = c ^ 18 * S20_dd j l x := by
  unfold S20_dd P20_dd P12_dd P12_d
  rw [Pk_dd_homog 20, Pk_dd_homog 12, Pk_d_homog 12 (by omega), Pk_d_homog 12 (by omega),
    P12_homog, I2_homog]
  ring

lemma euler_Pk_d (k : ℕ) (hk : 1 ≤ k) (x : C4) :
    ∑ j : Fin 4, Pk_d k j x * x j = (k : ℂ) * Pk k x := by
  unfold Pk_d Pk
  have h1 : ∑ j : Fin 4, ((k : ℂ) * ∑ i : Fin 60, (qdotC (V60_C i) x) ^ (k - 1) * V60_C i j) * x j =
      (k : ℂ) * ∑ j : Fin 4, ∑ i : Fin 60, (qdotC (V60_C i) x) ^ (k - 1) * V60_C i j * x j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, Finset.sum_mul]
  rw [h1, Finset.sum_comm]
  refine congrArg ((k : ℂ) * ·) (Finset.sum_congr rfl fun i _ => ?_)
  have h4 : ∑ j : Fin 4, (qdotC (V60_C i) x) ^ (k - 1) * V60_C i j * x j =
      (qdotC (V60_C i) x) ^ (k - 1) * qdotC (V60_C i) x := by
    simp [Fin.sum_univ_four, qdotC]; ring
  rw [h4, ← pow_succ, Nat.sub_add_cancel hk]

lemma euler_Pk_dd (k : ℕ) (hk : 2 ≤ k) (j : Fin 4) (x : C4) :
    ∑ l : Fin 4, Pk_dd k j l x * x l = ((k - 1 : ℕ) : ℂ) * Pk_d k j x := by
  unfold Pk_dd Pk_d
  have hcast : ((k * (k - 1) : ℕ) : ℂ) = ((k - 1 : ℕ) : ℂ) * (k : ℂ) := by push_cast; ring
  have h1 : ∑ l : Fin 4, (((k * (k - 1) : ℕ) : ℂ) *
        ∑ i : Fin 60, (qdotC (V60_C i) x) ^ (k - 2) * V60_C i j * V60_C i l) * x l =
      ((k - 1 : ℕ) : ℂ) * ((k : ℂ) *
        ∑ l : Fin 4, ∑ i : Fin 60, (qdotC (V60_C i) x) ^ (k - 2) * V60_C i j * V60_C i l * x l) := by
    rw [hcast, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_assoc, mul_assoc, Finset.sum_mul]
  rw [h1, Finset.sum_comm]
  refine congrArg (fun s => ((k - 1 : ℕ) : ℂ) * ((k : ℂ) * s)) (Finset.sum_congr rfl fun i _ => ?_)
  have h4 : ∑ l : Fin 4, (qdotC (V60_C i) x) ^ (k - 2) * V60_C i j * V60_C i l * x l =
      (qdotC (V60_C i) x) ^ (k - 2) * qdotC (V60_C i) x * V60_C i j := by
    simp [Fin.sum_univ_four, qdotC]; ring
  rw [h4, ← pow_succ]
  have hk1 : k - 2 + 1 = k - 1 := by omega
  rw [hk1]

lemma euler_S20_dd (j : Fin 4) (x : C4) :
    ∑ l : Fin 4, S20_dd j l x * x l = 19 * S20_d j x := by
  have h20 : ∑ l : Fin 4, P20_dd j l x * x l = 19 * P20_d j x := by
    simpa [P20_dd, P20_d] using euler_Pk_dd 20 (by omega) j x
  have h12dd : ∑ l : Fin 4, P12_dd j l x * x l = 11 * P12_d j x := by
    simpa [P12_dd, P12_d] using euler_Pk_dd 12 (by omega) j x
  have h12d : ∑ l : Fin 4, P12_d l x * x l = 12 * P12 x := by
    simpa [P12_d, P12] using euler_Pk_d 12 (by omega) x
  have hI2 : ∑ l : Fin 4, x l * x l = I2 x := by
    simp [Fin.sum_univ_four, I2, qnorm2C, qdotC]
  have hδ : ∑ l : Fin 4, (if j = l then (1 : ℂ) else 0) * x l = x j := by
    simp
  unfold S20_dd S20_d
  have hsplit : ∑ l : Fin 4,
      (P20_dd j l x
        - c1_val * (P12_dd j l x * (I2 x) ^ 4
          + 8 * P12_d j x * x l * (I2 x) ^ 3
          + 8 * P12_d l x * x j * (I2 x) ^ 3
          + P12 x * (8 * (if j = l then (1 : ℂ) else 0) * (I2 x) ^ 3 + 48 * x j * x l * (I2 x) ^ 2))
        + c2_val * (20 * (if j = l then (1 : ℂ) else 0) * (I2 x) ^ 9 + 360 * x j * x l * (I2 x) ^ 8)) * x l =
      (∑ l : Fin 4, P20_dd j l x * x l)
      - c1_val * ((∑ l : Fin 4, P12_dd j l x * x l) * (I2 x) ^ 4
        + 8 * P12_d j x * (∑ l : Fin 4, x l * x l) * (I2 x) ^ 3
        + 8 * (∑ l : Fin 4, P12_d l x * x l) * x j * (I2 x) ^ 3
        + P12 x * (8 * (∑ l : Fin 4, (if j = l then (1 : ℂ) else 0) * x l) * (I2 x) ^ 3
          + 48 * x j * (∑ l : Fin 4, x l * x l) * (I2 x) ^ 2))
      + c2_val * (20 * (∑ l : Fin 4, (if j = l then (1 : ℂ) else 0) * x l) * (I2 x) ^ 9
        + 360 * x j * (∑ l : Fin 4, x l * x l) * (I2 x) ^ 8) := by
    simp only [Fin.sum_univ_four]; ring
  rw [hsplit, h20, h12dd, h12d, hI2, hδ]
  ring

/-! ### 4. Analytic partial derivatives via Mathlib `HasDerivAt` -/

lemma hasDerivAt_pow' {f : ℂ → ℂ} {f' x : ℂ} (hf : HasDerivAt f f' x) (k : ℕ) :
    HasDerivAt (fun t => f t ^ k) ((k : ℂ) * f x ^ (k - 1) * f') x := by
  have h : (fun t => f t ^ k) = f ^ k := funext fun _ => rfl
  rw [h]; exact hf.pow k

lemma hasDerivAt_mul' {f g : ℂ → ℂ} {f' g' x : ℂ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t * g t) (f' * g x + f x * g') x := by
  have h : (fun t => f t * g t) = f * g := funext fun _ => rfl
  rw [h]; exact hf.mul hg

lemma hasDerivAt_add' {f g : ℂ → ℂ} {f' g' x : ℂ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t + g t) (f' + g') x := by
  have h : (fun t => f t + g t) = f + g := funext fun _ => rfl
  rw [h]; exact hf.add hg

lemma hasDerivAt_sub' {f g : ℂ → ℂ} {f' g' x : ℂ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t - g t) (f' - g') x := by
  have h : (fun t => f t - g t) = f - g := funext fun _ => rfl
  rw [h]; exact hf.sub hg

def upd (x : C4) (j : Fin 4) (t : ℂ) : C4 := Function.update x j t

lemma upd_self (x : C4) (j : Fin 4) : upd x j (x j) = x := Function.update_eq_self j x

private lemma hasDerivAt_upd_coord (x : C4) (j l : Fin 4) :
    HasDerivAt (fun t => upd x j t l) (if l = j then 1 else 0) (x j) := by
  by_cases h : l = j
  · subst h; simp only [upd, Function.update_self, ↓reduceIte]; exact hasDerivAt_id' (x l)
  · simp only [upd, Function.update_of_ne h, h, ↓reduceIte]; exact hasDerivAt_const (x j) (x l)

private lemma hasDerivAt_qdot_upd (w x : C4) (j : Fin 4) :
    HasDerivAt (fun t => qdotC w (upd x j t)) (w j) (x j) := by
  unfold qdotC
  have h0 := (hasDerivAt_upd_coord x j 0).const_mul (w 0)
  have h1 := (hasDerivAt_upd_coord x j 1).const_mul (w 1)
  have h2 := (hasDerivAt_upd_coord x j 2).const_mul (w 2)
  have h3 := (hasDerivAt_upd_coord x j 3).const_mul (w 3)
  have hsum := hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' h0 h1) h2) h3
  convert hsum using 1
  fin_cases j <;> simp

lemma hasDerivAt_I2 (x : C4) (j : Fin 4) :
    HasDerivAt (fun t => I2 (upd x j t)) (I2_d j x) (x j) := by
  unfold I2 qnorm2C qdotC I2_d
  have h0 := hasDerivAt_mul' (hasDerivAt_upd_coord x j 0) (hasDerivAt_upd_coord x j 0)
  have h1 := hasDerivAt_mul' (hasDerivAt_upd_coord x j 1) (hasDerivAt_upd_coord x j 1)
  have h2 := hasDerivAt_mul' (hasDerivAt_upd_coord x j 2) (hasDerivAt_upd_coord x j 2)
  have h3 := hasDerivAt_mul' (hasDerivAt_upd_coord x j 3) (hasDerivAt_upd_coord x j 3)
  have hsum := hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_add' h0 h1) h2) h3
  convert hsum using 1
  fin_cases j <;> simp [upd] <;> ring

lemma hasDerivAt_Pk (k : ℕ) (hk : 1 ≤ k) (x : C4) (j : Fin 4) :
    HasDerivAt (fun t => Pk k (upd x j t)) (Pk_d k j x) (x j) := by
  unfold Pk Pk_d
  have hterm : ∀ i : Fin 60,
      HasDerivAt (fun t => (qdotC (V60_C i) (upd x j t)) ^ k)
        ((k : ℂ) * (qdotC (V60_C i) x) ^ (k - 1) * V60_C i j) (x j) := by
    intro i
    have h := hasDerivAt_pow' (hasDerivAt_qdot_upd (V60_C i) x j) k
    simpa [upd_self] using h
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)
  convert hsum using 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma hasDerivAt_Pk_d (k : ℕ) (hk : 2 ≤ k) (x : C4) (j l : Fin 4) :
    HasDerivAt (fun t => Pk_d k j (upd x l t)) (Pk_dd k j l x) (x l) := by
  unfold Pk_d Pk_dd
  have hterm : ∀ i : Fin 60,
      HasDerivAt (fun t => (qdotC (V60_C i) (upd x l t)) ^ (k - 1) * V60_C i j)
        (((k - 1 : ℕ) : ℂ) * (qdotC (V60_C i) x) ^ (k - 2) * V60_C i l * V60_C i j) (x l) := by
    intro i
    have h := (hasDerivAt_pow' (hasDerivAt_qdot_upd (V60_C i) x l) (k - 1)).mul_const (V60_C i j)
    have hsub : k - 1 - 1 = k - 2 := by omega
    simpa [upd_self, hsub] using h
  have hsum := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)).const_mul (k : ℂ)
  convert hsum using 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast; ring

/-- Analytic verification of all 4 first partial derivatives of `S20`. -/
theorem hasDerivAt_S20 (x : C4) (j : Fin 4) :
    HasDerivAt (fun t => S20 (upd x j t)) (S20_d j x) (x j) := by
  unfold S20 S20_d P20 P12 P20_d P12_d
  have h20 := hasDerivAt_Pk 20 (by omega) x j
  have h12 := hasDerivAt_Pk 12 (by omega) x j
  have hI2 := hasDerivAt_I2 x j
  have hI2_4 := hasDerivAt_pow' hI2 4
  have hI2_10 := hasDerivAt_pow' hI2 10
  have hmid := hasDerivAt_mul' (h12.const_mul c1_val) hI2_4
  have hlast := hI2_10.const_mul c2_val
  have hall := hasDerivAt_add' (hasDerivAt_sub' h20 hmid) hlast
  convert hall using 1
  simp only [upd_self, I2_d]
  ring

/-- Analytic verification of all 16 second partial derivatives of `S20`. -/
theorem hasDerivAt_S20_d (x : C4) (j l : Fin 4) :
    HasDerivAt (fun t => S20_d j (upd x l t)) (S20_dd j l x) (x l) := by
  unfold S20_d S20_dd P20_d P12_d P20_dd P12_dd P12
  have h20d := hasDerivAt_Pk_d 20 (by omega) x j l
  have h12d := hasDerivAt_Pk_d 12 (by omega) x j l
  have h12 := hasDerivAt_Pk 12 (by omega) x l
  have hI2 := hasDerivAt_I2 x l
  have hxj := hasDerivAt_upd_coord x l j
  have ht1 := hasDerivAt_mul' h12d (hasDerivAt_pow' hI2 4)
  have ht2 := hasDerivAt_mul' (hasDerivAt_mul' (h12.const_mul 8) hxj) (hasDerivAt_pow' hI2 3)
  have hmid := (hasDerivAt_add' ht1 ht2).const_mul c1_val
  have hlast := hasDerivAt_mul' (hxj.const_mul (c2_val * 20)) (hasDerivAt_pow' hI2 9)
  have hall := hasDerivAt_add' (hasDerivAt_sub' h20d hmid) hlast
  convert hall using 1
  simp only [upd_self, I2_d]
  ring

/-! ### 5. Action of `2I × 2I` and `H₄` reflections, and exact invariance -/

noncomputable def T_act (u v : Fin 120) (x : C4) : C4 :=
  qmulC (qmulC (G120_C u) x) (qconjC (G120_C v))

noncomputable def T_actR (u v : Fin 120) (x : R4) : R4 :=
  qmulR (qmulR (G120_R u) x) (qconjR (G120_R v))

lemma toC4_T_actR (u v : Fin 120) (x : R4) :
    toC4 (T_actR u v x) = T_act u v (toC4 x) := by
  unfold T_actR T_act G120_C G120_R Q4Z5.toC4
  rw [toC4_qmul, toC4_qmul, toC4_qconj]

lemma T_act_comp (u1 v1 u2 v2 : Fin 120) (x : C4) :
    T_act u1 v1 (T_act u2 v2 x) = T_act (gmul u1 u2) (gmul v1 v2) x := by
  unfold T_act
  rw [G120_C_gmul, G120_C_gmul, qconjC_qmul]
  simp only [qmulC_assoc]

lemma T_act_id (x : C4) : T_act idx_1 idx_1 x = x := by
  unfold T_act
  have hconj : qconjC (G120_C idx_1) = G120_C idx_1 := by
    rw [G120_C_idx_1]; ext i; fin_cases i <;> simp [qconjC]
  rw [hconj, qmulC_idx_1_left, qmulC_idx_1_right]

lemma T_act_inv (u v : Fin 120) (x : C4) :
    T_act (gconj u) (gconj v) (T_act u v x) = x := by
  rw [T_act_comp, gmul_gconj_left, gmul_gconj_left, T_act_id]

lemma T_act_smul (u v : Fin 120) (c : ℂ) (x : C4) :
    T_act u v (fun i => c * x i) = fun i => c * T_act u v x i := by
  unfold T_act
  rw [qmulC_smul_right, qmulC_smul_left]

lemma T_act_add (u v : Fin 120) (x y : C4) :
    T_act u v (fun i => x i + y i) = fun i => T_act u v x i + T_act u v y i := by
  unfold T_act
  rw [qmulC_add_right, qmulC_add_left]

lemma qdotC_T_act (u v : Fin 120) (a x : C4) :
    qdotC a (T_act u v x) = qdotC (T_act (gconj u) (gconj v) a) x := by
  unfold T_act
  rw [qdotC_qmul_lr, G120_C_gconj, G120_C_gconj, qconjC_qconj]

lemma qdotC_T_act_both (u v : Fin 120) (a b : C4) :
    qdotC (T_act u v a) (T_act u v b) = qdotC a b := by
  rw [qdotC_T_act, T_act_inv]

/-- Basis vector `e_j ∈ ℂ⁴`. -/
def stdBasis (j : Fin 4) : C4 := fun i => if i = j then 1 else 0

lemma C4_eq_sum_stdBasis (x : C4) :
    x = fun i => ∑ j : Fin 4, x j * stdBasis j i := by
  ext i; fin_cases i <;> simp [Fin.sum_univ_four, stdBasis]

/-- The 4×4 orthogonal matrix of `T_act u v`. -/
noncomputable def T_mat (u v : Fin 120) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j => T_act u v (stdBasis j) i

lemma T_act_eq_mulVec (u v : Fin 120) (x : C4) (i : Fin 4) :
    T_act u v x i = ∑ j : Fin 4, T_mat u v i j * x j := by
  unfold T_mat T_act
  fin_cases i <;> simp [Fin.sum_univ_four, qmulC, qconjC, stdBasis] <;> ring

lemma T_mat_transpose (u v : Fin 120) (i j : Fin 4) :
    T_mat u v j i = T_mat (gconj u) (gconj v) i j := by
  unfold T_mat
  have h : qdotC (stdBasis j) (T_act u v (stdBasis i)) =
      qdotC (T_act (gconj u) (gconj v) (stdBasis j)) (stdBasis i) :=
    qdotC_T_act u v (stdBasis j) (stdBasis i)
  have hlhs : qdotC (stdBasis j) (T_act u v (stdBasis i)) = T_act u v (stdBasis i) j := by
    fin_cases j <;> simp [qdotC, stdBasis]
  have hrhs : qdotC (T_act (gconj u) (gconj v) (stdBasis j)) (stdBasis i) =
      T_act (gconj u) (gconj v) (stdBasis j) i := by
    fin_cases i <;> simp [qdotC, stdBasis]
  rw [← hlhs, ← hrhs]; exact h

lemma T_mat_mul_transpose (u v : Fin 120) :
    T_mat u v * (T_mat u v)ᵀ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
  have h1 : ∑ k : Fin 4, T_mat u v i k * T_mat u v j k =
      qdotC (T_act (gconj u) (gconj v) (stdBasis i)) (T_act (gconj u) (gconj v) (stdBasis j)) := by
    simp only [Fin.sum_univ_four, qdotC]
    rw [T_mat_transpose u v 0 i, T_mat_transpose u v 1 i, T_mat_transpose u v 2 i, T_mat_transpose u v 3 i,
        T_mat_transpose u v 0 j, T_mat_transpose u v 1 j, T_mat_transpose u v 2 j, T_mat_transpose u v 3 j]
    rfl
  rw [h1, qdotC_T_act_both]
  fin_cases i <;> fin_cases j <;> simp [qdotC, stdBasis]

lemma T_mat_transpose_mul (u v : Fin 120) :
    (T_mat u v)ᵀ * T_mat u v = 1 := by
  have h := T_mat_mul_transpose (gconj u) (gconj v)
  have htr : T_mat (gconj u) (gconj v) = (T_mat u v)ᵀ := by
    ext i j; rw [Matrix.transpose_apply, ← T_mat_transpose]
  rw [htr, Matrix.transpose_transpose] at h
  exact h

/-- Relating sums over `V60` and `G120 = ±V60` for even-degree powers. -/
lemma sum_G120_even (m : ℕ) (x : C4) :
    ∑ i : Fin 120, (qdotC (G120_C i) x) ^ (2 * m) = 2 * Pk (2 * m) x := by
  unfold Pk
  have hsplit : ∑ i : Fin 120, (qdotC (G120_C i) x) ^ (2 * m) =
      (∑ i : Fin 60, (qdotC (G120_C ⟨i.val, by omega⟩) x) ^ (2 * m)) +
      (∑ i : Fin 60, (qdotC (G120_C ⟨i.val + 60, by omega⟩) x) ^ (2 * m)) := by
    rw [← Finset.sum_add_distrib]
    have h120 : (Finset.univ : Finset (Fin 120)) =
        (Finset.univ.image (fun i : Fin 60 => (⟨i.val, by omega⟩ : Fin 120))) ∪
        (Finset.univ.image (fun i : Fin 60 => (⟨i.val + 60, by omega⟩ : Fin 120))) := by
      ext a
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
      by_cases ha : a.val < 60
      · left; exact ⟨⟨a.val, ha⟩, Fin.ext rfl⟩
      · right; exact ⟨⟨a.val - 60, by omega⟩, Fin.ext (by dsimp; omega)⟩
    have hdisj : Disjoint
        (Finset.univ.image (fun i : Fin 60 => (⟨i.val, by omega⟩ : Fin 120)))
        (Finset.univ.image (fun i : Fin 60 => (⟨i.val + 60, by omega⟩ : Fin 120))) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha hb
      rcases ha with ⟨i, rfl⟩; rcases hb with ⟨j, hj⟩
      have := congrArg Fin.val hj; dsimp at this; omega
    rw [h120, Finset.sum_union hdisj,
      Finset.sum_image (fun i _ j _ h => Fin.ext (by simpa using congrArg Fin.val h)),
      Finset.sum_image (fun i _ j _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)),
      Finset.sum_add_distrib]
  rw [hsplit]
  have h1 : ∀ i : Fin 60, G120_C ⟨i.val, by omega⟩ = V60_C i := fun i => by
    simp [G120_C, G120_Z5, V60_C, i.isLt]
  have h2 : ∀ i : Fin 60, G120_C ⟨i.val + 60, by omega⟩ = qnegC (V60_C i) := fun i => by
    have hlt : ¬ i.val + 60 < 60 := by omega
    have hsub : i.val + 60 - 60 = i.val := by omega
    unfold G120_C G120_Z5 V60_C
    simp only [hlt, ↓reduceDIte, hsub, Q4Z5.toC4_qneg]
  have hneg : ∀ (a : C4), (qdotC (qnegC a) x) ^ (2 * m) = (qdotC a x) ^ (2 * m) := fun a => by
    have hd : qdotC (qnegC a) x = -qdotC a x := by simp [qdotC, qnegC]; ring
    rw [hd, Even.neg_pow (even_two_mul m)]
  simp_rw [h1, h2, hneg]
  ring

lemma I2_T_act (u v : Fin 120) (x : C4) : I2 (T_act u v x) = I2 x := by
  unfold I2 qnorm2C
  exact qdotC_T_act_both u v x x

lemma Pk_even_T_act (m : ℕ) (u v : Fin 120) (x : C4) :
    Pk (2 * m) (T_act u v x) = Pk (2 * m) x := by
  have h2 : 2 * Pk (2 * m) (T_act u v x) = 2 * Pk (2 * m) x := by
    rw [← sum_G120_even, ← sum_G120_even]
    let e : Fin 120 ≃ Fin 120 :=
      Equiv.ofBijective (fun i => gmul (gmul (gconj u) i) v)
        ((gmul_right_bijective v).comp (gmul_left_bijective (gconj u)))
    refine Fintype.sum_equiv e _ _ fun i => ?_
    have hd : qdotC (G120_C i) (T_act u v x) = qdotC (G120_C (e i)) x := by
      rw [qdotC_T_act]
      have he : G120_C (e i) = T_act (gconj u) (gconj v) (G120_C i) := by
        change G120_C (gmul (gmul (gconj u) i) v) = _
        unfold T_act
        rw [G120_C_gmul, G120_C_gmul, G120_C_gconj, G120_C_gconj, qconjC_qconj]
      rw [he]
    rw [hd]
  linear_combination h2 / 2

lemma P12_T_act (u v : Fin 120) (x : C4) : P12 (T_act u v x) = P12 x := Pk_even_T_act 6 u v x
lemma P20_T_act (u v : Fin 120) (x : C4) : P20 (T_act u v x) = P20 x := Pk_even_T_act 10 u v x
lemma P30_T_act (u v : Fin 120) (x : C4) : P30 (T_act u v x) = P30 x := Pk_even_T_act 15 u v x

theorem S20_T_act (u v : Fin 120) (x : C4) : S20 (T_act u v x) = S20 x := by
  unfold S20
  rw [P20_T_act, P12_T_act, I2_T_act]

/-- Chain rule for `Pk_d` under `T_act u v` (direct algebraic sum bijection!). -/
lemma Pk_d_even_T_act (m : ℕ) (hm : 1 ≤ m) (u v : Fin 120) (x : C4) (j : Fin 4) :
    Pk_d (2 * m) j (T_act u v x) = ∑ k : Fin 4, T_mat u v j k * Pk_d (2 * m) k x := by
  have h2 : 2 * Pk_d (2 * m) j (T_act u v x) =
      2 * ∑ k : Fin 4, T_mat u v j k * Pk_d (2 * m) k x := by
    have hG : ∀ (y : C4) (l : Fin 4),
        2 * Pk_d (2 * m) l y =
          ((2 * m : ℕ) : ℂ) * ∑ i : Fin 120, (qdotC (G120_C i) y) ^ (2 * m - 1) * G120_C i l := by
      intro y l
      unfold Pk_d
      have hsplit : ∑ i : Fin 120, (qdotC (G120_C i) y) ^ (2 * m - 1) * G120_C i l =
          (∑ i : Fin 60, (qdotC (G120_C ⟨i.val, by omega⟩) y) ^ (2 * m - 1) * G120_C ⟨i.val, by omega⟩ l) +
          (∑ i : Fin 60, (qdotC (G120_C ⟨i.val + 60, by omega⟩) y) ^ (2 * m - 1) * G120_C ⟨i.val + 60, by omega⟩ l) := by
        have h120 : (Finset.univ : Finset (Fin 120)) =
            (Finset.univ.image (fun i : Fin 60 => (⟨i.val, by omega⟩ : Fin 120))) ∪
            (Finset.univ.image (fun i : Fin 60 => (⟨i.val + 60, by omega⟩ : Fin 120))) := by
          ext a
          simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
          by_cases ha : a.val < 60
          · left; exact ⟨⟨a.val, ha⟩, Fin.ext rfl⟩
          · right; exact ⟨⟨a.val - 60, by omega⟩, Fin.ext (by dsimp; omega)⟩
        have hdisj : Disjoint
            (Finset.univ.image (fun i : Fin 60 => (⟨i.val, by omega⟩ : Fin 120)))
            (Finset.univ.image (fun i : Fin 60 => (⟨i.val + 60, by omega⟩ : Fin 120))) := by
          rw [Finset.disjoint_left]
          intro a ha hb
          simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha hb
          rcases ha with ⟨i, rfl⟩; rcases hb with ⟨r, hr⟩
          have := congrArg Fin.val hr; dsimp at this; omega
        rw [h120, Finset.sum_union hdisj,
          Finset.sum_image (fun i _ r _ h => Fin.ext (by simpa using congrArg Fin.val h)),
          Finset.sum_image (fun i _ r _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
      rw [hsplit]
      have h1 : ∀ i : Fin 60, G120_C ⟨i.val, by omega⟩ = V60_C i := fun i => by
        simp [G120_C, G120_Z5, V60_C, i.isLt]
      have h2' : ∀ i : Fin 60, G120_C ⟨i.val + 60, by omega⟩ = qnegC (V60_C i) := fun i => by
        have hlt : ¬ i.val + 60 < 60 := by omega
        have hsub : i.val + 60 - 60 = i.val := by omega
        unfold G120_C G120_Z5 V60_C
        simp only [hlt, ↓reduceDIte, hsub, Q4Z5.toC4_qneg]
      have hodd : Odd (2 * m - 1) := ⟨m - 1, by omega⟩
      have hneg : ∀ (a : C4),
          (qdotC (qnegC a) y) ^ (2 * m - 1) * qnegC a l = (qdotC a y) ^ (2 * m - 1) * a l := fun a => by
        have hd : qdotC (qnegC a) y = -qdotC a y := by simp [qdotC, qnegC]; ring
        rw [hd, Odd.neg_pow hodd]; simp [qnegC]
      simp_rw [h1, h2', hneg]
      ring
    rw [hG (T_act u v x) j]
    have hrhs : 2 * ∑ k : Fin 4, T_mat u v j k * Pk_d (2 * m) k x =
        ∑ k : Fin 4, T_mat u v j k * (2 * Pk_d (2 * m) k x) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hrhs]
    simp_rw [hG x]
    let e : Fin 120 ≃ Fin 120 :=
      Equiv.ofBijective (fun i => gmul (gmul (gconj u) i) v)
        ((gmul_right_bijective v).comp (gmul_left_bijective (gconj u)))
    have hsum : ∑ i : Fin 120, (qdotC (G120_C i) (T_act u v x)) ^ (2 * m - 1) * G120_C i j =
        ∑ i : Fin 120, (qdotC (G120_C i) x) ^ (2 * m - 1) * (T_act u v (G120_C i) j) := by
      refine Fintype.sum_equiv e _ _ fun i => ?_
      have he : G120_C (e i) = T_act (gconj u) (gconj v) (G120_C i) := by
        change G120_C (gmul (gmul (gconj u) i) v) = _
        unfold T_act
        rw [G120_C_gmul, G120_C_gmul, G120_C_gconj, G120_C_gconj, qconjC_qconj]
      have hback : T_act u v (G120_C (e i)) = G120_C i := by
        rw [he, T_act_comp, gmul_gconj_right, gmul_gconj_right, T_act_id]
      rw [qdotC_T_act, ← he, hback]
    rw [hsum]
    have hpull : ((2 * m : ℕ) : ℂ) * ∑ i : Fin 120, (qdotC (G120_C i) x) ^ (2 * m - 1) * T_act u v (G120_C i) j =
        ∑ k : Fin 4, T_mat u v j k * (((2 * m : ℕ) : ℂ) * ∑ i : Fin 120, (qdotC (G120_C i) x) ^ (2 * m - 1) * G120_C i k) := by
      have hexp : ∀ i : Fin 120,
          (qdotC (G120_C i) x) ^ (2 * m - 1) * T_act u v (G120_C i) j =
            ∑ k : Fin 4, T_mat u v j k * ((qdotC (G120_C i) x) ^ (2 * m - 1) * G120_C i k) := fun i => by
        rw [T_act_eq_mulVec, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      simp_rw [hexp]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    exact hpull
  linear_combination h2 / 2

lemma S20_d_T_act (u v : Fin 120) (x : C4) (j : Fin 4) :
    S20_d j (T_act u v x) = ∑ k : Fin 4, T_mat u v j k * S20_d k x := by
  unfold S20_d P20_d P12_d
  rw [Pk_d_even_T_act 10 (by omega), Pk_d_even_T_act 6 (by omega),
    P12_T_act, I2_T_act, T_act_eq_mulVec]
  simp only [Fin.sum_univ_four]
  ring

lemma Pk_dd_even_T_act (m : ℕ) (hm : 1 ≤ m) (u v : Fin 120) (x : C4) (j l : Fin 4) :
    Pk_dd (2 * m) j l (T_act u v x) =
      ∑ a : Fin 4, ∑ b : Fin 4, T_mat u v j a * Pk_dd (2 * m) a b x * T_mat u v l b := by
  have h2 : 2 * Pk_dd (2 * m) j l (T_act u v x) =
      2 * ∑ a : Fin 4, ∑ b : Fin 4, T_mat u v j a * Pk_dd (2 * m) a b x * T_mat u v l b := by
    have hG : ∀ (y : C4) (r s : Fin 4),
        2 * Pk_dd (2 * m) r s y =
          ((2 * m * (2 * m - 1) : ℕ) : ℂ) *
            ∑ i : Fin 120, (qdotC (G120_C i) y) ^ (2 * m - 2) * G120_C i r * G120_C i s := by
      intro y r s
      unfold Pk_dd
      have hsplit : ∑ i : Fin 120, (qdotC (G120_C i) y) ^ (2 * m - 2) * G120_C i r * G120_C i s =
          (∑ i : Fin 60, (qdotC (G120_C ⟨i.val, by omega⟩) y) ^ (2 * m - 2) * G120_C ⟨i.val, by omega⟩ r * G120_C ⟨i.val, by omega⟩ s) +
          (∑ i : Fin 60, (qdotC (G120_C ⟨i.val + 60, by omega⟩) y) ^ (2 * m - 2) * G120_C ⟨i.val + 60, by omega⟩ r * G120_C ⟨i.val + 60, by omega⟩ s) := by
        have h120 : (Finset.univ : Finset (Fin 120)) =
            (Finset.univ.image (fun i : Fin 60 => (⟨i.val, by omega⟩ : Fin 120))) ∪
            (Finset.univ.image (fun i : Fin 60 => (⟨i.val + 60, by omega⟩ : Fin 120))) := by
          ext a
          simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
          by_cases ha : a.val < 60
          · left; exact ⟨⟨a.val, ha⟩, Fin.ext rfl⟩
          · right; exact ⟨⟨a.val - 60, by omega⟩, Fin.ext (by dsimp; omega)⟩
        have hdisj : Disjoint
            (Finset.univ.image (fun i : Fin 60 => (⟨i.val, by omega⟩ : Fin 120)))
            (Finset.univ.image (fun i : Fin 60 => (⟨i.val + 60, by omega⟩ : Fin 120))) := by
          rw [Finset.disjoint_left]
          intro a ha hb
          simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha hb
          rcases ha with ⟨i, rfl⟩; rcases hb with ⟨k, hk⟩
          have := congrArg Fin.val hk; dsimp at this; omega
        rw [h120, Finset.sum_union hdisj,
          Finset.sum_image (fun i _ k _ h => Fin.ext (by simpa using congrArg Fin.val h)),
          Finset.sum_image (fun i _ k _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
      rw [hsplit]
      have h1 : ∀ i : Fin 60, G120_C ⟨i.val, by omega⟩ = V60_C i := fun i => by
        simp [G120_C, G120_Z5, V60_C, i.isLt]
      have h2' : ∀ i : Fin 60, G120_C ⟨i.val + 60, by omega⟩ = qnegC (V60_C i) := fun i => by
        have hlt : ¬ i.val + 60 < 60 := by omega
        have hsub : i.val + 60 - 60 = i.val := by omega
        unfold G120_C G120_Z5 V60_C
        simp only [hlt, ↓reduceDIte, hsub, Q4Z5.toC4_qneg]
      have heven : Even (2 * m - 2) := ⟨m - 1, by omega⟩
      have hneg : ∀ (a : C4),
          (qdotC (qnegC a) y) ^ (2 * m - 2) * qnegC a r * qnegC a s =
            (qdotC a y) ^ (2 * m - 2) * a r * a s := fun a => by
        have hd : qdotC (qnegC a) y = -qdotC a y := by simp [qdotC, qnegC]; ring
        rw [hd, Even.neg_pow heven]; simp [qnegC]
      simp_rw [h1, h2', hneg]
      ring
    rw [hG (T_act u v x) j l]
    have hrhs : 2 * ∑ a : Fin 4, ∑ b : Fin 4, T_mat u v j a * Pk_dd (2 * m) a b x * T_mat u v l b =
        ∑ a : Fin 4, ∑ b : Fin 4, T_mat u v j a * (2 * Pk_dd (2 * m) a b x) * T_mat u v l b := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
    rw [hrhs]
    simp_rw [hG x]
    let e : Fin 120 ≃ Fin 120 :=
      Equiv.ofBijective (fun i => gmul (gmul (gconj u) i) v)
        ((gmul_right_bijective v).comp (gmul_left_bijective (gconj u)))
    have hsum : ∑ i : Fin 120, (qdotC (G120_C i) (T_act u v x)) ^ (2 * m - 2) * G120_C i j * G120_C i l =
        ∑ i : Fin 120, (qdotC (G120_C i) x) ^ (2 * m - 2) * T_act u v (G120_C i) j * T_act u v (G120_C i) l := by
      refine Fintype.sum_equiv e _ _ fun i => ?_
      have he : G120_C (e i) = T_act (gconj u) (gconj v) (G120_C i) := by
        change G120_C (gmul (gmul (gconj u) i) v) = _
        unfold T_act
        rw [G120_C_gmul, G120_C_gmul, G120_C_gconj, G120_C_gconj, qconjC_qconj]
      have hback : T_act u v (G120_C (e i)) = G120_C i := by
        rw [he, T_act_comp, gmul_gconj_right, gmul_gconj_right, T_act_id]
      rw [qdotC_T_act, ← he, hback]
    rw [hsum]
    have hexp : ∀ i : Fin 120,
        (qdotC (G120_C i) x) ^ (2 * m - 2) * T_act u v (G120_C i) j * T_act u v (G120_C i) l =
        ∑ a : Fin 4, ∑ b : Fin 4,
          T_mat u v j a * ((qdotC (G120_C i) x) ^ (2 * m - 2) * G120_C i a * G120_C i b) * T_mat u v l b := fun i => by
      rw [T_act_eq_mulVec, T_act_eq_mulVec]; simp only [Fin.sum_univ_four]; ring
    simp_rw [hexp]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    set A : ℂ := T_mat u v j a
    set B : ℂ := T_mat u v l b
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  linear_combination h2 / 2

/-- The 4×4 Hessian matrix of `S20` at `x`. -/
noncomputable def Hess4 (x : C4) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun j l => S20_dd j l x

lemma Hess4_T_act (u v : Fin 120) (x : C4) :
    Hess4 (T_act u v x) = T_mat u v * Hess4 x * (T_mat u v)ᵀ := by
  ext j l
  simp only [Hess4, Matrix.mul_apply, Matrix.transpose_apply]
  have hδ : (if j = l then (1 : ℂ) else 0) = ∑ a : Fin 4, T_mat u v j a * T_mat u v l a := by
    have h := congrFun (congrFun (T_mat_mul_transpose u v) j) l
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h.symm
  unfold S20_dd P20_dd P12_dd P12_d
  rw [Pk_dd_even_T_act 10 (by omega), Pk_dd_even_T_act 6 (by omega),
    Pk_d_even_T_act 6 (by omega), Pk_d_even_T_act 6 (by omega),
    P12_T_act, I2_T_act, T_act_eq_mulVec, T_act_eq_mulVec, hδ]
  simp only [Fin.sum_univ_four]
  simp only [Fin.reduceEq, ↓reduceIte]
  ring

/-! ### 6. Reflections across `H₄` mirrors `w · x = 0` -/

noncomputable def reflC (w : Fin 60) (x : C4) : C4 :=
  fun i => x i - 2 * qdotC (V60_C w) x * V60_C w i

noncomputable def reflMat (w : Fin 60) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j => (if i = j then 1 else 0) - 2 * V60_C w i * V60_C w j

lemma reflC_eq_qrefl (w : Fin 60) (x : C4) :
    reflC w x = qnegC (qmulC (qmulC (V60_C w) (qconjC x)) (V60_C w)) :=
  (qrefl_eq (V60_C w) x (V60_qnorm2C w)).symm

lemma reflC_eq_mulVec (w : Fin 60) (x : C4) (i : Fin 4) :
    reflC w x i = ∑ j : Fin 4, reflMat w i j * x j := by
  unfold reflC reflMat qdotC
  fin_cases i <;> simp [Fin.sum_univ_four] <;> ring

lemma qdotC_reflC (w : Fin 60) (a x : C4) :
    qdotC a (reflC w x) = qdotC (reflC w a) x := by
  unfold reflC qdotC; ring

lemma det_fin_four (M : Matrix (Fin 4) (Fin 4) ℂ) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2)
        - M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1)
        + M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1))
      - M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2)
        - M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0)
        + M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0))
      + M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1)
        - M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0)
        + M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0))
      - M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)
        - M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)
        + M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  norm_num
  ring

lemma reflC_invol (w : Fin 60) (x : C4) : reflC w (reflC w x) = x := by
  have hw := V60_qnorm2C w
  unfold qnorm2C qdotC at hw
  ext i; fin_cases i
  · simp [reflC, qdotC]
    linear_combination 4 * (V60_C w 0 * x 0 + V60_C w 1 * x 1 + V60_C w 2 * x 2 + V60_C w 3 * x 3) * V60_C w 0 * hw
  · simp [reflC, qdotC]
    linear_combination 4 * (V60_C w 0 * x 0 + V60_C w 1 * x 1 + V60_C w 2 * x 2 + V60_C w 3 * x 3) * V60_C w 1 * hw
  · simp [reflC, qdotC]
    linear_combination 4 * (V60_C w 0 * x 0 + V60_C w 1 * x 1 + V60_C w 2 * x 2 + V60_C w 3 * x 3) * V60_C w 2 * hw
  · simp [reflC, qdotC]
    linear_combination 4 * (V60_C w 0 * x 0 + V60_C w 1 * x 1 + V60_C w 2 * x 2 + V60_C w 3 * x 3) * V60_C w 3 * hw

lemma reflMat_det (w : Fin 60) : (reflMat w).det = -1 := by
  have hw := V60_qnorm2C w
  unfold qnorm2C qdotC at hw
  rw [det_fin_four]
  simp only [reflMat, Fin.reduceEq, ↓reduceIte]
  linear_combination -2 * hw

lemma reflC_on_mirror (w : Fin 60) (x : C4) (h : qdotC (V60_C w) x = 0) :
    reflC w x = x := by
  ext i; simp [reflC, h]

lemma I2_d_reflC (w : Fin 60) (x : C4) (j : Fin 4) :
    I2_d j (reflC w x) = ∑ k : Fin 4, reflMat w j k * I2_d k x := by
  unfold I2_d; rw [reflC_eq_mulVec]; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring

lemma Pk_d_even_reflC (m : ℕ) (hm : 1 ≤ m) (w : Fin 60) (x : C4) (j : Fin 4) :
    Pk_d (2 * m) j (reflC w x) = ∑ k : Fin 4, reflMat w j k * Pk_d (2 * m) k x := by
  have h2 : 2 * Pk_d (2 * m) j (reflC w x) =
      2 * ∑ k : Fin 4, reflMat w j k * Pk_d (2 * m) k x := by
    have hG : ∀ (y : C4) (l : Fin 4),
        2 * Pk_d (2 * m) l y =
          ((2 * m : ℕ) : ℂ) * ∑ i : Fin 120, (qdotC (G120_C i) y) ^ (2 * m - 1) * G120_C i l := by
      intro y l
      unfold Pk_d
      have hsplit : ∑ i : Fin 120, (qdotC (G120_C i) y) ^ (2 * m - 1) * G120_C i l =
          (∑ i : Fin 60, (qdotC (G120_C ⟨i.val, by omega⟩) y) ^ (2 * m - 1) * G120_C ⟨i.val, by omega⟩ l) +
          (∑ i : Fin 60, (qdotC (G120_C ⟨i.val + 60, by omega⟩) y) ^ (2 * m - 1) * G120_C ⟨i.val + 60, by omega⟩ l) := by
        have h120 : (Finset.univ : Finset (Fin 120)) =
            (Finset.univ.image (fun i : Fin 60 => (⟨i.val, by omega⟩ : Fin 120))) ∪
            (Finset.univ.image (fun i : Fin 60 => (⟨i.val + 60, by omega⟩ : Fin 120))) := by
          ext a
          simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
          by_cases ha : a.val < 60
          · left; exact ⟨⟨a.val, ha⟩, Fin.ext rfl⟩
          · right; exact ⟨⟨a.val - 60, by omega⟩, Fin.ext (by dsimp; omega)⟩
        have hdisj : Disjoint
            (Finset.univ.image (fun i : Fin 60 => (⟨i.val, by omega⟩ : Fin 120)))
            (Finset.univ.image (fun i : Fin 60 => (⟨i.val + 60, by omega⟩ : Fin 120))) := by
          rw [Finset.disjoint_left]
          intro a ha hb
          simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha hb
          rcases ha with ⟨i, rfl⟩; rcases hb with ⟨r, hr⟩
          have := congrArg Fin.val hr; dsimp at this; omega
        rw [h120, Finset.sum_union hdisj,
          Finset.sum_image (fun i _ r _ h => Fin.ext (by simpa using congrArg Fin.val h)),
          Finset.sum_image (fun i _ r _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
      rw [hsplit]
      have h1 : ∀ i : Fin 60, G120_C ⟨i.val, by omega⟩ = V60_C i := fun i => by
        simp [G120_C, G120_Z5, V60_C, i.isLt]
      have h2' : ∀ i : Fin 60, G120_C ⟨i.val + 60, by omega⟩ = qnegC (V60_C i) := fun i => by
        have hlt : ¬ i.val + 60 < 60 := by omega
        have hsub : i.val + 60 - 60 = i.val := by omega
        unfold G120_C G120_Z5 V60_C
        simp only [hlt, ↓reduceDIte, hsub, Q4Z5.toC4_qneg]
      have hodd : Odd (2 * m - 1) := ⟨m - 1, by omega⟩
      have hneg : ∀ (a : C4),
          (qdotC (qnegC a) y) ^ (2 * m - 1) * qnegC a l = (qdotC a y) ^ (2 * m - 1) * a l := fun a => by
        have hd : qdotC (qnegC a) y = -qdotC a y := by simp [qdotC, qnegC]; ring
        rw [hd, Odd.neg_pow hodd]; simp [qnegC]
      simp_rw [h1, h2', hneg]
      ring
    rw [hG (reflC w x) j]
    have hrhs : 2 * ∑ k : Fin 4, reflMat w j k * Pk_d (2 * m) k x =
        ∑ k : Fin 4, reflMat w j k * (2 * Pk_d (2 * m) k x) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hrhs]
    simp_rw [hG x]
    let w120 : Fin 120 := ⟨w.val, by omega⟩
    have hw120 : G120_C w120 = V60_C w := by simp [w120, G120_C, G120_Z5, V60_C, w.isLt]
    let e : Fin 120 ≃ Fin 120 :=
      Equiv.ofBijective (fun i => gneg (gmul (gmul w120 (gconj i)) w120))
        (gneg_bijective.comp ((gmul_right_bijective w120).comp ((gmul_left_bijective w120).comp gconj_bijective)))
    have hsum : ∑ i : Fin 120, (qdotC (G120_C i) (reflC w x)) ^ (2 * m - 1) * G120_C i j =
        ∑ i : Fin 120, (qdotC (G120_C i) x) ^ (2 * m - 1) * reflC w (G120_C i) j := by
      refine Fintype.sum_equiv e _ _ fun i => ?_
      have he : G120_C (e i) = reflC w (G120_C i) := by
        change G120_C (gneg (gmul (gmul w120 (gconj i)) w120)) = _
        rw [G120_C_gneg, G120_C_gmul, G120_C_gmul, G120_C_gconj, hw120, ← reflC_eq_qrefl]
      have hback : reflC w (G120_C (e i)) = G120_C i := by rw [he, reflC_invol]
      rw [qdotC_reflC, ← he, hback]
    rw [hsum]
    have hpull : ((2 * m : ℕ) : ℂ) * ∑ i : Fin 120, (qdotC (G120_C i) x) ^ (2 * m - 1) * reflC w (G120_C i) j =
        ∑ k : Fin 4, reflMat w j k * (((2 * m : ℕ) : ℂ) * ∑ i : Fin 120, (qdotC (G120_C i) x) ^ (2 * m - 1) * G120_C i k) := by
      have hexp : ∀ i : Fin 120,
          (qdotC (G120_C i) x) ^ (2 * m - 1) * reflC w (G120_C i) j =
            ∑ k : Fin 4, reflMat w j k * ((qdotC (G120_C i) x) ^ (2 * m - 1) * G120_C i k) := fun i => by
        rw [reflC_eq_mulVec, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      simp_rw [hexp]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    exact hpull
  linear_combination h2 / 2

/-! ### 7. Projective equivalence, `Proj3`, `IsProjSingular`, `IsA1Node`, `IsRealConicalA1Node` -/

/-- Projective equivalence on `ℂ⁴` (we apply it to nonzero vectors). -/
def ProjEq (x y : C4) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∀ i : Fin 4, x i = c * y i

lemma ProjEq.refl (x : C4) : ProjEq x x := ⟨1, one_ne_zero, fun i => by simp⟩

lemma ProjEq.symm {x y : C4} (h : ProjEq x y) : ProjEq y x := by
  rcases h with ⟨c, hc, hxy⟩
  refine ⟨c⁻¹, inv_ne_zero hc, fun i => ?_⟩
  rw [hxy i, inv_mul_cancel_left₀ hc]

lemma ProjEq.trans {x y z : C4} (h1 : ProjEq x y) (h2 : ProjEq y z) : ProjEq x z := by
  rcases h1 with ⟨c1, hc1, h1⟩
  rcases h2 with ⟨c2, hc2, h2⟩
  refine ⟨c1 * c2, mul_ne_zero hc1 hc2, fun i => ?_⟩
  rw [h1 i, h2 i, mul_assoc]

def projSetoid : Setoid C4 where
  r := ProjEq
  iseqv := ⟨ProjEq.refl, ProjEq.symm, ProjEq.trans⟩

/-- Projective points represented as quotient of `ℂ⁴` by nonzero scalar multiplication. -/
abbrev Proj3 := Quotient projSetoid

def mkProj (x : C4) : Proj3 := Quotient.mk projSetoid x

lemma mkProj_eq_iff {x y : C4} : mkProj x = mkProj y ↔ ProjEq x y :=
  Quotient.eq (r := projSetoid)

lemma ProjEq_T_act {u v : Fin 120} {x y : C4} (h : ProjEq x y) :
    ProjEq (T_act u v x) (T_act u v y) := by
  rcases h with ⟨c, hc, hxy⟩
  refine ⟨c, hc, fun i => ?_⟩
  have hfn : x = fun k => c * y k := funext hxy
  rw [hfn, T_act_smul]

/-- Projective singularity of `S20` at a nonzero point `x ∈ ℂ⁴`. -/
def IsProjSingular (x : C4) : Prop :=
  x ≠ 0 ∧ S20 x = 0 ∧ ∀ j : Fin 4, S20_d j x = 0

lemma IsProjSingular_of_ProjEq {x y : C4} (h : ProjEq x y) (hx : IsProjSingular x) :
    IsProjSingular y := by
  rcases h with ⟨c, hc, hxy⟩
  have hfn : x = fun k => c * y k := funext hxy
  rcases hx with ⟨hne, hS, hSd⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hy; apply hne; rw [hfn, hy]; ext i; simp
  · rw [hfn, S20_homog] at hS
    exact (mul_eq_zero.mp hS).resolve_left (pow_ne_zero 20 hc)
  · intro j
    have hj := hSd j
    rw [hfn, S20_d_homog] at hj
    exact (mul_eq_zero.mp hj).resolve_left (pow_ne_zero 19 hc)

lemma IsProjSingular_T_act (u v : Fin 120) {x : C4} (hx : IsProjSingular x) :
    IsProjSingular (T_act u v x) := by
  rcases hx with ⟨hne, hS, hSd⟩
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    apply hne
    have := congrArg (T_act (gconj u) (gconj v)) h0
    rw [T_act_inv] at this
    have hz : T_act (gconj u) (gconj v) 0 = 0 := by
      ext i; rw [T_act_eq_mulVec]; simp
    exact this.trans hz
  · rw [S20_T_act]; exact hS
  · intro j; rw [S20_d_T_act]; simp [hSd]

/-- The 3×3 affine Hessian minor obtained by deleting row `k` and column `k`. -/
noncomputable def affineHess3 (k : Fin 4) (x : C4) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => Hess4 x (k.succAbove i) (k.succAbove j)

/-- Coordinate-free ordinary double point (`A₁` node): singular and `ker(Hess4 x) = span {x}`. -/
def IsA1Node (x : C4) : Prop :=
  IsProjSingular x ∧ ∀ w : C4, (Hess4 x).mulVec w = 0 → ∃ c : ℂ, ∀ i, w i = c * x i

lemma IsA1Node_of_chart0 {x : C4} (hsing : IsProjSingular x) (hx0 : x 0 ≠ 0)
    (hdet : (affineHess3 0 x).det ≠ 0) : IsA1Node x := by
  refine ⟨hsing, fun w hw => ?_⟩
  set c : ℂ := w 0 / x 0
  set z : C4 := fun i => w i - c * x i
  have hz0 : z 0 = 0 := by simp [z, c, div_mul_cancel₀ _ hx0]
  have hHz : (Hess4 x).mulVec z = 0 := by
    ext j
    have hjw : (Hess4 x).mulVec w j = 0 := congrFun hw j
    have hjx : (Hess4 x).mulVec x j = 0 := by
      change ∑ l : Fin 4, S20_dd j l x * x l = 0
      rw [euler_S20_dd, hsing.2.2 j, mul_zero]
    change ∑ l : Fin 4, S20_dd j l x * (w l - c * x l) = 0
    have hsplit : ∑ l : Fin 4, S20_dd j l x * (w l - c * x l) =
        (∑ l : Fin 4, S20_dd j l x * w l) - c * (∑ l : Fin 4, S20_dd j l x * x l) := by
      simp only [Fin.sum_univ_four]; ring
    rw [hsplit]
    change (Hess4 x).mulVec w j - c * (Hess4 x).mulVec x j = 0
    rw [hjw, hjx]; ring
  let z3 : Fin 3 → ℂ := fun i => z (Fin.succAbove 0 i)
  have hM3 : (affineHess3 0 x).mulVec z3 = 0 := by
    ext i
    have hi := congrFun hHz (Fin.succAbove 0 i)
    change ∑ j : Fin 3, S20_dd (Fin.succAbove 0 i) (Fin.succAbove 0 j) x * z (Fin.succAbove 0 j) = 0
    have h4 : ∑ l : Fin 4, S20_dd (Fin.succAbove 0 i) l x * z l =
        S20_dd (Fin.succAbove 0 i) 0 x * z 0 +
          ∑ j : Fin 3, S20_dd (Fin.succAbove 0 i) (Fin.succAbove 0 j) x * z (Fin.succAbove 0 j) := by
      simp [Fin.sum_univ_four, Fin.sum_univ_three, Fin.succAbove]; ring
    change ∑ l : Fin 4, S20_dd (Fin.succAbove 0 i) l x * z l = 0 at hi
    rw [h4, hz0, mul_zero, zero_add] at hi
    exact hi
  have hz3_zero : z3 = 0 := by
    have hinv : IsUnit (affineHess3 0 x).det := isUnit_iff_ne_zero.mpr hdet
    have := congrArg (affineHess3 0 x)⁻¹.mulVec hM3
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hinv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this
  refine ⟨c, fun i => ?_⟩
  fin_cases i
  · exact sub_eq_zero.mp hz0
  · exact sub_eq_zero.mp (congrFun hz3_zero 0)
  · exact sub_eq_zero.mp (congrFun hz3_zero 1)
  · exact sub_eq_zero.mp (congrFun hz3_zero 2)

private lemma exists_mulVec3_eq_zero_of_det_zero (M : Matrix (Fin 3) (Fin 3) ℂ) (hdet : M.det = 0) :
    ∃ y : Fin 3 → ℂ, y ≠ 0 ∧ M.mulVec y = 0 := by
  let col (j : Fin 3) : Fin 3 → ℂ := fun i => M.adjugate i j
  have hmul : ∀ j : Fin 3, M.mulVec (col j) = 0 := fun j => by
    ext i
    have hi := congrFun (congrFun (Matrix.mul_adjugate M) i) j
    rw [hdet, zero_smul] at hi
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, col] using hi
  by_cases hc0 : col 0 ≠ 0
  · exact ⟨col 0, hc0, hmul 0⟩
  by_cases hc1 : col 1 ≠ 0
  · exact ⟨col 1, hc1, hmul 1⟩
  by_cases hc2 : col 2 ≠ 0
  · exact ⟨col 2, hc2, hmul 2⟩
  push_neg at hc0 hc1 hc2
  -- All 2×2 minors vanish: check if M = 0
  by_cases hM0 : ∀ r c : Fin 3, M r c = 0
  · refine ⟨![1, 0, 0], fun h => by have := congrFun h 0; norm_num at this, ?_⟩
    ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hM0]
  push_neg at hM0
  rcases hM0 with ⟨r, c, hrc⟩
  -- Every 2×2 minor vanishes because M.adjugate = 0
  have hadj : ∀ i j : Fin 3, M.adjugate i j = 0 := fun i j => by
    fin_cases j
    · exact congrFun hc0 i
    · exact congrFun hc1 i
    · exact congrFun hc2 i
  have h00 := hadj 0 0; have h01 := hadj 0 1; have h02 := hadj 0 2
  have h10 := hadj 1 0; have h11 := hadj 1 1; have h12 := hadj 1 2
  have h20 := hadj 2 0; have h21 := hadj 2 1; have h22 := hadj 2 2
  simp only [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply,
    Pi.single_apply, Fin.reduceEq, ↓reduceIte] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  have hminor : ∀ r1 r2 c1 c2 : Fin 3, M r1 c1 * M r2 c2 = M r1 c2 * M r2 c1 := by
    intro r1 r2 c1 c2
    have hm01 : ∀ a b : Fin 3, M a 0 * M b 1 = M a 1 * M b 0 := fun a b => by
      fin_cases a <;> fin_cases b <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]
      · ring
      · linear_combination h22
      · linear_combination -h21
      · linear_combination -h22
      · ring
      · linear_combination h20
      · linear_combination h21
      · linear_combination -h20
      · ring
    have hm02 : ∀ a b : Fin 3, M a 0 * M b 2 = M a 2 * M b 0 := fun a b => by
      fin_cases a <;> fin_cases b <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]
      · ring
      · linear_combination -h12
      · linear_combination h11
      · linear_combination h12
      · ring
      · linear_combination -h10
      · linear_combination -h11
      · linear_combination h10
      · ring
    have hm12 : ∀ a b : Fin 3, M a 1 * M b 2 = M a 2 * M b 1 := fun a b => by
      fin_cases a <;> fin_cases b <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]
      · ring
      · linear_combination h02
      · linear_combination -h01
      · linear_combination -h02
      · ring
      · linear_combination h00
      · linear_combination h01
      · linear_combination -h00
      · ring
    fin_cases c1 <;> fin_cases c2
    · rfl
    · exact hm01 r1 r2
    · exact hm02 r1 r2
    · exact (hm01 r1 r2).symm
    · rfl
    · exact hm12 r1 r2
    · exact (hm02 r1 r2).symm
    · exact (hm12 r1 r2).symm
    · rfl
  let c' : Fin 3 := if c = 0 then 1 else 0
  have hcc' : c' ≠ c := by fin_cases c <;> decide
  let y : Fin 3 → ℂ := fun j => if j = c then -M r c' else if j = c' then M r c else 0
  refine ⟨y, ?_, ?_⟩
  · intro hy0
    have := congrFun hy0 c'
    simp [y, hcc'] at this
    exact hrc this
  · ext i
    simp only [Matrix.mulVec, dotProduct, y, Fin.sum_univ_three]
    fin_cases c <;> simp [c']
    · linear_combination -hminor i r 0 1
    · linear_combination hminor i r 0 1
    · linear_combination hminor i r 0 2

/-- Every `IsA1Node` has nonzero 3×3 affine Hessian determinant in EVERY affine chart `x k ≠ 0`. -/
lemma affineHess3_det_ne_zero_of_IsA1Node {x : C4} (ha1 : IsA1Node x) (k : Fin 4) (hxk : x k ≠ 0) :
    (affineHess3 k x).det ≠ 0 := by
  intro hdet
  obtain ⟨y, hy_ne, hMy⟩ := exists_mulVec3_eq_zero_of_det_zero (affineHess3 k x) hdet
  let w' : C4 := fun l => ∑ i : Fin 3, if k.succAbove i = l then y i else 0
  have hw'_k : w' k = 0 := by
    simp [w', Fin.succAbove_ne]
  have hw'_succ : ∀ i : Fin 3, w' (k.succAbove i) = y i := by
    intro i
    simp [w', (Fin.succAbove_right_injective).eq_iff]
  have hHw'_ne : ∀ i : Fin 3, (Hess4 x).mulVec w' (k.succAbove i) = 0 := by
    intro i
    change ∑ l : Fin 4, S20_dd (k.succAbove i) l x * w' l = 0
    rw [Fin.sum_univ_succAbove _ k, hw'_k, mul_zero, zero_add]
    simp_rw [hw'_succ]
    exact congrFun hMy i
  have hHw'_k : (Hess4 x).mulVec w' k = 0 := by
    have htot : ∑ l : Fin 4, x l * (Hess4 x).mulVec w' l = 0 := by
      have hswap : ∑ l : Fin 4, x l * (Hess4 x).mulVec w' l =
          ∑ m : Fin 4, w' m * (∑ l : Fin 4, S20_dd m l x * x l) := by
        simp only [Matrix.mulVec, dotProduct, Hess4, Fin.sum_univ_four]
        simp only [S20_dd_symm]
        ring
      rw [hswap]
      have h0 : ∀ m : Fin 4, ∑ l : Fin 4, S20_dd m l x * x l = 0 := fun m => by
        rw [euler_S20_dd, ha1.1.2.2 m, mul_zero]
      simp [h0]
    rw [Fin.sum_univ_succAbove _ k] at htot
    simp_rw [hHw'_ne, mul_zero, Finset.sum_const_zero, add_zero] at htot
    exact (mul_eq_zero.mp htot).resolve_left hxk
  have hHw' : (Hess4 x).mulVec w' = 0 := by
    ext l
    by_cases hl : l = k
    · subst hl; exact hHw'_k
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hl
      exact hHw'_ne i
  obtain ⟨c, hc⟩ := ha1.2 w' hHw'
  have hc0 : c = 0 := by
    have hk0 := hc k
    rw [hw'_k] at hk0
    exact (mul_eq_zero.mp hk0.symm).resolve_right hxk
  apply hy_ne
  ext i
  rw [← hw'_succ i, hc (k.succAbove i), hc0, zero_mul]
  rfl

lemma IsA1Node_of_ProjEq {x y : C4} (h : ProjEq x y) (hx : IsA1Node x) : IsA1Node y := by
  refine ⟨IsProjSingular_of_ProjEq h hx.1, fun w hw => ?_⟩
  rcases h with ⟨c, hc, hxy⟩
  have hfn : x = fun k => c * y k := funext hxy
  have hHxw : (Hess4 x).mulVec w = 0 := by
    ext j
    change ∑ l : Fin 4, S20_dd j l x * w l = 0
    rw [hfn]
    simp_rw [S20_dd_homog, mul_assoc, ← Finset.mul_sum]
    have hj : ∑ l : Fin 4, S20_dd j l y * w l = 0 := congrFun hw j
    rw [hj, mul_zero]
  obtain ⟨d, hd⟩ := hx.2 w hHxw
  exact ⟨d * c, fun i => by rw [hd i, hxy i]; ring⟩

lemma IsA1Node_T_act (u v : Fin 120) {x : C4} (hx : IsA1Node x) :
    IsA1Node (T_act u v x) := by
  refine ⟨IsProjSingular_T_act u v hx.1, fun w hw => ?_⟩
  rw [Hess4_T_act] at hw
  have hmul : (T_mat u v)ᵀ.mulVec ((T_mat u v * Hess4 x * (T_mat u v)ᵀ).mulVec w) = 0 := by
    rw [hw, Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, T_mat_transpose_mul, Matrix.one_mul] at hmul
  have hker : (Hess4 x).mulVec ((T_mat u v)ᵀ.mulVec w) = 0 := by
    simpa [Matrix.mulVec_mulVec] using hmul
  obtain ⟨c, hc⟩ := hx.2 ((T_mat u v)ᵀ.mulVec w) hker
  refine ⟨c, fun i => ?_⟩
  have hw_rec : w = (T_mat u v).mulVec ((T_mat u v)ᵀ.mulVec w) := by
    rw [Matrix.mulVec_mulVec, T_mat_mul_transpose, Matrix.one_mulVec]
  rw [hw_rec]
  change ∑ j : Fin 4, T_mat u v i j * ((T_mat u v)ᵀ.mulVec w j) = c * T_act u v x i
  simp_rw [hc, T_act_eq_mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Real Hessian bilinear form `v₁ᵀ H(pR) v₂` (evaluated as a real number via `Complex.re`). -/
noncomputable def hessBilinR (pR v1 v2 : R4) : ℝ :=
  (∑ i : Fin 4, ∑ j : Fin 4, (v1 i : ℂ) * S20_dd i j (toC4 pR) * (v2 j : ℂ)).re

lemma hessBilinR_T_actR (u v : Fin 120) (pR v1 v2 : R4) :
    hessBilinR (T_actR u v pR) (T_actR u v v1) (T_actR u v v2) = hessBilinR pR v1 v2 := by
  unfold hessBilinR
  apply congrArg Complex.re
  have hmat : ∀ a b : C4,
      (∑ i : Fin 4, ∑ j : Fin 4, T_act u v a i * S20_dd i j (T_act u v (toC4 pR)) * T_act u v b j) =
      (∑ i : Fin 4, ∑ j : Fin 4, a i * S20_dd i j (toC4 pR) * b j) := by
    intro a b
    have hL : (∑ i : Fin 4, ∑ j : Fin 4, T_act u v a i * S20_dd i j (T_act u v (toC4 pR)) * T_act u v b j) =
        dotProduct (T_act u v a) ((Hess4 (T_act u v (toC4 pR))).mulVec (T_act u v b)) := by
      simp only [dotProduct, Matrix.mulVec, Hess4, Fin.sum_univ_four]; ring
    have hR : (∑ i : Fin 4, ∑ j : Fin 4, a i * S20_dd i j (toC4 pR) * b j) =
        dotProduct a ((Hess4 (toC4 pR)).mulVec b) := by
      simp only [dotProduct, Matrix.mulVec, Hess4, Fin.sum_univ_four]; ring
    rw [hL, hR, Hess4_T_act]
    have hb : T_act u v b = (T_mat u v).mulVec b := funext (T_act_eq_mulVec u v b)
    have hstep : (T_mat u v * Hess4 (toC4 pR) * (T_mat u v)ᵀ).mulVec (T_act u v b) =
        T_act u v ((Hess4 (toC4 pR)).mulVec b) := by
      rw [hb, Matrix.mulVec_mulVec, Matrix.mul_assoc (T_mat u v * Hess4 (toC4 pR)),
        T_mat_transpose_mul, Matrix.mul_one, ← Matrix.mulVec_mulVec]
      exact (funext (T_act_eq_mulVec u v _)).symm
    rw [hstep]
    simpa [dotProduct, qdotC, Fin.sum_univ_four] using qdotC_T_act_both u v a ((Hess4 (toC4 pR)).mulVec b)
  have h1 := hmat (toC4 v1) (toC4 v2)
  rw [← toC4_T_actR, ← toC4_T_actR, ← toC4_T_actR] at h1
  exact h1

/-- Real conical `A₁` node: real representative `pR`, `IsA1Node`, and real Hessian signature `(2, 1)`
    witnessed by three `H`-orthogonal real directions `(v1, v2, v3)` with `(+, +, -)` quadratic values. -/
def IsRealConicalA1Node (x : C4) : Prop :=
  IsA1Node x ∧ ∃ pR : R4, ProjEq x (toC4 pR) ∧
    ∃ v1 v2 v3 : R4,
      hessBilinR pR v1 v1 > 0 ∧ hessBilinR pR v2 v2 > 0 ∧ hessBilinR pR v3 v3 < 0 ∧
      hessBilinR pR v1 v2 = 0 ∧ hessBilinR pR v1 v3 = 0 ∧ hessBilinR pR v2 v3 = 0

lemma IsRealConicalA1Node_of_ProjEq {x y : C4} (h : ProjEq x y) (hx : IsRealConicalA1Node x) :
    IsRealConicalA1Node y := by
  rcases hx with ⟨ha1, pR, hpR, v1, v2, v3, hv⟩
  exact ⟨IsA1Node_of_ProjEq h ha1, pR, h.symm.trans hpR, v1, v2, v3, hv⟩

private lemma conical_transport {f : R4 → R4 → R4 → ℝ} {T : R4 → R4}
    (hf : ∀ p a b, f (T p) (T a) (T b) = f p a b)
    {p v1 v2 v3 : R4}
    (h : f p v1 v1 > 0 ∧ f p v2 v2 > 0 ∧ f p v3 v3 < 0 ∧
         f p v1 v2 = 0 ∧ f p v1 v3 = 0 ∧ f p v2 v3 = 0) :
    f (T p) (T v1) (T v1) > 0 ∧ f (T p) (T v2) (T v2) > 0 ∧ f (T p) (T v3) (T v3) < 0 ∧
    f (T p) (T v1) (T v2) = 0 ∧ f (T p) (T v1) (T v3) = 0 ∧ f (T p) (T v2) (T v3) = 0 := by
  rcases h with ⟨h1, h2, h3, h12, h13, h23⟩
  rw [hf, hf, hf, hf, hf, hf]
  exact ⟨h1, h2, h3, h12, h13, h23⟩

lemma IsRealConicalA1Node_T_act (u v : Fin 120) {x : C4} (hx : IsRealConicalA1Node x) :
    IsRealConicalA1Node (T_act u v x) := by
  rcases hx with ⟨ha1, pR, hpR, v1, v2, v3, hv⟩
  exact ⟨IsA1Node_T_act u v ha1, T_actR u v pR,
    Eq.mp (congrArg (ProjEq (T_act u v x)) (toC4_T_actR u v pR).symm) (ProjEq_T_act (u := u) (v := v) hpR),
    T_actR u v v1, T_actR u v v2, T_actR u v v3,
    conical_transport (hessBilinR_T_actR u v) hv⟩

/-- Projective predicates well-defined on `Proj3`. -/
def Proj3.IsA1Node : Proj3 → Prop :=
  Quotient.lift Icosic3000.IsA1Node fun _ _ h => propext ⟨IsA1Node_of_ProjEq h, IsA1Node_of_ProjEq h.symm⟩

def Proj3.IsRealConicalA1Node : Proj3 → Prop :=
  Quotient.lift Icosic3000.IsRealConicalA1Node
    fun _ _ h => propext ⟨IsRealConicalA1Node_of_ProjEq h, IsRealConicalA1Node_of_ProjEq h.symm⟩

end Icosic3000
