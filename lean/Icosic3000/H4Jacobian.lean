import Icosic3000.Surface
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Finite.Basic

/-!
# Step 1 of Global Completeness: `H₄` Chevalley–Shephard–Todd Reduction to `{x₄ = 0}`

This module proves that every projective singular point `x ∈ ℂ⁴ \ {0}` of `S₂₀` lies on at least
one of the 60 reflection hyperplanes `w · x = 0` (`w ∈ V60`), and is therefore mapped into `{x₄ = 0}`
by a single left-multiplication `x ↦ (k w̄) x` in `2I ⊂ 2I × 2I`.

The proof uses a clean, expansion-free univariate polynomial argument on `J_H4 = det J(I₂, P₁₂, P₂₀, P₃₀)`:
1. Exact `ℤ[√5]` 1-point evaluation at `y₀ = (1, 2, 3, 5)` shows `det J_H4(y₀) ≠ 0` and `w · y₀ ≠ 0`.
2. Reflection anti-symmetry `det J_H4(r_w x) = -det J_H4(x)` gives `w · x = 0 → det J_H4(x) = 0`.
3. If `w · x ≠ 0` for all `w ∈ V60` yet `det J_H4(x) = 0`, a generic point `y` on the rational curve
   `s ↦ (1 + s, 2 + s², 3 + s³, 5 + s⁴)` produces a univariate polynomial `Q(u) = det J_H4(x + u y)`
   of degree `≤ 60` with 61 pairwise distinct roots `{0} ∪ {-w·x / w·y}`, forcing `Q = 0` and hence
   `det J_H4(y) = 0`, a contradiction.
-/

namespace Icosic3000

set_option maxRecDepth 8192

open Complex Matrix Polynomial BigOperators

/-! ### 1. The `H₄` Jacobian matrix and its basic properties -/

noncomputable def J_H4_mat (x : C4) : Matrix (Fin 4) (Fin 4) ℂ
  | 0, j => I2_d j x
  | 1, j => P12_d j x
  | 2, j => P20_d j x
  | 3, j => P30_d j x

lemma J_H4_mat_smul (c : ℂ) (x : C4) :
    (J_H4_mat (fun i => c * x i)).det = c ^ 60 * (J_H4_mat x).det := by
  let scale : Fin 4 → ℂ := ![c, c ^ 11, c ^ 19, c ^ 29]
  have hrow : J_H4_mat (fun i => c * x i) = Matrix.diagonal scale * J_H4_mat x := by
    ext r j
    rw [Matrix.diagonal_mul]
    fin_cases r
    · simp [J_H4_mat, scale, I2_d]; ring
    · simp [J_H4_mat, scale, P12_d, Pk_d_homog 12 (by omega)]
    · simp [J_H4_mat, scale, P20_d, Pk_d_homog 20 (by omega)]
    · simp [J_H4_mat, scale, P30_d, Pk_d_homog 30 (by omega)]
  rw [hrow, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_four]
  dsimp [scale]
  ring

lemma J_H4_mat_reflC (w : Fin 60) (x : C4) :
    J_H4_mat (reflC w x) = J_H4_mat x * (reflMat w)ᵀ := by
  ext r j
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  fin_cases r
  · simp only [J_H4_mat]; rw [I2_d_reflC]; refine Finset.sum_congr rfl fun k _ => by ring
  · simp only [J_H4_mat, P12_d]; rw [Pk_d_even_reflC 6 (by omega)]; refine Finset.sum_congr rfl fun k _ => by ring
  · simp only [J_H4_mat, P20_d]; rw [Pk_d_even_reflC 10 (by omega)]; refine Finset.sum_congr rfl fun k _ => by ring
  · simp only [J_H4_mat, P30_d]; rw [Pk_d_even_reflC 15 (by omega)]; refine Finset.sum_congr rfl fun k _ => by ring

lemma J_H4_det_reflC (w : Fin 60) (x : C4) :
    (J_H4_mat (reflC w x)).det = -(J_H4_mat x).det := by
  rw [J_H4_mat_reflC, Matrix.det_mul, Matrix.det_transpose, reflMat_det]
  ring

lemma J_H4_det_eq_zero_of_mirror (w : Fin 60) (x : C4) (h : qdotC (V60_C w) x = 0) :
    (J_H4_mat x).det = 0 := by
  have h1 := J_H4_det_reflC w x
  rw [reflC_on_mirror w x h] at h1
  linear_combination h1 / 2

/-- Singular points of `S₂₀` have vanishing `H₄` Jacobian determinant. -/
lemma J_H4_det_eq_zero_of_singular {x : C4} (hx : IsProjSingular x) :
    (J_H4_mat x).det = 0 := by
  -- Row 2 (P20_d) is a linear combination of row 0 (I2_d) and row 1 (P12_d)
  let a : ℂ := -(c2_val * 10 * (I2 x) ^ 9 - c1_val * 4 * P12 x * (I2 x) ^ 3)
  let b : ℂ := c1_val * (I2 x) ^ 4
  have hdep : ∀ j : Fin 4, J_H4_mat x 2 j = a * J_H4_mat x 0 j + b * J_H4_mat x 1 j := by
    intro j
    have h0 := hx.2.2 j
    unfold S20_d at h0
    simp only [J_H4_mat, I2_d, a, b]
    linear_combination h0
  rw [det_fin_four]
  simp only [hdep 0, hdep 1, hdep 2, hdep 3]
  ring

/-! ### 2. Exact `ℤ[√5]` 1-point nonvanishing certificate at `y₀ = (1, 2, 3, 5)` -/

def y0_C : C4
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 5

private def y0_dot_Z5 (i : Fin 60) : Z5 :=
  let w := V60_Z5 i
  w.c0 + Z5.smul 2 w.c1 + Z5.smul 3 w.c2 + Z5.smul 5 w.c3

private lemma y0_dot_Z5_toC (i : Fin 60) :
    (y0_dot_Z5 i).toC / 4 = qdotC (V60_C i) y0_C := by
  unfold y0_dot_Z5 qdotC V60_C y0_C
  simp only [Q4Z5.toC4_eq, Q4Z5.coord, Z5.toC_add, Z5.toC_smul]
  push_cast; ring

private lemma y0_dot_Z5_ne_zero (i : Fin 60) : y0_dot_Z5 i ≠ 0 := by
  revert i; decide

lemma y0_mirror_ne_zero (i : Fin 60) : qdotC (V60_C i) y0_C ≠ 0 := by
  rw [← y0_dot_Z5_toC]
  intro h
  have h0 : (y0_dot_Z5 i).toC = 0 := by linear_combination 4 * h
  exact y0_dot_Z5_ne_zero i ((Z5.toC_eq_zero_iff _).mp h0)

private def sum_pow_d_Z5 (k : ℕ) (j : Fin 4) : Z5 :=
  (List.finRange 60).foldl (fun acc i => acc + (y0_dot_Z5 i).pow (k - 1) * (V60_Z5 i).coord j) 0

private lemma sum_pow_d_Z5_toC (k : ℕ) (hk : 1 ≤ k) (j : Fin 4) :
    (sum_pow_d_Z5 k j).toC = (4 : ℂ) ^ k * ∑ i : Fin 60, (qdotC (V60_C i) y0_C) ^ (k - 1) * V60_C i j := by
  have hfold : ∀ (l : List (Fin 60)) (init : Z5),
      (l.foldl (fun acc i => acc + (y0_dot_Z5 i).pow (k - 1) * (V60_Z5 i).coord j) init).toC =
        init.toC + (l.map (fun i => ((y0_dot_Z5 i).pow (k - 1) * (V60_Z5 i).coord j).toC)).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons hd tl ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Z5.toC_add]
      ring
  unfold sum_pow_d_Z5
  rw [hfold, Z5.toC_zero, zero_add]
  have hlist : ((List.finRange 60).map (fun i => ((y0_dot_Z5 i).pow (k - 1) * (V60_Z5 i).coord j).toC)).sum =
      ∑ i : Fin 60, ((y0_dot_Z5 i).pow (k - 1) * (V60_Z5 i).coord j).toC := by
    rw [← Fin.sum_univ_def]
  rw [hlist, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Z5.toC_mul, Z5.toC_pow, ← y0_dot_Z5_toC i]
  have hcoord : ((V60_Z5 i).coord j).toC = 4 * V60_C i j := by
    rw [V60_C, Q4Z5.toC4_eq]; ring
  rw [hcoord, div_pow]
  have hk1 : (4 : ℂ) ^ k = (4 : ℂ) ^ (k - 1) * 4 := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  rw [hk1]
  have h4ne : (4 : ℂ) ^ (k - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [h4ne]

private def J_H4_y0_Z5 (r j : Fin 4) : Z5 :=
  match r with
  | 0 => match j with | 0 => ⟨2, 0⟩ | 1 => ⟨4, 0⟩ | 2 => ⟨6, 0⟩ | 3 => ⟨10, 0⟩
  | 1 => Z5.smul 12 (sum_pow_d_Z5 12 j)
  | 2 => Z5.smul 20 (sum_pow_d_Z5 20 j)
  | 3 => Z5.smul 30 (sum_pow_d_Z5 30 j)

private def det4_Z5 (M : Fin 4 → Fin 4 → Z5) : Z5 :=
  let det3 (a b c : Fin 4) :=
    M 1 a * (M 2 b * M 3 c - M 2 c * M 3 b)
    - M 1 b * (M 2 a * M 3 c - M 2 c * M 3 a)
    + M 1 c * (M 2 a * M 3 b - M 2 b * M 3 a)
  M 0 0 * det3 1 2 3 - M 0 1 * det3 0 2 3 + M 0 2 * det3 0 1 3 - M 0 3 * det3 0 1 2

private lemma det4_Z5_y0_ne_zero : det4_Z5 J_H4_y0_Z5 ≠ 0 := by decide

lemma J_H4_det_y0_ne_zero : (J_H4_mat y0_C).det ≠ 0 := by
  have hdet_toC : (det4_Z5 J_H4_y0_Z5).toC = (4 : ℂ) ^ 62 * (J_H4_mat y0_C).det := by
    have hr0 : ∀ j : Fin 4, (J_H4_y0_Z5 0 j).toC = J_H4_mat y0_C 0 j := fun j => by
      fin_cases j <;> simp [J_H4_y0_Z5, J_H4_mat, I2_d, y0_C, Z5.toC, Z5.toR] <;> norm_num
    have hr1 : ∀ j : Fin 4, (J_H4_y0_Z5 1 j).toC = (4 : ℂ) ^ 12 * J_H4_mat y0_C 1 j := fun j => by
      simp only [J_H4_y0_Z5, J_H4_mat, P12_d, Pk_d, Z5.toC_smul, sum_pow_d_Z5_toC 12 (by omega)]
      push_cast; ring
    have hr2 : ∀ j : Fin 4, (J_H4_y0_Z5 2 j).toC = (4 : ℂ) ^ 20 * J_H4_mat y0_C 2 j := fun j => by
      simp only [J_H4_y0_Z5, J_H4_mat, P20_d, Pk_d, Z5.toC_smul, sum_pow_d_Z5_toC 20 (by omega)]
      push_cast; ring
    have hr3 : ∀ j : Fin 4, (J_H4_y0_Z5 3 j).toC = (4 : ℂ) ^ 30 * J_H4_mat y0_C 3 j := fun j => by
      simp only [J_H4_y0_Z5, J_H4_mat, P30_d, Pk_d, Z5.toC_smul, sum_pow_d_Z5_toC 30 (by omega)]
      push_cast; ring
    rw [det_fin_four]
    unfold det4_Z5
    simp only [Z5.toC_add, Z5.toC_sub, Z5.toC_mul, hr0, hr1, hr2, hr3]
    ring
  intro h0
  rw [h0, mul_zero] at hdet_toC
  exact det4_Z5_y0_ne_zero ((Z5.toC_eq_zero_iff _).mp hdet_toC)

/-! ### 3. Univariate polynomial Chevalley–Shephard–Todd proof for `H₄` -/

/-- Determinant of a 4×4 matrix of univariate polynomials evaluated along a curve `p : Fin 4 → ℂ[X]`. -/
noncomputable def J_H4_mat_poly (p : Fin 4 → Polynomial ℂ) : Matrix (Fin 4) (Fin 4) (Polynomial ℂ)
  | 0, j => C 2 * p j
  | 1, j => C 12 * ∑ i : Fin 60, (∑ m : Fin 4, C (V60_C i m) * p m) ^ 11 * C (V60_C i j)
  | 2, j => C 20 * ∑ i : Fin 60, (∑ m : Fin 4, C (V60_C i m) * p m) ^ 19 * C (V60_C i j)
  | 3, j => C 30 * ∑ i : Fin 60, (∑ m : Fin 4, C (V60_C i m) * p m) ^ 29 * C (V60_C i j)

private lemma eval_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (t : ℂ) :
    (∑ i ∈ s, f i).eval t = ∑ i ∈ s, (f i).eval t := by
  change (Polynomial.evalRingHom t) (∑ i ∈ s, f i) = ∑ i ∈ s, (Polynomial.evalRingHom t) (f i)
  exact map_sum (Polynomial.evalRingHom t) f s

lemma eval_J_H4_mat_poly (p : Fin 4 → Polynomial ℂ) (t : ℂ) :
    (J_H4_mat_poly p).det.eval t = (J_H4_mat (fun i => (p i).eval t)).det := by
  have hmap : (J_H4_mat_poly p).det.eval t =
      ((J_H4_mat_poly p).map (Polynomial.evalRingHom t)).det := by
    exact RingHom.map_det (Polynomial.evalRingHom t) (J_H4_mat_poly p)
  rw [hmap]
  congr 1
  ext r j
  fin_cases r <;>
    simp [J_H4_mat_poly, J_H4_mat, I2_d, P12_d, P20_d, P30_d, Pk_d, qdotC,
      Fin.sum_univ_four, eval_finset_sum_poly]

private lemma natDegree_linear_combo_le_one (a b : C4) (w : C4) :
    (∑ m : Fin 4, C (w m) * (C (a m) + C (b m) * X)).natDegree ≤ 1 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ => ?_
  calc (C (w m) * (C (a m) + C (b m) * X)).natDegree
      ≤ (C (w m)).natDegree + (C (a m) + C (b m) * X).natDegree := Polynomial.natDegree_mul_le
    _ = 0 + (C (a m) + C (b m) * X).natDegree := by simp
    _ ≤ (C (a m)).natDegree ⊔ (C (b m) * X).natDegree := by simpa using Polynomial.natDegree_add_le _ _
    _ ≤ 1 := by
      refine max_le (by simp) ?_
      calc (C (b m) * X).natDegree ≤ (C (b m)).natDegree + X.natDegree := Polynomial.natDegree_mul_le
        _ ≤ 0 + 1 := by simp
        _ = 1 := by omega

lemma natDegree_J_H4_line_le (a b : C4) :
    (J_H4_mat_poly (fun m => C (a m) + C (b m) * X)).det.natDegree ≤ 60 := by
  let p : Fin 4 → Polynomial ℂ := fun m => C (a m) + C (b m) * X
  have hp : ∀ m, (p m).natDegree ≤ 1 := fun m => by
    calc (C (a m) + C (b m) * X).natDegree
        ≤ (C (a m)).natDegree ⊔ (C (b m) * X).natDegree := Polynomial.natDegree_add_le _ _
      _ ≤ 1 := max_le (by simp) (le_trans Polynomial.natDegree_mul_le (by simp))
  have hrow : ∀ r j : Fin 4, (J_H4_mat_poly p r j).natDegree ≤ ![1, 11, 19, 29] r := by
    intro r j
    fin_cases r
    · change (J_H4_mat_poly p 0 j).natDegree ≤ 1
      simp only [J_H4_mat_poly]
      exact le_trans Polynomial.natDegree_mul_le (by simpa using hp j)
    · change (J_H4_mat_poly p 1 j).natDegree ≤ 11
      simp only [J_H4_mat_poly]
      refine le_trans Polynomial.natDegree_mul_le ?_
      simp only [natDegree_C, zero_add]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      refine le_trans Polynomial.natDegree_mul_le ?_
      simp only [natDegree_C, add_zero]
      exact le_trans Polynomial.natDegree_pow_le (by dsimp only [p]; have := natDegree_linear_combo_le_one a b (V60_C i); omega)
    · change (J_H4_mat_poly p 2 j).natDegree ≤ 19
      simp only [J_H4_mat_poly]
      refine le_trans Polynomial.natDegree_mul_le ?_
      simp only [natDegree_C, zero_add]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      refine le_trans Polynomial.natDegree_mul_le ?_
      simp only [natDegree_C, add_zero]
      exact le_trans Polynomial.natDegree_pow_le (by dsimp only [p]; have := natDegree_linear_combo_le_one a b (V60_C i); omega)
    · change (J_H4_mat_poly p 3 j).natDegree ≤ 29
      simp only [J_H4_mat_poly]
      refine le_trans Polynomial.natDegree_mul_le ?_
      simp only [natDegree_C, zero_add]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      refine le_trans Polynomial.natDegree_mul_le ?_
      simp only [natDegree_C, add_zero]
      exact le_trans Polynomial.natDegree_pow_le (by dsimp only [p]; have := natDegree_linear_combo_le_one a b (V60_C i); omega)
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  calc (Equiv.Perm.sign σ • ∏ r : Fin 4, J_H4_mat_poly p (σ r) r).natDegree
      ≤ (∏ r : Fin 4, J_H4_mat_poly p (σ r) r).natDegree := by
        cases Int.units_eq_one_or (Equiv.Perm.sign σ) with
        | inl h => simp [h]
        | inr h => simp [h]
    _ ≤ ∑ r : Fin 4, (J_H4_mat_poly p (σ r) r).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ r : Fin 4, (![1, 11, 19, 29] : Fin 4 → ℕ) (σ r) := Finset.sum_le_sum fun r _ => hrow (σ r) r
    _ = ∑ r : Fin 4, (![1, 11, 19, 29] : Fin 4 → ℕ) r := Equiv.sum_comp σ _
    _ = 60 := by decide

private noncomputable def yCurvePoly : Fin 4 → Polynomial ℂ
  | 0 => C (y0_C 0) + X
  | 1 => C (y0_C 1) + X ^ 2
  | 2 => C (y0_C 2) + X ^ 3
  | 3 => C (y0_C 3) + X ^ 4

private lemma yCurvePoly_eval_zero (m : Fin 4) : (yCurvePoly m).eval 0 = y0_C m := by
  fin_cases m <;> simp [yCurvePoly]

private lemma coeff_yCurvePoly_linear (v : C4) (j : Fin 4) :
    (∑ m : Fin 4, C (v m) * yCurvePoly m).coeff (j.val + 1) = v j := by
  fin_cases j <;>
    simp [Fin.sum_univ_four, yCurvePoly, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_C]

/-- **Chevalley–Shephard–Todd Theorem for `H₄`:** vanishing of `det J(I₂, P₁₂, P₂₀, P₃₀)`
    forces `x` onto at least one of the 60 reflection mirrors `w · x = 0`. -/
theorem det_J_H4_eq_zero_imp_mirror {x : C4} (hdet : (J_H4_mat x).det = 0) :
    ∃ w : Fin 60, qdotC (V60_C w) x = 0 := by
  by_contra hno
  push_neg at hno
  -- Step 1: Collect the finite set of "bad" parameters s ∈ ℂ along yCurvePoly
  let P_det : Polynomial ℂ := (J_H4_mat_poly yCurvePoly).det
  have hP_det_ne : P_det ≠ 0 := by
    intro h0
    have he := congrArg (fun q => Polynomial.eval 0 q) h0
    rw [eval_J_H4_mat_poly] at he
    have hy : (fun i => (yCurvePoly i).eval 0) = y0_C := funext yCurvePoly_eval_zero
    rw [hy, eval_zero] at he
    exact J_H4_det_y0_ne_zero he
  let P_mir : Fin 60 → Polynomial ℂ := fun w => ∑ m : Fin 4, C (V60_C w m) * yCurvePoly m
  have hP_mir_ne : ∀ w : Fin 60, P_mir w ≠ 0 := fun w h0 => by
    have he := congrArg (fun q => Polynomial.eval 0 q) h0
    simp only [P_mir, eval_finset_sum_poly, eval_mul, eval_C, yCurvePoly_eval_zero, eval_zero] at he
    have hq : ∑ m : Fin 4, V60_C w m * y0_C m = qdotC (V60_C w) y0_C := by
      simp [Fin.sum_univ_four, qdotC]
    rw [hq] at he
    exact y0_mirror_ne_zero w he
  let P_pair : Fin 60 → Fin 60 → Polynomial ℂ := fun w1 w2 =>
    ∑ m : Fin 4, C (qdotC (V60_C w1) x * V60_C w2 m - qdotC (V60_C w2) x * V60_C w1 m) * yCurvePoly m
  have hP_pair_ne : ∀ w1 w2 : Fin 60, w1 ≠ w2 → P_pair w1 w2 ≠ 0 := by
    intro w1 w2 hne h0
    have hcoeff : ∀ j : Fin 4,
        qdotC (V60_C w1) x * V60_C w2 j - qdotC (V60_C w2) x * V60_C w1 j = 0 := by
      intro j
      have hc := congrArg (fun q : Polynomial ℂ => q.coeff (j.val + 1)) h0
      rw [coeff_yCurvePoly_linear, coeff_zero] at hc
      exact hc
    apply V60_pairwise_noncollinear w2 w1 hne.symm
    refine ⟨qdotC (V60_C w2) x / qdotC (V60_C w1) x, fun j => ?_⟩
    have hj := hcoeff j
    have h1ne := hno w1
    field_simp [h1ne]
    linear_combination hj
  -- Form the finite union of all roots in ℂ
  have : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective
  let badFinset : Finset ℂ :=
    P_det.roots.toFinset
      ∪ Finset.univ.biUnion (fun w : Fin 60 => (P_mir w).roots.toFinset)
      ∪ Finset.univ.biUnion (fun p : Fin 60 × Fin 60 =>
          if p.1 ≠ p.2 then (P_pair p.1 p.2).roots.toFinset else ∅)
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset badFinset
  have hs_det : P_det.eval s ≠ 0 := by
    intro h0
    apply hs
    simp only [badFinset, Finset.mem_union, Multiset.mem_toFinset, Polynomial.mem_roots hP_det_ne]
    left; left; exact h0
  have hs_mir : ∀ w : Fin 60, (P_mir w).eval s ≠ 0 := by
    intro w h0
    apply hs
    simp only [badFinset, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Multiset.mem_toFinset]
    left; right; exact ⟨w, (Polynomial.mem_roots (hP_mir_ne w)).mpr h0⟩
  have hs_pair : ∀ w1 w2 : Fin 60, w1 ≠ w2 → (P_pair w1 w2).eval s ≠ 0 := by
    intro w1 w2 hne h0
    apply hs
    simp only [badFinset, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    right; refine ⟨(w1, w2), ?_⟩
    simp [hne, Multiset.mem_toFinset, Polynomial.mem_roots (hP_pair_ne w1 w2 hne), h0]
  -- Step 2: Set y = yCurvePoly(s) and form Q(u) = det J_H4(x + u y)
  let y : C4 := fun m => (yCurvePoly m).eval s
  have hy_det : (J_H4_mat y).det ≠ 0 := by
    simpa [P_det, eval_J_H4_mat_poly, y] using hs_det
  have hy_mir : ∀ w : Fin 60, qdotC (V60_C w) y ≠ 0 := fun w => by
    simpa [P_mir, eval_finset_sum_poly, y, qdotC, Fin.sum_univ_four] using hs_mir w
  have hy_pair : ∀ w1 w2 : Fin 60, w1 ≠ w2 →
      qdotC (V60_C w1) x * qdotC (V60_C w2) y ≠ qdotC (V60_C w2) x * qdotC (V60_C w1) y := by
    intro w1 w2 hne heq
    apply hs_pair w1 w2 hne
    simp only [P_pair, eval_finset_sum_poly, eval_mul, eval_C]
    have hexp : ∑ m : Fin 4,
        (qdotC (V60_C w1) x * V60_C w2 m - qdotC (V60_C w2) x * V60_C w1 m) * y m =
        qdotC (V60_C w1) x * qdotC (V60_C w2) y - qdotC (V60_C w2) x * qdotC (V60_C w1) y := by
      simp [Fin.sum_univ_four, qdotC]; ring
    change ∑ m : Fin 4,
        (qdotC (V60_C w1) x * V60_C w2 m - qdotC (V60_C w2) x * V60_C w1 m) * y m = 0
    rw [hexp, heq, sub_self]
  let Q : Polynomial ℂ := (J_H4_mat_poly (fun m => C (x m) + C (y m) * X)).det
  have hQ_eval : ∀ u : ℂ, Q.eval u = (J_H4_mat (fun m => x m + u * y m)).det := by
    intro u
    rw [eval_J_H4_mat_poly]
    exact congrArg (fun z => (J_H4_mat z).det) (funext fun m => by simp only [eval_add, eval_mul, eval_C, eval_X]; ring)
  have hQ_deg : Q.natDegree ≤ 60 := natDegree_J_H4_line_le x y
  -- Step 3: Q has 61 pairwise distinct roots {0} ∪ {-w·x / w·y}
  let uRoot : Fin 60 → ℂ := fun w => -qdotC (V60_C w) x / qdotC (V60_C w) y
  have huRoot_ne0 : ∀ w : Fin 60, uRoot w ≠ 0 := fun w =>
    div_ne_zero (neg_ne_zero.mpr (hno w)) (hy_mir w)
  have huRoot_inj : Function.Injective uRoot := by
    intro w1 w2 h
    by_contra hne
    apply hy_pair w1 w2 hne
    have h1 := hy_mir w1
    have h2 := hy_mir w2
    unfold uRoot at h
    have hcross : (-qdotC (V60_C w1) x) * qdotC (V60_C w2) y =
        (-qdotC (V60_C w2) x) * qdotC (V60_C w1) y := by
      exact (div_eq_div_iff h1 h2).mp h
    linear_combination -hcross
  have hQ_root_0 : Q.eval 0 = 0 := by
    rw [hQ_eval]; simpa using hdet
  have hQ_root_w : ∀ w : Fin 60, Q.eval (uRoot w) = 0 := by
    intro w
    rw [hQ_eval]
    apply J_H4_det_eq_zero_of_mirror w
    have hlin : qdotC (V60_C w) (fun m => x m + uRoot w * y m) =
        qdotC (V60_C w) x + uRoot w * qdotC (V60_C w) y := by
      simp [qdotC]; ring
    rw [hlin]
    unfold uRoot
    rw [div_mul_cancel₀ _ (hy_mir w)]
    ring
  -- Step 4: Force Q = 0 since 61 > 60 ≥ Q.natDegree
  have hQ_zero : Q = 0 := by
    by_contra hQne
    let R : Finset ℂ := insert 0 (Finset.univ.image uRoot)
    have hR_card : R.card = 61 := by
      rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ huRoot_inj, Finset.card_fin]
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun w h => huRoot_ne0 w h
    have hR_sub : R ⊆ Q.roots.toFinset := by
      intro r hr
      simp only [Multiset.mem_toFinset, Polynomial.mem_roots hQne, Polynomial.IsRoot]
      simp only [R, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hr
      rcases hr with rfl | ⟨w, rfl⟩
      · exact hQ_root_0
      · exact hQ_root_w w
    have hle1 : R.card ≤ Q.roots.toFinset.card := Finset.card_le_card hR_sub
    have hle2 : Q.roots.toFinset.card ≤ Q.roots.card := Multiset.toFinset_card_le _
    have hle3 : Q.roots.card ≤ Q.natDegree := Polynomial.card_roots' Q
    omega
  -- Step 5: Pull back to P(t) = det J_H4(y + t x), forcing det J_H4(y) = 0
  let P : Polynomial ℂ := (J_H4_mat_poly (fun m => C (y m) + C (x m) * X)).det
  have hP_eval : ∀ t : ℂ, P.eval t = (J_H4_mat (fun m => y m + t * x m)).det := by
    intro t
    rw [eval_J_H4_mat_poly]
    exact congrArg (fun z => (J_H4_mat z).det) (funext fun m => by simp only [eval_add, eval_mul, eval_C, eval_X]; ring)
  have hP_vanish : ∀ t : ℂ, t ≠ 0 → P.eval t = 0 := by
    intro t ht
    rw [hP_eval]
    have hscale : (fun m => y m + t * x m) = fun m => t * (x m + t⁻¹ * y m) := by
      ext m; rw [mul_add, ← mul_assoc, mul_inv_cancel₀ ht, one_mul, add_comm]
    rw [hscale, J_H4_mat_smul, ← hQ_eval t⁻¹, hQ_zero, eval_zero, mul_zero]
  have hP_zero : P = 0 := by
    by_contra hPne
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (insert (0 : ℂ) P.roots.toFinset)
    simp only [Finset.mem_insert, Multiset.mem_toFinset, Polynomial.mem_roots hPne,
      Polynomial.IsRoot, not_or] at ht
    exact ht.2 (hP_vanish t ht.1)
  have hP0 := congrArg (fun q => Polynomial.eval 0 q) hP_zero
  rw [hP_eval, eval_zero] at hP0
  exact hy_det (by simpa using hP0)

/-- Every projective singular point `x` of `S₂₀` is mapped to `{x₄ = 0}` by left-multiplication
    by a single element `u ∈ 2I`. -/
theorem singular_exists_T_x4_zero {x : C4} (hx : IsProjSingular x) :
    ∃ u : Fin 120, IsProjSingular (T_act u idx_1 x) ∧ T_act u idx_1 x 3 = 0 := by
  obtain ⟨w, hw⟩ := det_J_H4_eq_zero_imp_mirror (J_H4_det_eq_zero_of_singular hx)
  let w120 : Fin 120 := ⟨w.val, by omega⟩
  let u : Fin 120 := gmul idx_k (gconj w120)
  refine ⟨u, IsProjSingular_T_act u idx_1 hx, ?_⟩
  have hcoord3 : T_act u idx_1 x 3 = qdotC (G120_C idx_k) (T_act u idx_1 x) := by
    rw [G120_C_idx_k]; simp [qdotC]
  rw [hcoord3, qdotC_T_act]
  have hback : T_act (gconj u) (gconj idx_1) (G120_C idx_k) = V60_C w := by
    unfold T_act
    have hconj1 : qconjC (G120_C (gconj idx_1)) = G120_C idx_1 := by
      rw [G120_C_gconj, qconjC_qconj]
    rw [hconj1, qmulC_idx_1_right, ← G120_C_gmul]
    have hu : gmul (gconj u) idx_k = w120 := by
      unfold u
      rw [gconj_gmul, gconj_gconj, gmul_assoc, gmul_gconj_left, gmul_idx_1_right]
    rw [hu]
    simp [w120, G120_C, G120_Z5, V60_C, w.isLt]
  rw [hback, hw]

end Icosic3000
