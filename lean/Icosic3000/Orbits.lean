import Icosic3000.Surface
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-!
# The Two `2I × 2I`-Orbits: 1,800 + 1,200 = 3,000 Pairwise Distinct Real Conical `A₁` Nodes

This module constructs and verifies:
1. **Orbit 1 (`p1 = (1, 2, 0, 0)`):**
   - Exact `Z5` verification: `I2(p1) = 5`, `P12(p1) / I2(p1)^6 = 1235787 / 640000`, `S20(p1) = 0`,
     `∇S20(p1) = 0`, `det(affineHess3 0 p1) = -225318967744921875 / 134217728 ≠ 0`,
     real Hessian signature `(2, 1)`.
   - Exact stabilizer in `2I × 2I` has cardinality `8` (4 elements `u ∈ {±1, ±i}` × 2 signs `v = ±u`),
     yielding `14400 / 8 = 1800` pairwise projectively distinct real conical `A₁` nodes.
2. **Orbit 2 (`p2 = (2√17, √5 - 1, 1 + √5, 0)`):**
   - Exact `Z5_17` verification: `I2(p2) = 80`, `P12(p2) / I2(p2)^6 = 6172887 / 3200000`, `S20(p2) = 0`,
     `∇S20(p2) = 0`, `det(affineHess3 0 p2) = -33310399357424043800395209080423055360000 ≠ 0`,
     real Hessian signature `(2, 1)`.
   - Exact stabilizer in `2I × 2I` has cardinality `12` (6 commuting elements `u ∈ 2I` × 2 signs `v = ±u`),
     yielding `14400 / 12 = 1200` pairwise projectively distinct real conical `A₁` nodes.
3. **Exact Disjointness & Total Count:**
   - Since `1235787 / 640000 ≠ 6172887 / 3200000` for the `2I × 2I`-invariant ratio `P12 / I2^6`,
     `Disjoint orbit1 orbit2`, giving `all3000Nodes = orbit1 ∪ orbit2` of cardinality **3,000**.
-/

namespace Icosic3000

set_option maxRecDepth 8192

open Complex Matrix BigOperators

/-! ### 1. Exact `Z5` evaluation of `S₂₀`, `∇S₂₀`, and `Hess S₂₀` at `p1 = (1, 2, 0, 0)` -/

def p1R : R4
  | 0 => 1
  | 1 => 2
  | 2 => 0
  | 3 => 0

noncomputable def p1C : C4 := toC4 p1R

lemma p1C_val (i : Fin 4) : p1C i = match i with | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 0 := by
  fin_cases i <;> simp [p1C, toC4, p1R]

lemma I2_p1 : I2 p1C = 5 := by
  unfold I2 qnorm2C qdotC; simp [p1C_val]; norm_num

private def p1_dot_Z5 (i : Fin 60) : Z5 :=
  let w := V60_Z5 i
  w.c0 + Z5.smul 2 w.c1

private lemma p1_dot_Z5_toC (i : Fin 60) :
    (p1_dot_Z5 i).toC / 4 = qdotC (V60_C i) p1C := by
  unfold p1_dot_Z5 qdotC V60_C
  simp only [p1C_val, Q4Z5.toC4_eq, Q4Z5.coord, Z5.toC_add, Z5.toC_smul]
  push_cast; ring

private def z5_powFast (x : Z5) (n : ℕ) : Z5 :=
  match n with
  | 10 => let x2 := x * x; let x4 := x2 * x2; let x8 := x4 * x4; x8 * x2
  | 11 => let x2 := x * x; let x4 := x2 * x2; let x8 := x4 * x4; (x8 * x2) * x
  | 12 => let x2 := x * x; let x4 := x2 * x2; (x4 * x4) * x4
  | 18 => let x2 := x * x; let x4 := x2 * x2; let x8 := x4 * x4; (x8 * x8) * x2
  | 19 => let x2 := x * x; let x4 := x2 * x2; let x8 := x4 * x4; (x8 * x8) * (x2 * x)
  | 20 => let x2 := x * x; let x4 := x2 * x2; let x8 := x4 * x4; (x8 * x8) * x4
  | k => x.pow k

private lemma z5_powFast_toC (x : Z5) (n : ℕ) : (z5_powFast x n).toC = x.toC ^ n := by
  unfold z5_powFast
  split
  · simp [Z5.toC_mul]; ring
  · simp [Z5.toC_mul]; ring
  · simp [Z5.toC_mul]; ring
  · simp [Z5.toC_mul]; ring
  · simp [Z5.toC_mul]; ring
  · simp [Z5.toC_mul]; ring
  · exact Z5.toC_pow x _

private def p1_sumPow (k : ℕ) : Z5 :=
  (List.finRange 60).foldl (fun acc i => acc + z5_powFast (p1_dot_Z5 i) k) 0

private def p1_sumPowD (k : ℕ) (j : Fin 4) : Z5 :=
  (List.finRange 60).foldl (fun acc i => acc + z5_powFast (p1_dot_Z5 i) (k - 1) * (V60_Z5 i).coord j) 0

private def p1_sumPowDD (k : ℕ) (j l : Fin 4) : Z5 :=
  (List.finRange 60).foldl (fun acc i => acc + z5_powFast (p1_dot_Z5 i) (k - 2) * (V60_Z5 i).coord j * (V60_Z5 i).coord l) 0

private lemma foldl_add_Z5_toC {α : Type*} (f : α → Z5) (l : List α) (init : Z5) :
    (l.foldl (fun acc i => acc + f i) init).toC = init.toC + (l.map (fun i => (f i).toC)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Z5.toC_add]; ring

private lemma p1_sumPow_toC (k : ℕ) :
    (p1_sumPow k).toC = (4 : ℂ) ^ k * Pk k p1C := by
  unfold p1_sumPow Pk
  rw [foldl_add_Z5_toC, Z5.toC_zero, zero_add, ← Fin.sum_univ_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [z5_powFast_toC, ← p1_dot_Z5_toC i, div_pow]
  have h4ne : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [h4ne]

private lemma p1_sumPowD_toC (k : ℕ) (hk : 1 ≤ k) (j : Fin 4) :
    (k : ℂ) * (p1_sumPowD k j).toC = (4 : ℂ) ^ k * Pk_d k j p1C := by
  unfold p1_sumPowD Pk_d
  rw [foldl_add_Z5_toC, Z5.toC_zero, zero_add, ← Fin.sum_univ_def]
  have hterm : ∑ i : Fin 60, (z5_powFast (p1_dot_Z5 i) (k - 1) * (V60_Z5 i).coord j).toC =
      (4 : ℂ) ^ k * ∑ i : Fin 60, (qdotC (V60_C i) p1C) ^ (k - 1) * V60_C i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Z5.toC_mul, z5_powFast_toC, ← p1_dot_Z5_toC i]
    have hcoord : ((V60_Z5 i).coord j).toC = 4 * V60_C i j := by rw [V60_C, Q4Z5.toC4_eq]; ring
    rw [hcoord, div_pow]
    have hk1 : (4 : ℂ) ^ k = (4 : ℂ) ^ (k - 1) * 4 := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
    rw [hk1]
    have h4ne : (4 : ℂ) ^ (k - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [h4ne]
  rw [hterm]; ring

private lemma p1_sumPowDD_toC (k : ℕ) (hk : 2 ≤ k) (j l : Fin 4) :
    ((k * (k - 1) : ℕ) : ℂ) * (p1_sumPowDD k j l).toC = (4 : ℂ) ^ k * Pk_dd k j l p1C := by
  unfold p1_sumPowDD Pk_dd
  rw [foldl_add_Z5_toC, Z5.toC_zero, zero_add, ← Fin.sum_univ_def]
  have hterm : ∑ i : Fin 60, (z5_powFast (p1_dot_Z5 i) (k - 2) * (V60_Z5 i).coord j * (V60_Z5 i).coord l).toC =
      (4 : ℂ) ^ k * ∑ i : Fin 60, (qdotC (V60_C i) p1C) ^ (k - 2) * V60_C i j * V60_C i l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Z5.toC_mul, Z5.toC_mul, z5_powFast_toC, ← p1_dot_Z5_toC i]
    have hcj : ((V60_Z5 i).coord j).toC = 4 * V60_C i j := by rw [V60_C, Q4Z5.toC4_eq]; ring
    have hcl : ((V60_Z5 i).coord l).toC = 4 * V60_C i l := by rw [V60_C, Q4Z5.toC4_eq]; ring
    rw [hcj, hcl, div_pow]
    have hk2 : (4 : ℂ) ^ k = (4 : ℂ) ^ (k - 2) * 16 := by
      have : k = (k - 2) + 2 := by omega
      conv_lhs => rw [this, pow_add]
      norm_num
    rw [hk2]
    have h4ne : (4 : ℂ) ^ (k - 2) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [h4ne]; ring
  rw [hterm]; ring

private lemma p1_sum12_val : p1_sumPow 12 = ⟨506178355200, 0⟩ := by decide
private lemma p1_sum20_val : p1_sumPow 20 = ⟨9903488513133772800, 0⟩ := by decide
private lemma p1_sumd12_0 : p1_sumPowD 12 0 = ⟨101387059200, 0⟩ := by decide
private lemma p1_sumd12_1 : p1_sumPowD 12 1 = ⟨202395648000, 0⟩ := by decide
private lemma p1_sumd12_2 : p1_sumPowD 12 2 = ⟨0, 0⟩ := by decide
private lemma p1_sumd12_3 : p1_sumPowD 12 3 = ⟨0, 0⟩ := by decide
private lemma p1_sumd20_0 : p1_sumPowD 20 0 = ⟨2034482115772416000, 0⟩ := by decide
private lemma p1_sumd20_1 : p1_sumPowD 20 1 = ⟨3934503198680678400, 0⟩ := by decide
private lemma p1_sumd20_2 : p1_sumPowD 20 2 = ⟨0, 0⟩ := by decide
private lemma p1_sumd20_3 : p1_sumPowD 20 3 = ⟨0, 0⟩ := by decide

private lemma p1_sumdd12_11 : p1_sumPowDD 12 1 1 = ⟨82764021760, 0⟩ := by decide
private lemma p1_sumdd12_12 : p1_sumPowDD 12 1 2 = ⟨0, 0⟩ := by decide
private lemma p1_sumdd12_13 : p1_sumPowDD 12 1 3 = ⟨0, 0⟩ := by decide
private lemma p1_sumdd12_22 : p1_sumPowDD 12 2 2 = ⟨9304064000, -82575360⟩ := by decide
private lemma p1_sumdd12_23 : p1_sumPowDD 12 2 3 = ⟨0, 0⟩ := by decide
private lemma p1_sumdd12_33 : p1_sumPowDD 12 3 3 = ⟨9304064000, 82575360⟩ := by decide

private lemma p1_sumdd20_11 : p1_sumPowDD 20 1 1 = ⟨1582945448010711040, 0⟩ := by decide
private lemma p1_sumdd20_12 : p1_sumPowDD 20 1 2 = ⟨0, 0⟩ := by decide
private lemma p1_sumdd20_13 : p1_sumPowDD 20 1 3 = ⟨0, 0⟩ := by decide
private lemma p1_sumdd20_22 : p1_sumPowDD 20 2 2 = ⟨125011448614092800, -16995845941493760⟩ := by decide
private lemma p1_sumdd20_23 : p1_sumPowDD 20 2 3 = ⟨0, 0⟩ := by decide
private lemma p1_sumdd20_33 : p1_sumPowDD 20 3 3 = ⟨125011448614092800, 16995845941493760⟩ := by decide

lemma P12_p1 : P12 p1C = (5 : ℂ) ^ 6 * (1235787 : ℂ) / 640000 := by
  have h := p1_sumPow_toC 12
  rw [p1_sum12_val] at h
  simp only [Z5.toC, Z5.toR] at h
  unfold P12; push_cast at h; linear_combination -h / (4 : ℂ) ^ 12

lemma P20_p1 : P20 p1C = (9903488513133772800 : ℂ) / (4 : ℂ) ^ 20 := by
  have h := p1_sumPow_toC 20
  rw [p1_sum20_val] at h
  simp only [Z5.toC, Z5.toR] at h
  unfold P20; push_cast at h; linear_combination -h / (4 : ℂ) ^ 20

lemma S20_p1 : S20 p1C = 0 := by
  unfold S20 c1_val c2_val
  rw [P20_p1, P12_p1, I2_p1]
  norm_num

lemma S20_d_p1 (j : Fin 4) : S20_d j p1C = 0 := by
  have h12 : ∀ r : Fin 4, P12_d r p1C = (12 : ℂ) * (p1_sumPowD 12 r).toC / (4 : ℂ) ^ 12 := fun r => by
    have h := p1_sumPowD_toC 12 (by omega) r
    unfold P12_d; linear_combination -h / (4 : ℂ) ^ 12
  have h20 : ∀ r : Fin 4, P20_d r p1C = (20 : ℂ) * (p1_sumPowD 20 r).toC / (4 : ℂ) ^ 20 := fun r => by
    have h := p1_sumPowD_toC 20 (by omega) r
    unfold P20_d; linear_combination -h / (4 : ℂ) ^ 20
  unfold S20_d c1_val c2_val
  rw [h20 j, h12 j, P12_p1, I2_p1]
  fin_cases j <;> dsimp only <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]
  · rw [p1_sumd12_0, p1_sumd20_0, p1C_val]; simp [Z5.toC, Z5.toR]; norm_num
  · rw [p1_sumd12_1, p1_sumd20_1, p1C_val]; simp [Z5.toC, Z5.toR]; norm_num
  · rw [p1_sumd12_2, p1_sumd20_2, p1C_val]; simp [Z5.toC, Z5.toR]
  · rw [p1_sumd12_3, p1_sumd20_3, p1C_val]; simp [Z5.toC, Z5.toR]

lemma p1_hess_entries :
    S20_dd 1 1 p1C = -92565 / 512 ∧
    S20_dd 1 2 p1C = 0 ∧
    S20_dd 1 3 p1C = 0 ∧
    S20_dd 2 2 p1C = 9466875 / 1024 - 3997125 * (Real.sqrt 5 : ℂ) / 1024 ∧
    S20_dd 2 3 p1C = 0 ∧
    S20_dd 3 3 p1C = 9466875 / 1024 + 3997125 * (Real.sqrt 5 : ℂ) / 1024 := by
  have h12d : ∀ r : Fin 4, P12_d r p1C = (12 : ℂ) * (p1_sumPowD 12 r).toC / (4 : ℂ) ^ 12 := fun r => by
    have h := p1_sumPowD_toC 12 (by omega) r
    unfold P12_d; linear_combination -h / (4 : ℂ) ^ 12
  have h12dd : ∀ r s : Fin 4, P12_dd r s p1C = (132 : ℂ) * (p1_sumPowDD 12 r s).toC / (4 : ℂ) ^ 12 := fun r s => by
    have h := p1_sumPowDD_toC 12 (by omega) r s
    unfold P12_dd; push_cast at h; linear_combination -h / (4 : ℂ) ^ 12
  have h20dd : ∀ r s : Fin 4, P20_dd r s p1C = (380 : ℂ) * (p1_sumPowDD 20 r s).toC / (4 : ℂ) ^ 20 := fun r s => by
    have h := p1_sumPowDD_toC 20 (by omega) r s
    unfold P20_dd; push_cast at h; linear_combination -h / (4 : ℂ) ^ 20
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold S20_dd c1_val c2_val
    rw [h20dd, h12dd, h12d, P12_p1, I2_p1, p1_sumdd20_11, p1_sumdd12_11, p1_sumd12_1, p1C_val]
    simp [Z5.toC, Z5.toR]; norm_num
  · unfold S20_dd c1_val c2_val
    rw [h20dd, h12dd, h12d, h12d, P12_p1, I2_p1, p1_sumdd20_12, p1_sumdd12_12, p1_sumd12_1, p1_sumd12_2, p1C_val, p1C_val]
    simp [Z5.toC, Z5.toR]
  · unfold S20_dd c1_val c2_val
    rw [h20dd, h12dd, h12d, h12d, P12_p1, I2_p1, p1_sumdd20_13, p1_sumdd12_13, p1_sumd12_1, p1_sumd12_3, p1C_val, p1C_val]
    simp [Z5.toC, Z5.toR]
  · unfold S20_dd c1_val c2_val
    rw [h20dd, h12dd, h12d, P12_p1, I2_p1, p1_sumdd20_22, p1_sumdd12_22, p1_sumd12_2, p1C_val]
    simp [Z5.toC, Z5.toR]; ring
  · unfold S20_dd c1_val c2_val
    rw [h20dd, h12dd, h12d, h12d, P12_p1, I2_p1, p1_sumdd20_23, p1_sumdd12_23, p1_sumd12_2, p1_sumd12_3, p1C_val, p1C_val]
    simp [Z5.toC, Z5.toR]
  · unfold S20_dd c1_val c2_val
    rw [h20dd, h12dd, h12d, P12_p1, I2_p1, p1_sumdd20_33, p1_sumdd12_33, p1_sumd12_3, p1C_val]
    simp [Z5.toC, Z5.toR]; ring

theorem det_affineHess3_p1 :
    (affineHess3 0 p1C).det = -225318967744921875 / 134217728 := by
  obtain ⟨h11, h12, h13, h22, h23, h33⟩ := p1_hess_entries
  have h21 : S20_dd 2 1 p1C = 0 := by rw [S20_dd_symm]; exact h12
  have h31 : S20_dd 3 1 p1C = 0 := by rw [S20_dd_symm]; exact h13
  have h32 : S20_dd 3 2 p1C = 0 := by rw [S20_dd_symm]; exact h23
  rw [Matrix.det_fin_three]
  simp only [affineHess3, Hess4, Fin.succAbove]
  norm_num
  rw [h11, h12, h13, h21, h22, h23, h31, h32, h33]
  have h5 := Z5.sqrt5_sq_C
  linear_combination (92565 * 3997125 ^ 2 / (512 * 1024 * 1024) : ℂ) * h5

theorem p1_isA1Node : IsA1Node p1C := by
  refine IsA1Node_of_chart0 ⟨?_, S20_p1, S20_d_p1⟩ ?_ ?_
  · intro h0; have := congrFun h0 0; rw [p1C_val] at this; norm_num at this
  · rw [p1C_val]; norm_num
  · rw [det_affineHess3_p1]; norm_num

theorem p1_isRealConicalA1Node : IsRealConicalA1Node p1C := by
  obtain ⟨h11, h12, h13, h22, h23, h33⟩ := p1_hess_entries
  have h21 : S20_dd 2 1 p1C = 0 := by rw [S20_dd_symm]; exact h12
  have h31 : S20_dd 3 1 p1C = 0 := by rw [S20_dd_symm]; exact h13
  have h32 : S20_dd 3 2 p1C = 0 := by rw [S20_dd_symm]; exact h23
  refine ⟨p1_isA1Node, p1R, ProjEq.refl p1C,
    (fun i => if i = 2 then 1 else 0),
    (fun i => if i = 3 then 1 else 0),
    (fun i => if i = 1 then 1 else 0), ?_⟩
  have hp1 : toC4 p1R = p1C := rfl
  have hb1 : hessBilinR p1R (fun i => if i = 2 then 1 else 0) (fun i => if i = 2 then 1 else 0) =
      9466875 / 1024 - 3997125 * Real.sqrt 5 / 1024 := by
    unfold hessBilinR; rw [hp1]; simp [Fin.sum_univ_four, h22]
  have hb2 : hessBilinR p1R (fun i => if i = 3 then 1 else 0) (fun i => if i = 3 then 1 else 0) =
      9466875 / 1024 + 3997125 * Real.sqrt 5 / 1024 := by
    unfold hessBilinR; rw [hp1]; simp [Fin.sum_univ_four, h33]
  have hb3 : hessBilinR p1R (fun i => if i = 1 then 1 else 0) (fun i => if i = 1 then 1 else 0) =
      -92565 / 512 := by
    unfold hessBilinR; rw [hp1]; simp [Fin.sum_univ_four, h11]
  have hb12 : hessBilinR p1R (fun i => if i = 2 then 1 else 0) (fun i => if i = 3 then 1 else 0) = 0 := by
    unfold hessBilinR; rw [hp1]; simp [Fin.sum_univ_four, h23]
  have hb13 : hessBilinR p1R (fun i => if i = 2 then 1 else 0) (fun i => if i = 1 then 1 else 0) = 0 := by
    unfold hessBilinR; rw [hp1]; simp [Fin.sum_univ_four, h21]
  have hb23 : hessBilinR p1R (fun i => if i = 3 then 1 else 0) (fun i => if i = 1 then 1 else 0) = 0 := by
    unfold hessBilinR; rw [hp1]; simp [Fin.sum_univ_four, h31]
  have hs5_pos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Z5.sqrt5_sq_R
  refine ⟨?_, ?_, ?_, hb12, hb13, hb23⟩
  · exact lt_of_lt_of_eq (by nlinarith) hb1.symm
  · exact lt_of_lt_of_eq (by linarith) hb2.symm
  · exact lt_of_eq_of_lt hb3 (by norm_num)

/-! ### 2. Exact `Z5_17` evaluation of `S₂₀`, `∇S₂₀`, and `Hess S₂₀` at `p2 = (2√17, √5 - 1, 1 + √5, 0)` -/

noncomputable def p2R : R4
  | 0 => 2 * Real.sqrt 17
  | 1 => Real.sqrt 5 - 1
  | 2 => 1 + Real.sqrt 5
  | 3 => 0

noncomputable def p2C : C4 := toC4 p2R

lemma p2C_val (i : Fin 4) : p2C i =
    match i with
    | 0 => 2 * (Real.sqrt 17 : ℂ)
    | 1 => (Real.sqrt 5 : ℂ) - 1
    | 2 => 1 + (Real.sqrt 5 : ℂ)
    | 3 => 0 := by
  fin_cases i <;> simp [p2C, toC4, p2R]

lemma I2_p2 : I2 p2C = 80 := by
  unfold I2 qnorm2C qdotC
  simp only [p2C_val]
  have h5 := Z5.sqrt5_sq_C
  have h17 : ((Real.sqrt 17 : ℝ) : ℂ) ^ 2 = 17 := by exact_mod_cast Z5_17.sqrt17_sq_R
  linear_combination 4 * h17 + 2 * h5

private def p2_dot_Z5_17 (i : Fin 60) : Z5_17 :=
  let w := V60_Z5 i
  Z5_17.ofZ5 w.c0 * ⟨0, 0, 2, 0⟩ + Z5_17.ofZ5 w.c1 * ⟨-1, 1, 0, 0⟩ + Z5_17.ofZ5 w.c2 * ⟨1, 1, 0, 0⟩

private lemma p2_dot_Z5_17_toC (i : Fin 60) :
    (p2_dot_Z5_17 i).toC / 4 = qdotC (V60_C i) p2C := by
  unfold p2_dot_Z5_17 qdotC V60_C
  simp only [p2C_val, Q4Z5.toC4_eq, Q4Z5.coord, Z5_17.toC_add, Z5_17.toC_mul, Z5_17.toC_ofZ5]
  simp only [Z5_17.toC, Z5_17.toR]
  push_cast; ring

private def z17_powFast (x : Z5_17) (n : ℕ) : Z5_17 :=
  match n with
  | 10 => let x2 := x * x; let x4 := x2 * x2; let x8 := x4 * x4; x8 * x2
  | 11 => let x2 := x * x; let x4 := x2 * x2; let x8 := x4 * x4; (x8 * x2) * x
  | 12 => let x2 := x * x; let x4 := x2 * x2; (x4 * x4) * x4
  | 18 => let x2 := x * x; let x4 := x2 * x2; let x8 := x4 * x4; (x8 * x8) * x2
  | 19 => let x2 := x * x; let x4 := x2 * x2; let x8 := x4 * x4; (x8 * x8) * (x2 * x)
  | 20 => let x2 := x * x; let x4 := x2 * x2; let x8 := x4 * x4; (x8 * x8) * x4
  | k => x.pow k

private lemma z17_powFast_toC (x : Z5_17) (n : ℕ) : (z17_powFast x n).toC = x.toC ^ n := by
  unfold z17_powFast
  split
  · simp [Z5_17.toC_mul]; ring
  · simp [Z5_17.toC_mul]; ring
  · simp [Z5_17.toC_mul]; ring
  · simp [Z5_17.toC_mul]; ring
  · simp [Z5_17.toC_mul]; ring
  · simp [Z5_17.toC_mul]; ring
  · exact Z5_17.toC_pow x _

private def p2_sumPow (k : ℕ) : Z5_17 :=
  (List.finRange 60).foldl (fun acc i => acc + z17_powFast (p2_dot_Z5_17 i) k) 0

private def p2_sumPowD (k : ℕ) (j : Fin 4) : Z5_17 :=
  (List.finRange 60).foldl (fun acc i => acc + z17_powFast (p2_dot_Z5_17 i) (k - 1) * Z5_17.ofZ5 ((V60_Z5 i).coord j)) 0

private def p2_sumPowDD (k : ℕ) (j l : Fin 4) : Z5_17 :=
  (List.finRange 60).foldl (fun acc i =>
    acc + z17_powFast (p2_dot_Z5_17 i) (k - 2) * Z5_17.ofZ5 ((V60_Z5 i).coord j) * Z5_17.ofZ5 ((V60_Z5 i).coord l)) 0

private lemma foldl_add_Z5_17_toC {α : Type*} (f : α → Z5_17) (l : List α) (init : Z5_17) :
    (l.foldl (fun acc i => acc + f i) init).toC = init.toC + (l.map (fun i => (f i).toC)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Z5_17.toC_add]; ring

private lemma p2_sumPow_toC (k : ℕ) :
    (p2_sumPow k).toC = (4 : ℂ) ^ k * Pk k p2C := by
  unfold p2_sumPow Pk
  rw [foldl_add_Z5_17_toC, Z5_17.toC_zero, zero_add, ← Fin.sum_univ_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [z17_powFast_toC, ← p2_dot_Z5_17_toC i, div_pow]
  have h4ne : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [h4ne]

private lemma p2_sumPowD_toC (k : ℕ) (hk : 1 ≤ k) (j : Fin 4) :
    (k : ℂ) * (p2_sumPowD k j).toC = (4 : ℂ) ^ k * Pk_d k j p2C := by
  unfold p2_sumPowD Pk_d
  rw [foldl_add_Z5_17_toC, Z5_17.toC_zero, zero_add, ← Fin.sum_univ_def]
  have hterm : ∑ i : Fin 60, (z17_powFast (p2_dot_Z5_17 i) (k - 1) * Z5_17.ofZ5 ((V60_Z5 i).coord j)).toC =
      (4 : ℂ) ^ k * ∑ i : Fin 60, (qdotC (V60_C i) p2C) ^ (k - 1) * V60_C i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Z5_17.toC_mul, z17_powFast_toC, Z5_17.toC_ofZ5, ← p2_dot_Z5_17_toC i]
    have hcoord : ((V60_Z5 i).coord j).toC = 4 * V60_C i j := by rw [V60_C, Q4Z5.toC4_eq]; ring
    rw [hcoord, div_pow]
    have hk1 : (4 : ℂ) ^ k = (4 : ℂ) ^ (k - 1) * 4 := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
    rw [hk1]
    have h4ne : (4 : ℂ) ^ (k - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [h4ne]
  rw [hterm]; ring

private lemma p2_sumPowDD_toC (k : ℕ) (hk : 2 ≤ k) (j l : Fin 4) :
    ((k * (k - 1) : ℕ) : ℂ) * (p2_sumPowDD k j l).toC = (4 : ℂ) ^ k * Pk_dd k j l p2C := by
  unfold p2_sumPowDD Pk_dd
  rw [foldl_add_Z5_17_toC, Z5_17.toC_zero, zero_add, ← Fin.sum_univ_def]
  have hterm : ∑ i : Fin 60, (z17_powFast (p2_dot_Z5_17 i) (k - 2) * Z5_17.ofZ5 ((V60_Z5 i).coord j) * Z5_17.ofZ5 ((V60_Z5 i).coord l)).toC =
      (4 : ℂ) ^ k * ∑ i : Fin 60, (qdotC (V60_C i) p2C) ^ (k - 2) * V60_C i j * V60_C i l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Z5_17.toC_mul, Z5_17.toC_mul, z17_powFast_toC, Z5_17.toC_ofZ5, Z5_17.toC_ofZ5, ← p2_dot_Z5_17_toC i]
    have hcj : ((V60_Z5 i).coord j).toC = 4 * V60_C i j := by rw [V60_C, Q4Z5.toC4_eq]; ring
    have hcl : ((V60_Z5 i).coord l).toC = 4 * V60_C i l := by rw [V60_C, Q4Z5.toC4_eq]; ring
    rw [hcj, hcl, div_pow]
    have hk2 : (4 : ℂ) ^ k = (4 : ℂ) ^ (k - 2) * 16 := by
      have : k = (k - 2) + 2 := by omega
      conv_lhs => rw [this, pow_add]; norm_num
    rw [hk2]
    have h4ne : (4 : ℂ) ^ (k - 2) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [h4ne]; ring
  rw [hterm]; ring

private lemma p2_sum12_val : p2_sumPow 12 = ⟨8483951291809136640, 0, 0, 0⟩ := by decide
set_option maxHeartbeats 1200000 in
private lemma p2_sum20_val : p2_sumPow 20 = ⟨10566437570390651927150356070400, 0, 0, 0⟩ := by decide
private lemma p2_sumd12_0 : p2_sumPowD 12 0 = ⟨0, 0, 212090123641159680, 0⟩ := by decide
private lemma p2_sumd12_1 : p2_sumPowD 12 1 = ⟨-106073924000808960, 106073924000808960, 0, 0⟩ := by decide
private lemma p2_sumd12_2 : p2_sumPowD 12 2 = ⟨106073924000808960, 106073924000808960, 0, 0⟩ := by decide
private lemma p2_sumd12_3 : p2_sumPowD 12 3 = ⟨0, 0, 0, 0⟩ := by decide
set_option maxHeartbeats 1200000 in
private lemma p2_sumd20_0 : p2_sumPowD 20 0 = ⟨0, 0, 263959337256425060329372778496, 0⟩ := by decide
set_option maxHeartbeats 1200000 in
private lemma p2_sumd20_1 : p2_sumPowD 20 1 = ⟨-132651675306016656329306800128, 132651675306016656329306800128, 0, 0⟩ := by decide
set_option maxHeartbeats 1200000 in
private lemma p2_sumd20_2 : p2_sumPowD 20 2 = ⟨132651675306016656329306800128, 132651675306016656329306800128, 0, 0⟩ := by decide
set_option maxHeartbeats 1200000 in
private lemma p2_sumd20_3 : p2_sumPowD 20 3 = ⟨0, 0, 0, 0⟩ := by decide

private lemma p2_sumdd12_11 : p2_sumPowDD 12 1 1 = ⟨16970661327011840, -2404881038049280, 0, 0⟩ := by decide
private lemma p2_sumdd12_12 : p2_sumPowDD 12 1 2 = ⟨4809762076098560, 0, 0, 0⟩ := by decide
private lemma p2_sumdd12_13 : p2_sumPowDD 12 1 3 = ⟨0, 0, 0, 0⟩ := by decide
private lemma p2_sumdd12_22 : p2_sumPowDD 12 2 2 = ⟨16970661327011840, 2404881038049280, 0, 0⟩ := by decide
private lemma p2_sumdd12_23 : p2_sumPowDD 12 2 3 = ⟨0, 0, 0, 0⟩ := by decide
private lemma p2_sumdd12_33 : p2_sumPowDD 12 3 3 = ⟨9756018212864000, 0, 0, 0⟩ := by decide

set_option maxHeartbeats 1200000 in
private lemma p2_sumdd20_11 : p2_sumPowDD 20 1 1 = ⟨17709141897357205337129615360, -3068337713163664862337826816, 0, 0⟩ := by decide
set_option maxHeartbeats 1200000 in
private lemma p2_sumdd20_12 : p2_sumPowDD 20 1 2 = ⟨6136675426327329724675653632, 0, 0, 0⟩ := by decide
set_option maxHeartbeats 1200000 in
private lemma p2_sumdd20_13 : p2_sumPowDD 20 1 3 = ⟨0, 0, 0, 0⟩ := by decide
set_option maxHeartbeats 1200000 in
private lemma p2_sumdd20_22 : p2_sumPowDD 20 2 2 = ⟨17709141897357205337129615360, 3068337713163664862337826816, 0, 0⟩ := by decide
set_option maxHeartbeats 1200000 in
private lemma p2_sumdd20_23 : p2_sumPowDD 20 2 3 = ⟨0, 0, 0, 0⟩ := by decide
set_option maxHeartbeats 1200000 in
private lemma p2_sumdd20_33 : p2_sumPowDD 20 3 3 = ⟨8504128757866210750116134912, 0, 0, 0⟩ := by decide

lemma P12_p2 : P12 p2C = (80 : ℂ) ^ 6 * (6172887 : ℂ) / 3200000 := by
  have h := p2_sumPow_toC 12
  rw [p2_sum12_val] at h
  simp only [Z5_17.toC, Z5_17.toR] at h
  unfold P12; push_cast at h; linear_combination -h / (4 : ℂ) ^ 12

lemma P20_p2 : P20 p2C = (10566437570390651927150356070400 : ℂ) / (4 : ℂ) ^ 20 := by
  have h := p2_sumPow_toC 20
  rw [p2_sum20_val] at h
  simp only [Z5_17.toC, Z5_17.toR] at h
  unfold P20; push_cast at h; linear_combination -h / (4 : ℂ) ^ 20

lemma S20_p2 : S20 p2C = 0 := by
  unfold S20 c1_val c2_val
  rw [P20_p2, P12_p2, I2_p2]
  norm_num

lemma S20_d_p2 (j : Fin 4) : S20_d j p2C = 0 := by
  have h12 : ∀ r : Fin 4, P12_d r p2C = (12 : ℂ) * (p2_sumPowD 12 r).toC / (4 : ℂ) ^ 12 := fun r => by
    have h := p2_sumPowD_toC 12 (by omega) r
    unfold P12_d; linear_combination -h / (4 : ℂ) ^ 12
  have h20 : ∀ r : Fin 4, P20_d r p2C = (20 : ℂ) * (p2_sumPowD 20 r).toC / (4 : ℂ) ^ 20 := fun r => by
    have h := p2_sumPowD_toC 20 (by omega) r
    unfold P20_d; linear_combination -h / (4 : ℂ) ^ 20
  unfold S20_d c1_val c2_val
  rw [h20 j, h12 j, P12_p2, I2_p2]
  fin_cases j <;> dsimp only <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]
  · rw [p2_sumd12_0, p2_sumd20_0, p2C_val]; simp [Z5_17.toC, Z5_17.toR]; ring
  · rw [p2_sumd12_1, p2_sumd20_1, p2C_val]; simp [Z5_17.toC, Z5_17.toR]; ring
  · rw [p2_sumd12_2, p2_sumd20_2, p2C_val]; simp [Z5_17.toC, Z5_17.toR]; ring
  · rw [p2_sumd12_3, p2_sumd20_3, p2C_val]; simp [Z5_17.toC, Z5_17.toR]

lemma p2_hess_entries :
    S20_dd 1 1 p2C = 14428623863808 + 10249687793664 * (Real.sqrt 5 : ℂ) ∧
    S20_dd 1 2 p2C = -20499375587328 ∧
    S20_dd 1 3 p2C = 0 ∧
    S20_dd 2 2 p2C = 14428623863808 - 10249687793664 * (Real.sqrt 5 : ℂ) ∧
    S20_dd 2 3 p2C = 0 ∧
    S20_dd 3 3 p2C = 45177687244800 := by
  have h12d : ∀ r : Fin 4, P12_d r p2C = (12 : ℂ) * (p2_sumPowD 12 r).toC / (4 : ℂ) ^ 12 := fun r => by
    have h := p2_sumPowD_toC 12 (by omega) r
    unfold P12_d; linear_combination -h / (4 : ℂ) ^ 12
  have h12dd : ∀ r s : Fin 4, P12_dd r s p2C = (132 : ℂ) * (p2_sumPowDD 12 r s).toC / (4 : ℂ) ^ 12 := fun r s => by
    have h := p2_sumPowDD_toC 12 (by omega) r s
    unfold P12_dd; push_cast at h; linear_combination -h / (4 : ℂ) ^ 12
  have h20dd : ∀ r s : Fin 4, P20_dd r s p2C = (380 : ℂ) * (p2_sumPowDD 20 r s).toC / (4 : ℂ) ^ 20 := fun r s => by
    have h := p2_sumPowDD_toC 20 (by omega) r s
    unfold P20_dd; push_cast at h; linear_combination -h / (4 : ℂ) ^ 20
  have h5 := Z5.sqrt5_sq_C
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold S20_dd c1_val c2_val
    rw [h20dd, h12dd, h12d, P12_p2, I2_p2, p2_sumdd20_11, p2_sumdd12_11, p2_sumd12_1, p2C_val]
    simp [Z5_17.toC, Z5_17.toR]
    linear_combination (5071616583542243328 : ℂ) * h5
  · unfold S20_dd c1_val c2_val
    rw [h20dd, h12dd, h12d, h12d, P12_p2, I2_p2, p2_sumdd20_12, p2_sumdd12_12, p2_sumd12_1, p2_sumd12_2, p2C_val, p2C_val]
    simp [Z5_17.toC, Z5_17.toR]
    linear_combination (5071616583542243328 : ℂ) * h5
  · unfold S20_dd c1_val c2_val
    rw [h20dd, h12dd, h12d, h12d, P12_p2, I2_p2, p2_sumdd20_13, p2_sumdd12_13, p2_sumd12_1, p2_sumd12_3, p2C_val, p2C_val]
    simp [Z5_17.toC, Z5_17.toR]
  · unfold S20_dd c1_val c2_val
    rw [h20dd, h12dd, h12d, P12_p2, I2_p2, p2_sumdd20_22, p2_sumdd12_22, p2_sumd12_2, p2C_val]
    simp [Z5_17.toC, Z5_17.toR]
    linear_combination (5071616583542243328 : ℂ) * h5
  · unfold S20_dd c1_val c2_val
    rw [h20dd, h12dd, h12d, h12d, P12_p2, I2_p2, p2_sumdd20_23, p2_sumdd12_23, p2_sumd12_2, p2_sumd12_3, p2C_val, p2C_val]
    simp [Z5_17.toC, Z5_17.toR]
  · unfold S20_dd c1_val c2_val
    rw [h20dd, h12dd, h12d, P12_p2, I2_p2, p2_sumdd20_33, p2_sumdd12_33, p2_sumd12_3, p2C_val]
    simp [Z5_17.toC, Z5_17.toR]; norm_num

theorem det_affineHess3_p2 :
    (affineHess3 0 p2C).det = -33310399357424043800395209080423055360000 := by
  obtain ⟨h11, h12, h13, h22, h23, h33⟩ := p2_hess_entries
  have h21 : S20_dd 2 1 p2C = -20499375587328 := by rw [S20_dd_symm]; exact h12
  have h31 : S20_dd 3 1 p2C = 0 := by rw [S20_dd_symm]; exact h13
  have h32 : S20_dd 3 2 p2C = 0 := by rw [S20_dd_symm]; exact h23
  rw [Matrix.det_fin_three]
  simp only [affineHess3, Hess4, Fin.succAbove]
  norm_num
  rw [h11, h12, h13, h21, h22, h23, h31, h32, h33]
  have h5 := Z5.sqrt5_sq_C
  linear_combination (-45177687244800 * 10249687793664 ^ 2 : ℂ) * h5

theorem p2_isA1Node : IsA1Node p2C := by
  refine IsA1Node_of_chart0 ⟨?_, S20_p2, S20_d_p2⟩ ?_ ?_
  · intro h0
    have := congrFun h0 0
    rw [p2C_val] at this
    dsimp only at this
    simp only [Pi.zero_apply] at this
    have hsq : ((Real.sqrt 17 : ℝ) : ℂ) ^ 2 = 17 := by exact_mod_cast Z5_17.sqrt17_sq_R
    have : (17 : ℂ) = 0 := by linear_combination -hsq + (Real.sqrt 17 : ℂ) / 2 * this
    norm_num at this
  · rw [p2C_val]
    intro h0
    have hsq : ((Real.sqrt 17 : ℝ) : ℂ) ^ 2 = 17 := by exact_mod_cast Z5_17.sqrt17_sq_R
    have : (17 : ℂ) = 0 := by linear_combination -hsq + (Real.sqrt 17 : ℂ) / 2 * h0
    norm_num at this
  · rw [det_affineHess3_p2]; norm_num

theorem p2_isRealConicalA1Node : IsRealConicalA1Node p2C := by
  obtain ⟨h11, h12, h13, h22, h23, h33⟩ := p2_hess_entries
  have h21 : S20_dd 2 1 p2C = -20499375587328 := by rw [S20_dd_symm]; exact h12
  have h31 : S20_dd 3 1 p2C = 0 := by rw [S20_dd_symm]; exact h13
  have h32 : S20_dd 3 2 p2C = 0 := by rw [S20_dd_symm]; exact h23
  let v1 : R4 := fun i => if i = 3 then 1 else 0
  let v2 : R4 := fun i => match i with | 0 => 0 | 1 => 1 + Real.sqrt 5 | 2 => 1 - Real.sqrt 5 | 3 => 0
  let v3 : R4 := fun i => match i with | 0 => 0 | 1 => Real.sqrt 5 - 1 | 2 => 1 + Real.sqrt 5 | 3 => 0
  have h5R := Z5.sqrt5_sq_R
  have h5C := Z5.sqrt5_sq_C
  have hp2 : toC4 p2R = p2C := rfl
  refine ⟨p2_isA1Node, p2R, ProjEq.refl p2C, v1, v2, v3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hq : hessBilinR p2R v1 v1 = 45177687244800 := by
      unfold hessBilinR; rw [hp2]; simp [Fin.sum_univ_four, v1, h33]
    exact lt_of_lt_of_eq (by norm_num) hq.symm
  · have hq : hessBilinR p2R v2 v2 = 542132246937600 := by
      unfold hessBilinR
      have hC : (∑ i : Fin 4, ∑ j : Fin 4, (v2 i : ℂ) * S20_dd i j (toC4 p2R) * (v2 j : ℂ)) = 542132246937600 := by
        rw [hp2]; simp only [Fin.sum_univ_four, v2, h11, h12, h21, h22]
        push_cast
        linear_combination (110854750076928 : ℂ) * h5C
      rw [hC]; norm_num
    exact lt_of_lt_of_eq (by norm_num) hq.symm
  · have hq : hessBilinR p2R v3 v3 = -195845274206208 := by
      unfold hessBilinR
      have hC : (∑ i : Fin 4, ∑ j : Fin 4, (v3 i : ℂ) * S20_dd i j (toC4 p2R) * (v3 j : ℂ)) = -195845274206208 := by
        rw [hp2]; simp only [Fin.sum_univ_four, v3, h11, h12, h21, h22]
        push_cast
        linear_combination (-53140254621696 : ℂ) * h5C
      rw [hC]; norm_num
    exact lt_of_eq_of_lt hq (by norm_num)
  · unfold hessBilinR
    have hC : (∑ i : Fin 4, ∑ j : Fin 4, (v1 i : ℂ) * S20_dd i j (toC4 p2R) * (v2 j : ℂ)) = 0 := by
      rw [hp2]; simp only [Fin.sum_univ_four, v1, v2, h31, h32]; simp
    rw [hC]; simp
  · unfold hessBilinR
    have hC : (∑ i : Fin 4, ∑ j : Fin 4, (v1 i : ℂ) * S20_dd i j (toC4 p2R) * (v3 j : ℂ)) = 0 := by
      rw [hp2]; simp only [Fin.sum_univ_four, v1, v3, h31, h32]; simp
    rw [hC]; simp
  · unfold hessBilinR
    have hC : (∑ i : Fin 4, ∑ j : Fin 4, (v2 i : ℂ) * S20_dd i j (toC4 p2R) * (v3 j : ℂ)) = 0 := by
      rw [hp2]; simp only [Fin.sum_univ_four, v2, v3, h11, h12, h21, h22]
      push_cast
      linear_combination (20499375587328 : ℂ) * (Real.sqrt 5 : ℂ) * h5C
    rw [hC]; simp

/-! ### 3. Exact stabilizers of `p1` (order 8) and `p2` (order 12) in `2I × 2I` -/

/-- General quaternion conjugation filter: if `T_act u v p` is projectively equal to `p` and `I2 p ≠ 0`,
    then `qconj p * u * p = ± I2(p) • v`. -/
lemma stab_proj_eq_imp {u v : Fin 120} {p : C4} (hp : I2 p ≠ 0)
    (h : ProjEq (T_act u v p) p) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      qmulC (qmulC (qconjC p) (G120_C u)) p = fun i => (s * I2 p) * G120_C v i := by
  rcases h with ⟨c, _, hcp⟩
  have hT : T_act u v p = fun i => c * p i := funext hcp
  have hnorm : I2 p = c ^ 2 * I2 p := by
    calc I2 p = I2 (T_act u v p) := (I2_T_act u v p).symm
      _ = I2 (fun i => c * p i) := by rw [hT]
      _ = c ^ 2 * I2 p := I2_homog c p
  have hc2 : c ^ 2 = 1 := by
    have : (c ^ 2 - 1) * I2 p = 0 := by linear_combination -hnorm
    have := (mul_eq_zero.mp this).resolve_right hp
    linear_combination this
  have hcs : c = 1 ∨ c = -1 := by
    have : (c - 1) * (c + 1) = 0 := by linear_combination hc2
    rcases mul_eq_zero.mp this with h1 | h2
    · left; linear_combination h1
    · right; linear_combination h2
  refine ⟨c, hcs, ?_⟩
  -- From u * p * conj(v) = c • p, multiply on right by v and on left by conj(p)
  have hright : qmulC (G120_C u) p = qmulC (fun i => c * p i) (G120_C v) := by
    have h1 := congrArg (fun z => qmulC z (G120_C v)) hT
    dsimp only [T_act] at h1
    rw [qmulC_assoc, (by
      have := qmulC_qconj_left (G120_C v) (G120_qnorm2C v) (G120_C idx_1)
      simpa [qmulC_idx_1_right] using this : qmulC (qconjC (G120_C v)) (G120_C v) = G120_C idx_1),
      qmulC_idx_1_right] at h1
    exact h1
  have hleft := congrArg (fun z => qmulC (qconjC p) z) hright
  rw [← qmulC_assoc] at hleft
  rw [hleft, qmulC_smul_left, qmulC_smul_right, ← qmulC_assoc]
  have hpconj : qmulC (qconjC p) p = fun i => I2 p * G120_C idx_1 i := by
    rw [G120_C_idx_1]; ext i; fin_cases i <;> simp [qmulC, qconjC, I2, qnorm2C, qdotC] <;> ring
  rw [hpconj, qmulC_smul_left, qmulC_idx_1_left]
  ext i; ring

-- Stabilizer of p1: 4 elements u ∈ {14, 59, 74, 119}, each with v = u or v = gneg u
private def p1_conj_Z5 (u : Fin 120) : Q4Z5 :=
  let p1Q : Q4Z5 := ⟨⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
  Q4Z5.qmulRaw (Q4Z5.qmulRaw p1Q.qconj (G120_Z5 u)) p1Q

private def isDiv5_Z5 (x : Z5) : Bool := x.a % 5 == 0 && x.b % 5 == 0
private def isDiv5_Q4 (q : Q4Z5) : Bool :=
  isDiv5_Z5 q.c0 && isDiv5_Z5 q.c1 && isDiv5_Z5 q.c2 && isDiv5_Z5 q.c3

private def stab1U_list : List (Fin 120) := [⟨14, by decide⟩, ⟨59, by decide⟩, ⟨74, by decide⟩, ⟨119, by decide⟩]

private lemma p1_div5_iff_mem (u : Fin 120) :
    isDiv5_Q4 (p1_conj_Z5 u) = true ↔ u ∈ stab1U_list := by
  revert u; decide

private lemma p1_conj_comm_of_mem (u : Fin 120) (hu : u ∈ stab1U_list) :
    p1_conj_Z5 u = ⟨Z5.smul 5 (G120_Z5 u).c0, Z5.smul 5 (G120_Z5 u).c1,
                    Z5.smul 5 (G120_Z5 u).c2, Z5.smul 5 (G120_Z5 u).c3⟩ := by
  revert u; decide

private lemma Q4Z5_qmulRaw_toC (a b : Q4Z5) :
    (fun i => ((Q4Z5.qmulRaw a b).coord i).toC) = qmulC (fun i => (a.coord i).toC) (fun i => (b.coord i).toC) := by
  ext i
  fin_cases i <;> simp [Q4Z5.qmulRaw, Q4Z5.coord, qmulC, Z5.toC_add, Z5.toC_sub, Z5.toC_mul]

private lemma p1_conj_Z5_toC (u : Fin 120) (i : Fin 4) :
    ((p1_conj_Z5 u).coord i).toC / 4 = qmulC (qmulC (qconjC p1C) (G120_C u)) p1C i := by
  have hraw : (fun k => ((p1_conj_Z5 u).coord k).toC) =
      fun k => 4 * qmulC (qmulC (qconjC p1C) (G120_C u)) p1C k := by
    unfold p1_conj_Z5
    rw [Q4Z5_qmulRaw_toC, Q4Z5_qmulRaw_toC]
    have hp1 : (fun k => ((⟨⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩ : Q4Z5).coord k).toC) = p1C := by
      ext k; fin_cases k <;> simp [Q4Z5.coord, p1C_val, Z5.toC, Z5.toR]
    have hp1c : (fun k => (((⟨⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩ : Q4Z5).qconj).coord k).toC) = qconjC p1C := by
      ext k; fin_cases k
      · simp [Q4Z5.qconj, Q4Z5.coord, qconjC, p1C_val, Z5.toC, Z5.toR]
      · change (-({ a := 2, b := 0 } : Z5)).toC = -p1C 1
        rw [Z5.toC_neg, p1C_val]; simp [Z5.toC, Z5.toR]
      · change (-({ a := 0, b := 0 } : Z5)).toC = -p1C 2
        rw [Z5.toC_neg, p1C_val]; simp [Z5.toC, Z5.toR]
      · change (-({ a := 0, b := 0 } : Z5)).toC = -p1C 3
        rw [Z5.toC_neg, p1C_val]; simp [Z5.toC, Z5.toR]
    have hu : (fun k => ((G120_Z5 u).coord k).toC) = fun k => 4 * G120_C u k := by
      ext k; rw [G120_C, Q4Z5.toC4_eq]; ring
    rw [hp1, hp1c, hu, qmulC_smul_right, qmulC_smul_left]
  have hi := congrFun hraw i
  linear_combination hi / 4

lemma stab1_iff (u v : Fin 120) :
    ProjEq (T_act u v p1C) p1C ↔ u ∈ stab1U_list ∧ (v = u ∨ v = gneg u) := by
  constructor
  · intro h
    obtain ⟨s, hs, hq⟩ := stab_proj_eq_imp (by rw [I2_p1]; norm_num) h
    have hZ5 : ∀ i : Fin 4, (p1_conj_Z5 u).coord i =
        if s = 1 then Z5.smul 5 ((G120_Z5 v).coord i) else Z5.smul (-5) ((G120_Z5 v).coord i) := by
      intro i
      apply Z5.toC_injective
      have hi := congrFun hq i
      rw [← p1_conj_Z5_toC u i, I2_p1] at hi
      have hcoord : G120_C v i = ((G120_Z5 v).coord i).toC / 4 := by simp [G120_C, Q4Z5.toC4_eq]
      rw [hcoord] at hi
      rcases hs with rfl | rfl
      · simp only [↓reduceIte, Z5.toC_smul]; push_cast; linear_combination 4 * hi
      · have hne : (-1 : ℂ) ≠ 1 := by norm_num
        simp only [hne, ↓reduceIte, Z5.toC_smul]; push_cast; linear_combination 4 * hi
    have hdiv : isDiv5_Q4 (p1_conj_Z5 u) = true := by
      have hcoord_div : ∀ i : Fin 4, isDiv5_Z5 ((p1_conj_Z5 u).coord i) = true := fun i => by
        rw [hZ5 i]
        split_ifs <;> simp [isDiv5_Z5, Z5.smul] <;> omega
      exact by
        simp only [isDiv5_Q4, Bool.and_eq_true]
        exact ⟨⟨⟨hcoord_div 0, hcoord_div 1⟩, hcoord_div 2⟩, hcoord_div 3⟩
    have hu : u ∈ stab1U_list := (p1_div5_iff_mem u).mp hdiv
    refine ⟨hu, ?_⟩
    have hcomm := p1_conj_comm_of_mem u hu
    rcases hs with rfl | rfl
    · left
      apply G120_Z5_injective
      have hcoord_eq : ∀ i : Fin 4, (G120_Z5 v).coord i = (G120_Z5 u).coord i := fun i => by
        have h1 := hZ5 i
        simp only [↓reduceIte] at h1
        have h2 : (p1_conj_Z5 u).coord i = Z5.smul 5 ((G120_Z5 u).coord i) := by
          rw [hcomm]; fin_cases i <;> rfl
        rw [h2] at h1
        ext
        · have := congrArg Z5.a h1; simp [Z5.smul] at this; omega
        · have := congrArg Z5.b h1; simp [Z5.smul] at this; omega
      ext
      · exact congrArg Z5.a (hcoord_eq 0)
      · exact congrArg Z5.b (hcoord_eq 0)
      · exact congrArg Z5.a (hcoord_eq 1)
      · exact congrArg Z5.b (hcoord_eq 1)
      · exact congrArg Z5.a (hcoord_eq 2)
      · exact congrArg Z5.b (hcoord_eq 2)
      · exact congrArg Z5.a (hcoord_eq 3)
      · exact congrArg Z5.b (hcoord_eq 3)
    · right
      apply G120_C_injective
      rw [G120_C_gneg]
      have hcoord_eq : ∀ i : Fin 4, (G120_Z5 v).coord i = -((G120_Z5 u).coord i) := fun i => by
        have h1 := hZ5 i
        have hne : (-1 : ℂ) ≠ 1 := by norm_num
        simp only [hne, ↓reduceIte] at h1
        have h2 : (p1_conj_Z5 u).coord i = Z5.smul 5 ((G120_Z5 u).coord i) := by
          rw [hcomm]; fin_cases i <;> rfl
        rw [h2] at h1
        ext
        · have := congrArg Z5.a h1
          change 5 * ((G120_Z5 u).coord i).a = -5 * ((G120_Z5 v).coord i).a at this
          change ((G120_Z5 v).coord i).a = -((G120_Z5 u).coord i).a; omega
        · have := congrArg Z5.b h1
          change 5 * ((G120_Z5 u).coord i).b = -5 * ((G120_Z5 v).coord i).b at this
          change ((G120_Z5 v).coord i).b = -((G120_Z5 u).coord i).b; omega
      ext i
      simp only [G120_C, Q4Z5.toC4_eq, qnegC, hcoord_eq i, Z5.toC_neg]; ring
  · rintro ⟨hu, hv | hv⟩
    · rw [hv]
      have hcomm := p1_conj_comm_of_mem u hu
      have hq : qmulC (qmulC (qconjC p1C) (G120_C u)) p1C = fun i => 5 * G120_C u i := by
        ext i
        rw [← p1_conj_Z5_toC u i, hcomm]
        fin_cases i <;> simp [Q4Z5.coord, G120_C, Q4Z5.toC4_eq, Z5.toC_smul] <;> ring
      -- Multiply on left by p1C / 5 and on right by conj(u)
      refine ⟨1, one_ne_zero, fun i => ?_⟩
      have hmul : qmulC (G120_C u) p1C = qmulC p1C (G120_C u) := by
        have h1 := congrArg (fun z => qmulC p1C z) hq
        rw [← qmulC_assoc, ← qmulC_assoc, qmulC_smul_right] at h1
        have hp : qmulC p1C (qconjC p1C) = fun k => 5 * G120_C idx_1 k := by
          rw [G120_C_idx_1]; ext k; fin_cases k <;> simp [qmulC, qconjC, p1C_val] <;> norm_num
        rw [hp, qmulC_smul_left, qmulC_smul_left, qmulC_idx_1_left] at h1
        ext k; have hk := congrFun h1 k; linear_combination hk / 5
      have hT : T_act u u p1C = p1C := by
        unfold T_act; rw [hmul, qmulC_qconj_right (G120_C u) (G120_qnorm2C u) p1C]
      rw [hT]; ring
    · rw [hv]
      have hcomm := p1_conj_comm_of_mem u hu
      have hq : qmulC (qmulC (qconjC p1C) (G120_C u)) p1C = fun i => 5 * G120_C u i := by
        ext i
        rw [← p1_conj_Z5_toC u i, hcomm]
        fin_cases i <;> simp [Q4Z5.coord, G120_C, Q4Z5.toC4_eq, Z5.toC_smul] <;> ring
      refine ⟨-1, by norm_num, fun i => ?_⟩
      have hmul : qmulC (G120_C u) p1C = qmulC p1C (G120_C u) := by
        have h1 := congrArg (fun z => qmulC p1C z) hq
        rw [← qmulC_assoc, ← qmulC_assoc, qmulC_smul_right] at h1
        have hp : qmulC p1C (qconjC p1C) = fun k => 5 * G120_C idx_1 k := by
          rw [G120_C_idx_1]; ext k; fin_cases k <;> simp [qmulC, qconjC, p1C_val] <;> norm_num
        rw [hp, qmulC_smul_left, qmulC_smul_left, qmulC_idx_1_left] at h1
        ext k; have hk := congrFun h1 k; linear_combination hk / 5
      have hT : T_act u (gneg u) p1C = fun k => -1 * p1C k := by
        unfold T_act
        rw [G120_C_gneg]
        have hneg : qconjC (qnegC (G120_C u)) = fun k => (-1 : ℂ) * qconjC (G120_C u) k := by
          ext k; fin_cases k <;> simp [qconjC, qnegC]
        rw [hneg, qmulC_smul_right, hmul, qmulC_qconj_right (G120_C u) (G120_qnorm2C u) p1C]
      rw [hT]

-- Stabilizer of p2: 6 elements u ∈ {33, 40, 59, 93, 100, 119}, each with v = u or v = gneg u
private structure Q4Z5_17 where
  c0 : Z5_17
  c1 : Z5_17
  c2 : Z5_17
  c3 : Z5_17
  deriving DecidableEq

private def Q4Z5_17.coord (a : Q4Z5_17) : Fin 4 → Z5_17
  | 0 => a.c0 | 1 => a.c1 | 2 => a.c2 | 3 => a.c3

private def Q4Z5_17.qmul (a b : Q4Z5_17) : Q4Z5_17 :=
  ⟨a.c0 * b.c0 - a.c1 * b.c1 - a.c2 * b.c2 - a.c3 * b.c3,
   a.c0 * b.c1 + a.c1 * b.c0 + a.c2 * b.c3 - a.c3 * b.c2,
   a.c0 * b.c2 - a.c1 * b.c3 + a.c2 * b.c0 + a.c3 * b.c1,
   a.c0 * b.c3 + a.c1 * b.c2 - a.c2 * b.c1 + a.c3 * b.c0⟩

private def Q4Z5_17.ofQ4Z5 (a : Q4Z5) : Q4Z5_17 :=
  ⟨Z5_17.ofZ5 a.c0, Z5_17.ofZ5 a.c1, Z5_17.ofZ5 a.c2, Z5_17.ofZ5 a.c3⟩

private def p2_conj_Z5_17 (u : Fin 120) : Q4Z5_17 :=
  let p2Q : Q4Z5_17 := ⟨⟨0, 0, 2, 0⟩, ⟨-1, 1, 0, 0⟩, ⟨1, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩
  let p2Qc : Q4Z5_17 := ⟨⟨0, 0, 2, 0⟩, ⟨1, -1, 0, 0⟩, ⟨-1, -1, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩
  Q4Z5_17.qmul (Q4Z5_17.qmul p2Qc (Q4Z5_17.ofQ4Z5 (G120_Z5 u))) p2Q

private def noSqrt17_Z5_17 (x : Z5_17) : Bool := x.c == 0 && x.d == 0
private def noSqrt17_Q4 (q : Q4Z5_17) : Bool :=
  noSqrt17_Z5_17 q.c0 && noSqrt17_Z5_17 q.c1 && noSqrt17_Z5_17 q.c2 && noSqrt17_Z5_17 q.c3

private def stab2U_list : List (Fin 120) :=
  [⟨33, by decide⟩, ⟨40, by decide⟩, ⟨59, by decide⟩, ⟨93, by decide⟩, ⟨100, by decide⟩, ⟨119, by decide⟩]

private lemma p2_no17_iff_mem (u : Fin 120) :
    noSqrt17_Q4 (p2_conj_Z5_17 u) = true ↔ u ∈ stab2U_list := by
  revert u; decide

private lemma p2_conj_comm_of_mem (u : Fin 120) (hu : u ∈ stab2U_list) :
    p2_conj_Z5_17 u =
      ⟨Z5_17.smul 80 (Z5_17.ofZ5 (G120_Z5 u).c0), Z5_17.smul 80 (Z5_17.ofZ5 (G120_Z5 u).c1),
       Z5_17.smul 80 (Z5_17.ofZ5 (G120_Z5 u).c2), Z5_17.smul 80 (Z5_17.ofZ5 (G120_Z5 u).c3)⟩ := by
  revert u; decide

private lemma Q4Z5_17_qmul_toC (a b : Q4Z5_17) :
    (fun i => ((Q4Z5_17.qmul a b).coord i).toC) = qmulC (fun i => (a.coord i).toC) (fun i => (b.coord i).toC) := by
  ext i
  fin_cases i <;> simp [Q4Z5_17.qmul, Q4Z5_17.coord, qmulC, Z5_17.toC_add, Z5_17.toC_sub, Z5_17.toC_mul]

private lemma p2_conj_Z5_17_toC (u : Fin 120) (i : Fin 4) :
    ((p2_conj_Z5_17 u).coord i).toC / 4 = qmulC (qmulC (qconjC p2C) (G120_C u)) p2C i := by
  have hraw : (fun k => ((p2_conj_Z5_17 u).coord k).toC) =
      fun k => 4 * qmulC (qmulC (qconjC p2C) (G120_C u)) p2C k := by
    unfold p2_conj_Z5_17
    rw [Q4Z5_17_qmul_toC, Q4Z5_17_qmul_toC]
    have hp2 : (fun k => ((⟨⟨0, 0, 2, 0⟩, ⟨-1, 1, 0, 0⟩, ⟨1, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩ : Q4Z5_17).coord k).toC) = p2C := by
      ext k; fin_cases k <;> simp [Q4Z5_17.coord, p2C_val, Z5_17.toC, Z5_17.toR] <;> ring
    have hp2c : (fun k => ((⟨⟨0, 0, 2, 0⟩, ⟨1, -1, 0, 0⟩, ⟨-1, -1, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩ : Q4Z5_17).coord k).toC) = qconjC p2C := by
      ext k; fin_cases k <;> simp [Q4Z5_17.coord, qconjC, p2C_val, Z5_17.toC, Z5_17.toR] <;> ring
    have hu : (fun k => ((Q4Z5_17.ofQ4Z5 (G120_Z5 u)).coord k).toC) = fun k => 4 * G120_C u k := by
      ext k; fin_cases k <;>
        simp [Q4Z5_17.ofQ4Z5, Q4Z5_17.coord, G120_C, Q4Z5.toC4_eq, Q4Z5.coord, Z5_17.toC_ofZ5] <;> ring
    rw [hp2, hp2c, hu, qmulC_smul_right, qmulC_smul_left]
  have hi := congrFun hraw i
  linear_combination hi / 4

lemma stab2_iff (u v : Fin 120) :
    ProjEq (T_act u v p2C) p2C ↔ u ∈ stab2U_list ∧ (v = u ∨ v = gneg u) := by
  constructor
  · intro h
    obtain ⟨s, hs, hq⟩ := stab_proj_eq_imp (by rw [I2_p2]; norm_num) h
    have hZ : ∀ i : Fin 4, (p2_conj_Z5_17 u).coord i =
        if s = 1 then Z5_17.smul 80 (Z5_17.ofZ5 ((G120_Z5 v).coord i))
        else Z5_17.smul (-80) (Z5_17.ofZ5 ((G120_Z5 v).coord i)) := by
      intro i
      apply Z5_17.toC_injective
      have hi := congrFun hq i
      rw [← p2_conj_Z5_17_toC u i, I2_p2] at hi
      have hcoord : G120_C v i = ((G120_Z5 v).coord i).toC / 4 := by simp [G120_C, Q4Z5.toC4_eq]
      rw [hcoord] at hi
      rcases hs with rfl | rfl
      · simp only [↓reduceIte, Z5_17.toC_smul, Z5_17.toC_ofZ5]; push_cast; linear_combination 4 * hi
      · have hne : (-1 : ℂ) ≠ 1 := by norm_num
        simp only [hne, ↓reduceIte, Z5_17.toC_smul, Z5_17.toC_ofZ5]; push_cast; linear_combination 4 * hi
    have hno17 : noSqrt17_Q4 (p2_conj_Z5_17 u) = true := by
      have hc : ∀ i : Fin 4, noSqrt17_Z5_17 ((p2_conj_Z5_17 u).coord i) = true := fun i => by
        rw [hZ i]
        split_ifs <;> simp [noSqrt17_Z5_17, Z5_17.smul, Z5_17.ofZ5]
      simp only [noSqrt17_Q4, Bool.and_eq_true]
      exact ⟨⟨⟨hc 0, hc 1⟩, hc 2⟩, hc 3⟩
    have hu : u ∈ stab2U_list := (p2_no17_iff_mem u).mp hno17
    refine ⟨hu, ?_⟩
    have hcomm := p2_conj_comm_of_mem u hu
    rcases hs with rfl | rfl
    · left
      apply G120_Z5_injective
      have hcoord_eq : ∀ i : Fin 4, (G120_Z5 v).coord i = (G120_Z5 u).coord i := fun i => by
        have h1 := hZ i
        simp only [↓reduceIte] at h1
        have h2 : (p2_conj_Z5_17 u).coord i = Z5_17.smul 80 (Z5_17.ofZ5 ((G120_Z5 u).coord i)) := by
          rw [hcomm]; fin_cases i <;> rfl
        rw [h2] at h1
        ext
        · have := congrArg Z5_17.a h1; simp [Z5_17.smul, Z5_17.ofZ5] at this; omega
        · have := congrArg Z5_17.b h1; simp [Z5_17.smul, Z5_17.ofZ5] at this; omega
      ext
      · exact congrArg Z5.a (hcoord_eq 0)
      · exact congrArg Z5.b (hcoord_eq 0)
      · exact congrArg Z5.a (hcoord_eq 1)
      · exact congrArg Z5.b (hcoord_eq 1)
      · exact congrArg Z5.a (hcoord_eq 2)
      · exact congrArg Z5.b (hcoord_eq 2)
      · exact congrArg Z5.a (hcoord_eq 3)
      · exact congrArg Z5.b (hcoord_eq 3)
    · right
      apply G120_C_injective
      rw [G120_C_gneg]
      have hcoord_eq : ∀ i : Fin 4, (G120_Z5 v).coord i = -((G120_Z5 u).coord i) := fun i => by
        have h1 := hZ i
        have hne : (-1 : ℂ) ≠ 1 := by norm_num
        simp only [hne, ↓reduceIte] at h1
        have h2 : (p2_conj_Z5_17 u).coord i = Z5_17.smul 80 (Z5_17.ofZ5 ((G120_Z5 u).coord i)) := by
          rw [hcomm]; fin_cases i <;> rfl
        rw [h2] at h1
        ext
        · have := congrArg Z5_17.a h1
          change 80 * ((G120_Z5 u).coord i).a = -80 * ((G120_Z5 v).coord i).a at this
          change ((G120_Z5 v).coord i).a = -((G120_Z5 u).coord i).a; omega
        · have := congrArg Z5_17.b h1
          change 80 * ((G120_Z5 u).coord i).b = -80 * ((G120_Z5 v).coord i).b at this
          change ((G120_Z5 v).coord i).b = -((G120_Z5 u).coord i).b; omega
      ext i
      simp only [G120_C, Q4Z5.toC4_eq, qnegC, hcoord_eq i, Z5.toC_neg]; ring
  · rintro ⟨hu, hv | hv⟩
    · rw [hv]
      have hcomm := p2_conj_comm_of_mem u hu
      have hq : qmulC (qmulC (qconjC p2C) (G120_C u)) p2C = fun i => 80 * G120_C u i := by
        ext i
        rw [← p2_conj_Z5_17_toC u i, hcomm]
        fin_cases i <;> simp [Q4Z5_17.coord, G120_C, Q4Z5.toC4_eq, Q4Z5.coord, Z5_17.toC_smul, Z5_17.toC_ofZ5] <;> ring
      refine ⟨1, one_ne_zero, fun i => ?_⟩
      have hmul : qmulC (G120_C u) p2C = qmulC p2C (G120_C u) := by
        have h1 := congrArg (fun z => qmulC p2C z) hq
        rw [← qmulC_assoc, ← qmulC_assoc, qmulC_smul_right] at h1
        have hp : qmulC p2C (qconjC p2C) = fun k => 80 * G120_C idx_1 k := by
          rw [G120_C_idx_1]
          have h5 := Z5.sqrt5_sq_C
          have h17 : ((Real.sqrt 17 : ℝ) : ℂ) ^ 2 = 17 := by exact_mod_cast Z5_17.sqrt17_sq_R
          ext k; fin_cases k <;> simp [qmulC, qconjC, p2C_val]
          · linear_combination 4 * h17 + 2 * h5
          · ring
          · ring
          · ring
        rw [hp, qmulC_smul_left, qmulC_smul_left, qmulC_idx_1_left] at h1
        ext k; have hk := congrFun h1 k; linear_combination hk / 80
      have hT : T_act u u p2C = p2C := by
        unfold T_act; rw [hmul, qmulC_qconj_right (G120_C u) (G120_qnorm2C u) p2C]
      rw [hT]; ring
    · rw [hv]
      have hcomm := p2_conj_comm_of_mem u hu
      have hq : qmulC (qmulC (qconjC p2C) (G120_C u)) p2C = fun i => 80 * G120_C u i := by
        ext i
        rw [← p2_conj_Z5_17_toC u i, hcomm]
        fin_cases i <;> simp [Q4Z5_17.coord, G120_C, Q4Z5.toC4_eq, Q4Z5.coord, Z5_17.toC_smul, Z5_17.toC_ofZ5] <;> ring
      refine ⟨-1, by norm_num, fun i => ?_⟩
      have hmul : qmulC (G120_C u) p2C = qmulC p2C (G120_C u) := by
        have h1 := congrArg (fun z => qmulC p2C z) hq
        rw [← qmulC_assoc, ← qmulC_assoc, qmulC_smul_right] at h1
        have hp : qmulC p2C (qconjC p2C) = fun k => 80 * G120_C idx_1 k := by
          rw [G120_C_idx_1]
          have h5 := Z5.sqrt5_sq_C
          have h17 : ((Real.sqrt 17 : ℝ) : ℂ) ^ 2 = 17 := by exact_mod_cast Z5_17.sqrt17_sq_R
          ext k; fin_cases k <;> simp [qmulC, qconjC, p2C_val]
          · linear_combination 4 * h17 + 2 * h5
          · ring
          · ring
          · ring
        rw [hp, qmulC_smul_left, qmulC_smul_left, qmulC_idx_1_left] at h1
        ext k; have hk := congrFun h1 k; linear_combination hk / 80
      have hT : T_act u (gneg u) p2C = fun k => -1 * p2C k := by
        unfold T_act
        rw [G120_C_gneg]
        have hneg : qconjC (qnegC (G120_C u)) = fun k => (-1 : ℂ) * qconjC (G120_C u) k := by
          ext k; fin_cases k <;> simp [qconjC, qnegC]
        rw [hneg, qmulC_smul_right, hmul, qmulC_qconj_right (G120_C u) (G120_qnorm2C u) p2C]
      rw [hT]

/-! ### 4. Orbit-stabilizer cardinality (`1800` and `1200`), disjointness, and total `3000` -/

open Classical in
noncomputable def orbitOf (p : C4) : Finset Proj3 :=
  (Finset.univ : Finset (Fin 120 × Fin 120)).image (fun g => mkProj (T_act g.1 g.2 p))

open Classical in
/-- General fiber-counting orbit-stabilizer theorem for the `2I × 2I` action on `Proj3`. -/
lemma orbitOf_card_mul_stab {p : C4} {k : ℕ}
    (hstab : ((Finset.univ : Finset (Fin 120 × Fin 120)).filter
      (fun g : Fin 120 × Fin 120 => ProjEq (T_act g.1 g.2 p) p)).card = k) :
    (orbitOf p).card * k = 14400 := by
  classical
  let f : Fin 120 × Fin 120 → Proj3 := fun g => mkProj (T_act g.1 g.2 p)
  have hfib : ∀ q ∈ orbitOf p,
      ((Finset.univ : Finset (Fin 120 × Fin 120)).filter (fun g => f g = q)).card = k := by
    intro q hq
    simp only [orbitOf, Finset.mem_image, Finset.mem_univ, true_and] at hq
    rcases hq with ⟨⟨u0, v0⟩, rfl⟩
    rw [← hstab]
    refine Finset.card_bij (fun (g : Fin 120 × Fin 120) _ => (gmul (gconj u0) g.1, gmul (gconj v0) g.2)) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, mkProj_eq_iff] at hg ⊢
      have h1 := ProjEq_T_act (u := gconj u0) (v := gconj v0) hg
      rwa [T_act_comp, T_act_inv] at h1
    · intro g1 _ g2 _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext ((gmul_left_bijective (gconj u0)).1 heq.1) ((gmul_left_bijective (gconj v0)).1 heq.2)
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
      refine ⟨(gmul u0 h.1, gmul v0 h.2), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, mkProj_eq_iff]
        have h1 := ProjEq_T_act (u := u0) (v := v0) hh
        rwa [T_act_comp] at h1
      · ext
        · dsimp; rw [← gmul_assoc, gmul_gconj_left, gmul_idx_1_left]
        · dsimp; rw [← gmul_assoc, gmul_gconj_left, gmul_idx_1_left]
  have htot := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin 120 × Fin 120)))
    (t := orbitOf p)
    (f := f)
    (fun g _ => Finset.mem_image_of_mem f (Finset.mem_univ g))
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at htot
  have hcardG : (Finset.univ : Finset (Fin 120 × Fin 120)).card = 14400 := by
    simp [Fintype.card_prod]
  rw [hcardG] at htot
  exact htot.symm

noncomputable def orbit1 : Finset Proj3 := orbitOf p1C
noncomputable def orbit2 : Finset Proj3 := orbitOf p2C

private lemma gneg_ne_self (u : Fin 120) : gneg u ≠ u := by revert u; decide

theorem orbit1_card : orbit1.card = 1800 := by
  classical
  have hstab : ((Finset.univ : Finset (Fin 120 × Fin 120)).filter
      (fun g => ProjEq (T_act g.1 g.2 p1C) p1C)).card = 8 := by
    have hset : (Finset.univ : Finset (Fin 120 × Fin 120)).filter
        (fun g => ProjEq (T_act g.1 g.2 p1C) p1C) =
        (stab1U_list.toFinset).biUnion (fun u => {(u, u), (u, gneg u)}) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, stab1_iff,
        Finset.mem_biUnion, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hu, hv | hv⟩
        · exact ⟨u, hu, Or.inl ⟨rfl, hv⟩⟩
        · exact ⟨u, hu, Or.inr ⟨rfl, hv⟩⟩
      · rintro ⟨w, hw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨hw, Or.inl rfl⟩
        · exact ⟨hw, Or.inr rfl⟩
    rw [hset, Finset.card_biUnion]
    · have h2 : ∀ u ∈ stab1U_list.toFinset, ({(u, u), (u, gneg u)} : Finset (Fin 120 × Fin 120)).card = 2 := by
        intro u _
        rw [Finset.card_pair]
        intro h; exact gneg_ne_self u (congrArg Prod.snd h).symm
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]
      have h4 : stab1U_list.toFinset.card = 4 := by decide
      rw [h4]
    · intro u1 _ u2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
      rcases hp1 with rfl | rfl <;> rcases hp2 with h | h <;> exact hne (congrArg Prod.fst h)
  have hmul := orbitOf_card_mul_stab hstab
  unfold orbit1; omega

theorem orbit2_card : orbit2.card = 1200 := by
  classical
  have hstab : ((Finset.univ : Finset (Fin 120 × Fin 120)).filter
      (fun g => ProjEq (T_act g.1 g.2 p2C) p2C)).card = 12 := by
    have hset : (Finset.univ : Finset (Fin 120 × Fin 120)).filter
        (fun g => ProjEq (T_act g.1 g.2 p2C) p2C) =
        (stab2U_list.toFinset).biUnion (fun u => {(u, u), (u, gneg u)}) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, stab2_iff,
        Finset.mem_biUnion, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hu, hv | hv⟩
        · exact ⟨u, hu, Or.inl ⟨rfl, hv⟩⟩
        · exact ⟨u, hu, Or.inr ⟨rfl, hv⟩⟩
      · rintro ⟨w, hw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨hw, Or.inl rfl⟩
        · exact ⟨hw, Or.inr rfl⟩
    rw [hset, Finset.card_biUnion]
    · have h2 : ∀ u ∈ stab2U_list.toFinset, ({(u, u), (u, gneg u)} : Finset (Fin 120 × Fin 120)).card = 2 := by
        intro u _
        rw [Finset.card_pair]
        intro h; exact gneg_ne_self u (congrArg Prod.snd h).symm
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]
      have h6 : stab2U_list.toFinset.card = 6 := by decide
      rw [h6]
    · intro u1 _ u2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
      rcases hp1 with rfl | rfl <;> rcases hp2 with h | h <;> exact hne (congrArg Prod.fst h)
  have hmul := orbitOf_card_mul_stab hstab
  unfold orbit2; omega

theorem orbit1_disjoint_orbit2 : Disjoint orbit1 orbit2 := by
  classical
  rw [Finset.disjoint_left]
  intro q hq1 hq2
  simp only [orbit1, orbit2, orbitOf, Finset.mem_image, Finset.mem_univ, true_and] at hq1 hq2
  rcases hq1 with ⟨g1, rfl⟩
  rcases hq2 with ⟨g2, hEq⟩
  rw [mkProj_eq_iff] at hEq
  rcases hEq with ⟨c, hc, hce⟩
  have hfn : T_act g2.1 g2.2 p2C = fun i => c * T_act g1.1 g1.2 p1C i := funext hce
  have hI2 : I2 p2C = c ^ 2 * I2 p1C := by
    calc I2 p2C = I2 (T_act g2.1 g2.2 p2C) := (I2_T_act _ _ _).symm
      _ = I2 (fun i => c * T_act g1.1 g1.2 p1C i) := by rw [hfn]
      _ = c ^ 2 * I2 (T_act g1.1 g1.2 p1C) := I2_homog c _
      _ = c ^ 2 * I2 p1C := by rw [I2_T_act]
  have hP12 : P12 p2C = c ^ 12 * P12 p1C := by
    calc P12 p2C = P12 (T_act g2.1 g2.2 p2C) := (P12_T_act _ _ _).symm
      _ = P12 (fun i => c * T_act g1.1 g1.2 p1C i) := by rw [hfn]
      _ = c ^ 12 * P12 (T_act g1.1 g1.2 p1C) := P12_homog c _
      _ = c ^ 12 * P12 p1C := by rw [P12_T_act]
  rw [I2_p2, I2_p1] at hI2
  rw [P12_p2, P12_p1] at hP12
  have hc2 : c ^ 2 = 16 := by linear_combination -hI2 / 5
  have hc12 : c ^ 12 = 16 ^ 6 := by
    have : c ^ 12 = (c ^ 2) ^ 6 := by ring
    rw [this, hc2]
  rw [hc12] at hP12
  norm_num at hP12

open Classical in
noncomputable def all3000Nodes : Finset Proj3 := orbit1 ∪ orbit2

theorem all3000Nodes_card : all3000Nodes.card = 3000 := by
  classical
  unfold all3000Nodes
  rw [Finset.card_union_of_disjoint orbit1_disjoint_orbit2, orbit1_card, orbit2_card]

theorem all3000Nodes_isRealConicalA1Node :
    ∀ q ∈ all3000Nodes, q.IsRealConicalA1Node := by
  classical
  intro q hq
  simp only [all3000Nodes, Finset.mem_union, orbit1, orbit2, orbitOf,
    Finset.mem_image, Finset.mem_univ, true_and] at hq
  rcases hq with ⟨g, rfl⟩ | ⟨g, rfl⟩
  · exact IsRealConicalA1Node_T_act g.1 g.2 p1_isRealConicalA1Node
  · exact IsRealConicalA1Node_T_act g.1 g.2 p2_isRealConicalA1Node

end Icosic3000
