import Icosic3000.Orbits
import Mathlib.Algebra.Polynomial.Roots

/-!
# Step 2 (Part A): Exact `H₃` Invariant Reduction on `{x₄ = 0}` and `H₃` Jacobian Mirror Theorem

This module proves:
1. Exact `H₃` polynomial identities on `embed3 x = (x₀, x₁, x₂, 0)`:
   - `J6_3 x = J6_uvw (x 0 ^ 2) (x 1 ^ 2) (x 2 ^ 2)`
   - `J10_3 x = J10_uvw (x 0 ^ 2) (x 1 ^ 2) (x 2 ^ 2)`
   - `P12 (embed3 x) = P12_H3 (J2_3 x) (J6_3 x) (J10_3 x)`
   - `P20 (embed3 x) = P20_H3 (J2_3 x) (J6_3 x) (J10_3 x)`
   - `S20 (embed3 x) = S20_H3 (J2_3 x) (J6_3 x) (J10_3 x)`
   using the exact sign-flip multinomial formula and pure-kernel `Z5` polynomial convolution (`decide`).
2. Analytic 3D gradient chain rule via `HasDerivAt.unique`:
   `S20_d j (embed3 x) = S20_H3_d2 * J2_3_d j x + S20_H3_d6 * J6_3_d j x + S20_H3_d10 * J10_3_d j x`.
3. `H₃` Chevalley–Shephard–Todd mirror theorem:
   `(J_H3_mat x).det = 0 → ∃ i : Fin 15, qdot3 (R15_C i) x = 0`.
-/

namespace Icosic3000

set_option maxRecDepth 8192

open Complex Matrix Polynomial BigOperators

abbrev C3 := Fin 3 → ℂ

def embed3 (x : C3) : C4
  | 0 => x 0
  | 1 => x 1
  | 2 => x 2
  | 3 => 0

noncomputable def s5C : ℂ := (Real.sqrt 5 : ℂ)

lemma s5C_sq : s5C ^ 2 = 5 := Z5.sqrt5_sq_C

def qdot3 (r x : C3) : ℂ := r 0 * x 0 + r 1 * x 1 + r 2 * x 2

noncomputable def R15_C (i : Fin 15) : C3 := fun j => V60_C (R15_idx i) ⟨j.val, by omega⟩

lemma R15_qnorm2 (i : Fin 15) : qdot3 (R15_C i) (R15_C i) = 1 := by
  have h := V60_qnorm2C (R15_idx i)
  have h3 := R15_C_coord3_zero i
  unfold qnorm2C qdotC at h
  rw [h3] at h
  unfold qdot3 R15_C
  change V60_C (R15_idx i) 0 * V60_C (R15_idx i) 0 +
    V60_C (R15_idx i) 1 * V60_C (R15_idx i) 1 +
    V60_C (R15_idx i) 2 * V60_C (R15_idx i) 2 = 1
  linear_combination h

lemma qdotC_V60_embed3 (i : Fin 60) (x : C3) :
    qdotC (V60_C i) (embed3 x) = V60_C i 0 * x 0 + V60_C i 1 * x 1 + V60_C i 2 * x 2 := by
  simp [qdotC, embed3]

lemma qdot3_R15_eq_qdotC (i : Fin 15) (x : C3) :
    qdot3 (R15_C i) x = qdotC (V60_C (R15_idx i)) (embed3 x) := by
  simp [qdot3, R15_C, qdotC, embed3]

/-! ### 1. Basic `H₃` invariants `J₂, J₆, J₁₀` and explicit polynomial formulas -/

def J2_3 (x : C3) : ℂ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2

noncomputable def J6_3 (x : C3) : ℂ := ∑ i : Fin 15, (qdot3 (R15_C i) x) ^ 6
noncomputable def J10_3 (x : C3) : ℂ := ∑ i : Fin 15, (qdot3 (R15_C i) x) ^ 10

lemma I2_embed3 (x : C3) : I2 (embed3 x) = J2_3 x := by
  unfold I2 qnorm2C qdotC J2_3 embed3; ring

noncomputable def J6_uvw (u v w : ℂ) : ℂ :=
  (35 / 16 : ℂ) * (u ^ 3 + v ^ 3 + w ^ 3)
  + ((195 + 15 * s5C) / 32) * (u ^ 2 * v + v ^ 2 * w + w ^ 2 * u)
  + ((195 - 15 * s5C) / 32) * (u * v ^ 2 + v * w ^ 2 + w * u ^ 2)
  + (135 / 8 : ℂ) * u * v * w

noncomputable def J10_uvw (u v w : ℂ) : ℂ :=
  (95 / 64 : ℂ) * (u ^ 5 + v ^ 5 + w ^ 5)
  + ((765 + 135 * s5C) / 128) * (u ^ 4 * v + v ^ 4 * w + w ^ 4 * u)
  + ((765 - 135 * s5C) / 128) * (u * v ^ 4 + v * w ^ 4 + w * u ^ 4)
  + ((735 + 105 * s5C) / 64) * (u ^ 3 * v ^ 2 + v ^ 3 * w ^ 2 + w ^ 3 * u ^ 2)
  + ((735 - 105 * s5C) / 64) * (u ^ 2 * v ^ 3 + v ^ 2 * w ^ 3 + w ^ 2 * u ^ 3)
  + (315 / 8 : ℂ) * (u ^ 3 * v * w + v ^ 3 * w * u + w ^ 3 * u * v)
  + (1575 / 32 : ℂ) * (u ^ 2 * v ^ 2 * w + v ^ 2 * w ^ 2 * u + w ^ 2 * u ^ 2 * v)

lemma J6_uvw_cyc (u v w : ℂ) : J6_uvw v w u = J6_uvw u v w := by unfold J6_uvw; ring
lemma J10_uvw_cyc (u v w : ℂ) : J10_uvw v w u = J10_uvw u v w := by unfold J10_uvw; ring

noncomputable def P12_H3 (j2 j6 j10 : ℂ) : ℂ :=
  (12551 / 1024 : ℂ) * j2 ^ 6 - (679 / 80 : ℂ) * j2 ^ 3 * j6
    + (7 / 5 : ℂ) * j6 ^ 2 + (21 / 20 : ℂ) * j2 * j10

noncomputable def P20_H3 (j2 j6 j10 : ℂ) : ℂ :=
  (900754129 / 5898240 : ℂ) * j2 ^ 10 - (4827881 / 38400 : ℂ) * j2 ^ 7 * j6
    + (166447 / 8000 : ℂ) * j2 ^ 4 * j6 ^ 2 + (187 / 900 : ℂ) * j2 * j6 ^ 3
    + (113781 / 6400 : ℂ) * j2 ^ 5 * j10 - (1683 / 1000 : ℂ) * j2 ^ 2 * j6 * j10
    + (187 / 500 : ℂ) * j10 ^ 2

noncomputable def S20_H3 (j2 j6 j10 : ℂ) : ℂ :=
  P20_H3 j2 j6 j10 - c1_val * P12_H3 j2 j6 j10 * j2 ^ 4 + c2_val * j2 ^ 10

lemma S20_H3_expanded (j2 j6 j10 : ℂ) :
    S20_H3 j2 j6 j10 =
      (187 / 500 : ℂ) * j10 ^ 2 + (25993 / 10000 : ℂ) * j10 * j2 ^ 5
      - (1683 / 1000 : ℂ) * j10 * j2 ^ 2 * j6
      + (145160588023 / 57600000000 : ℂ) * j2 ^ 10
      - (5816261 / 1920000 : ℂ) * j2 ^ 7 * j6
      + (17017 / 30000 : ℂ) * j2 ^ 4 * j6 ^ 2
      + (187 / 900 : ℂ) * j2 * j6 ^ 3 := by
  unfold S20_H3 P20_H3 P12_H3 c1_val c2_val; ring

noncomputable def S20_H3_d2 (j2 j6 j10 : ℂ) : ℂ :=
  (25993 / 2000 : ℂ) * j10 * j2 ^ 4 - (1683 / 500 : ℂ) * j10 * j2 * j6
  + (145160588023 / 5760000000 : ℂ) * j2 ^ 9 - (40713827 / 1920000 : ℂ) * j2 ^ 6 * j6
  + (17017 / 7500 : ℂ) * j2 ^ 3 * j6 ^ 2 + (187 / 900 : ℂ) * j6 ^ 3

noncomputable def S20_H3_d6 (j2 j6 j10 : ℂ) : ℂ :=
  -(1683 / 1000 : ℂ) * j10 * j2 ^ 2 - (5816261 / 1920000 : ℂ) * j2 ^ 7
  + (17017 / 15000 : ℂ) * j2 ^ 4 * j6 + (187 / 300 : ℂ) * j2 * j6 ^ 2

noncomputable def S20_H3_d10 (j2 j6 j10 : ℂ) : ℂ :=
  (187 / 250 : ℂ) * j10 + (25993 / 10000 : ℂ) * j2 ^ 5 - (1683 / 1000 : ℂ) * j2 ^ 2 * j6

/-! ### 2. Sign-flip trinomial expansion and exact `Z5` convolution engine -/

lemma even_binomial_sum (m : ℕ) (p q : ℂ) :
    (p + q) ^ (2 * m) + (p - q) ^ (2 * m) =
      2 * ∑ k ∈ Finset.range (m + 1),
        (Nat.choose (2 * m) (2 * k) : ℂ) * (p ^ 2) ^ k * (q ^ 2) ^ (m - k) := by
  rw [add_pow, sub_eq_add_neg, add_pow, ← Finset.sum_add_distrib]
  have hterm : ∀ r : ℕ,
      p ^ r * q ^ (2 * m - r) * (Nat.choose (2 * m) r : ℂ) +
      p ^ r * (-q) ^ (2 * m - r) * (Nat.choose (2 * m) r : ℂ) =
      if r % 2 = 0 then 2 * ((Nat.choose (2 * m) r : ℂ) * p ^ r * q ^ (2 * m - r)) else 0 := by
    intro r
    by_cases hr : r % 2 = 0
    · simp only [hr, ↓reduceIte]
      have hev : Even (2 * m - r) := by
        rcases Nat.even_iff.mpr hr with ⟨k, hk⟩
        exact ⟨m - k, by omega⟩
      rw [Even.neg_pow hev]; ring
    · simp only [hr, ↓reduceIte]
      by_cases hle : r ≤ 2 * m
      · have hodd : Odd (2 * m - r) := Nat.odd_iff.mpr (by omega)
        rw [Odd.neg_pow hodd]; ring
      · have hch : Nat.choose (2 * m) r = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hch]
  simp_rw [hterm]
  rw [Finset.mul_sum, ← Finset.sum_filter]
  refine Finset.sum_bij (fun r _ => r / 2) ?_ ?_ ?_ ?_
  · intro r hr; simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢; omega
  · intro r1 hr1 r2 hr2 h; simp only [Finset.mem_filter, Finset.mem_range] at hr1 hr2; omega
  · intro k hk
    simp only [Finset.mem_range] at hk
    refine ⟨2 * k, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]; omega
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    have h2 : 2 * (r / 2) = r := by omega
    have hsub : 2 * m - r = 2 * (m - r / 2) := by omega
    rw [hsub]
    have hp : p ^ r = (p ^ 2) ^ (r / 2) := by rw [← pow_mul, h2]
    have hq : q ^ (2 * (m - r / 2)) = (q ^ 2) ^ (m - r / 2) := by rw [← pow_mul]
    rw [hp, hq, h2]

lemma even_trinomial_sum (n : ℕ) (a b c : ℂ) :
    (a + b + c) ^ (2 * n) + (a + b - c) ^ (2 * n)
      + (a - b + c) ^ (2 * n) + (a - b - c) ^ (2 * n) =
    4 * ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
      ((Nat.choose (2 * n) (2 * k) * Nat.choose (2 * k) (2 * i) : ℕ) : ℂ) *
        (a ^ 2) ^ i * (b ^ 2) ^ (k - i) * (c ^ 2) ^ (n - k) := by
  have h1 := even_binomial_sum n (a + b) c
  have h2 := even_binomial_sum n (a - b) c
  have hsum : (a + b + c) ^ (2 * n) + (a + b - c) ^ (2 * n)
      + ((a - b + c) ^ (2 * n) + (a - b - c) ^ (2 * n)) =
      2 * ∑ k ∈ Finset.range (n + 1),
        (Nat.choose (2 * n) (2 * k) : ℂ) *
          (((a + b) ^ 2) ^ k + ((a - b) ^ 2) ^ k) * (c ^ 2) ^ (n - k) := by
    rw [h1, h2, ← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun k _ => by ring
  have hgroup : (a + b + c) ^ (2 * n) + (a + b - c) ^ (2 * n)
      + (a - b + c) ^ (2 * n) + (a - b - c) ^ (2 * n) =
      (a + b + c) ^ (2 * n) + (a + b - c) ^ (2 * n)
      + ((a - b + c) ^ (2 * n) + (a - b - c) ^ (2 * n)) := by ring
  rw [hgroup, hsum]
  have hinner : ∀ k : ℕ, ((a + b) ^ 2) ^ k + ((a - b) ^ 2) ^ k =
      2 * ∑ i ∈ Finset.range (k + 1),
        (Nat.choose (2 * k) (2 * i) : ℂ) * (a ^ 2) ^ i * (b ^ 2) ^ (k - i) := fun k => by
    rw [← pow_mul, ← pow_mul]
    exact even_binomial_sum k a b
  simp_rw [hinner]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast; ring

-- Fast decide lemmas for the 8 signed basis quaternions {±1, ±i, ±j, ±k}
private lemma G120_Z5_60 : G120_Z5 ⟨60, by decide⟩ = ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-4, 0⟩⟩ := by decide
private lemma G120_Z5_61 : G120_Z5 ⟨61, by decide⟩ = ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨-4, 0⟩, ⟨0, 0⟩⟩ := by decide
private lemma G120_Z5_74 : G120_Z5 ⟨74, by decide⟩ = ⟨⟨0, 0⟩, ⟨-4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩ := by decide

private lemma G120_C_60 : G120_C ⟨60, by decide⟩ = fun i => if i = 3 then -1 else 0 := by
  ext i; unfold G120_C; rw [G120_Z5_60]
  fin_cases i <;> simp [Q4Z5.toC4_eq, Q4Z5.coord, Z5.toC, Z5.toR]
private lemma G120_C_61 : G120_C ⟨61, by decide⟩ = fun i => if i = 2 then -1 else 0 := by
  ext i; unfold G120_C; rw [G120_Z5_61]
  fin_cases i <;> simp [Q4Z5.toC4_eq, Q4Z5.coord, Z5.toC, Z5.toR]
private lemma G120_C_74 : G120_C ⟨74, by decide⟩ = fun i => if i = 1 then -1 else 0 := by
  ext i; unfold G120_C; rw [G120_Z5_74]
  fin_cases i <;> simp [Q4Z5.toC4_eq, Q4Z5.coord, Z5.toC, Z5.toR]

lemma T_act_signFlip (b1 b2 b3 : Bool) (x : C3) :
    let g := signFlip_pair b1 b2 b3
    T_act g.1 g.2 (embed3 x) =
      embed3 (fun j => match j with
        | 0 => if b1 then -x 0 else x 0
        | 1 => if b2 then -x 1 else x 1
        | 2 => if b3 then -x 2 else x 2) := by
  have h59 : G120_C 59 = fun i => if i = 0 then 1 else 0 := G120_C_idx_1
  have h119 : G120_C 119 = fun i => if i = 0 then -1 else 0 := G120_C_idx_neg1
  have h14 : G120_C 14 = fun i => if i = 1 then 1 else 0 := G120_C_idx_i
  have h1 : G120_C 1 = fun i => if i = 2 then 1 else 0 := G120_C_idx_j
  have h0 : G120_C 0 = fun i => if i = 3 then 1 else 0 := G120_C_idx_k
  have h60 : G120_C 60 = fun i => if i = 3 then -1 else 0 := G120_C_60
  have h61 : G120_C 61 = fun i => if i = 2 then -1 else 0 := G120_C_61
  have h74 : G120_C 74 = fun i => if i = 1 then -1 else 0 := G120_C_74
  cases b1 <;> cases b2 <;> cases b3 <;>
    (dsimp only [signFlip_pair]; unfold T_act;
     ext j; fin_cases j <;>
       simp [h59, h119, h14, h1, h0, h60, h61, h74, G120_C_idx_1, G120_C_idx_neg1,
         G120_C_idx_i, G120_C_idx_j, G120_C_idx_k, G120_C_60, G120_C_61, G120_C_74,
         qmulC, qconjC, embed3] <;> ring)

private def r15_neg1_perm_arr : Array (Fin 15) := #[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨14, by decide⟩]
private def r15_neg1_neg_arr : Array Bool := #[false, true, false, false, false, false, false, false, false, false, false, false, false, false, false]
private def r15_neg2_perm_arr : Array (Fin 15) := #[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, ⟨6, by decide⟩, ⟨9, by decide⟩, ⟨8, by decide⟩, ⟨11, by decide⟩, ⟨10, by decide⟩, ⟨13, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩]
private def r15_neg2_neg_arr : Array Bool := #[true, false, false, false, false, false, false, false, false, false, false, false, false, false, false]

private lemma r15_neg1_perm_arr_size : r15_neg1_perm_arr.size = 15 := rfl
private lemma r15_neg1_neg_arr_size : r15_neg1_neg_arr.size = 15 := rfl
private lemma r15_neg2_perm_arr_size : r15_neg2_perm_arr.size = 15 := rfl
private lemma r15_neg2_neg_arr_size : r15_neg2_neg_arr.size = 15 := rfl

private def r15_neg1_perm (i : Fin 15) : Fin 15 := r15_neg1_perm_arr[i.val]'(by rw [r15_neg1_perm_arr_size]; exact i.isLt)
private def r15_neg1_neg (i : Fin 15) : Bool := r15_neg1_neg_arr[i.val]'(by rw [r15_neg1_neg_arr_size]; exact i.isLt)
private def r15_neg2_perm (i : Fin 15) : Fin 15 := r15_neg2_perm_arr[i.val]'(by rw [r15_neg2_perm_arr_size]; exact i.isLt)
private def r15_neg2_neg (i : Fin 15) : Bool := r15_neg2_neg_arr[i.val]'(by rw [r15_neg2_neg_arr_size]; exact i.isLt)

private lemma r15_neg1_invol (i : Fin 15) : r15_neg1_perm (r15_neg1_perm i) = i := by revert i; decide
private lemma r15_neg2_invol (i : Fin 15) : r15_neg2_perm (r15_neg2_perm i) = i := by revert i; decide

private lemma r15_neg1_spec (i : Fin 15) :
    let a := V60_Z5 (R15_idx i)
    let b := V60_Z5 (R15_idx (r15_neg1_perm i))
    let b' := if r15_neg1_neg i then b.qneg else b
    a.c0 = b'.c0 ∧ -a.c1 = b'.c1 ∧ a.c2 = b'.c2 := by revert i; decide

private lemma r15_neg2_spec (i : Fin 15) :
    let a := V60_Z5 (R15_idx i)
    let b := V60_Z5 (R15_idx (r15_neg2_perm i))
    let b' := if r15_neg2_neg i then b.qneg else b
    a.c0 = b'.c0 ∧ a.c1 = b'.c1 ∧ -a.c2 = b'.c2 := by revert i; decide

private lemma Jk_3_neg1 (m : ℕ) (x : C3) :
    (∑ i : Fin 15, (qdot3 (R15_C i) (fun j => match j with | 0 => x 0 | 1 => -x 1 | 2 => x 2)) ^ (2 * m)) =
    ∑ i : Fin 15, (qdot3 (R15_C i) x) ^ (2 * m) := by
  let e : Fin 15 ≃ Fin 15 :=
    ⟨r15_neg1_perm, r15_neg1_perm, r15_neg1_invol, r15_neg1_invol⟩
  refine Fintype.sum_equiv e _ _ fun i => ?_
  have hs := r15_neg1_spec i
  dsimp only at hs
  have hdot : qdot3 (R15_C i) (fun j => match j with | 0 => x 0 | 1 => -x 1 | 2 => x 2) =
      if r15_neg1_neg i then -qdot3 (R15_C (e i)) x else qdot3 (R15_C (e i)) x := by
    cases hb : r15_neg1_neg i <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hs ⊢
    · rcases hs with ⟨h0, h1, h2⟩
      unfold qdot3 R15_C V60_C
      simp only [Q4Z5.toC4_eq, Q4Z5.coord]
      have hc0 : (V60_Z5 (R15_idx i)).c0.toC = (V60_Z5 (R15_idx (e i))).c0.toC := congrArg Z5.toC h0
      have hc1 : (-(V60_Z5 (R15_idx i)).c1).toC = (V60_Z5 (R15_idx (e i))).c1.toC := congrArg Z5.toC h1
      have hc2 : (V60_Z5 (R15_idx i)).c2.toC = (V60_Z5 (R15_idx (e i))).c2.toC := congrArg Z5.toC h2
      rw [Z5.toC_neg] at hc1
      linear_combination (hc0 * x 0 + hc1 * x 1 + hc2 * x 2) / 4
    · rcases hs with ⟨h0, h1, h2⟩
      unfold qdot3 R15_C V60_C
      simp only [Q4Z5.toC4_eq, Q4Z5.coord]
      have hc0 : (V60_Z5 (R15_idx i)).c0.toC = (-(V60_Z5 (R15_idx (e i))).c0).toC := congrArg Z5.toC h0
      have hc1 : (-(V60_Z5 (R15_idx i)).c1).toC = (-(V60_Z5 (R15_idx (e i))).c1).toC := congrArg Z5.toC h1
      have hc2 : (V60_Z5 (R15_idx i)).c2.toC = (-(V60_Z5 (R15_idx (e i))).c2).toC := congrArg Z5.toC h2
      simp only [Z5.toC_neg] at hc0 hc1 hc2
      linear_combination (hc0 * x 0 + hc1 * x 1 + hc2 * x 2) / 4
  rw [hdot]
  split_ifs
  · exact Even.neg_pow (even_two_mul m) _
  · rfl

private lemma Jk_3_neg2 (m : ℕ) (x : C3) :
    (∑ i : Fin 15, (qdot3 (R15_C i) (fun j => match j with | 0 => x 0 | 1 => x 1 | 2 => -x 2)) ^ (2 * m)) =
    ∑ i : Fin 15, (qdot3 (R15_C i) x) ^ (2 * m) := by
  let e : Fin 15 ≃ Fin 15 :=
    ⟨r15_neg2_perm, r15_neg2_perm, r15_neg2_invol, r15_neg2_invol⟩
  refine Fintype.sum_equiv e _ _ fun i => ?_
  have hs := r15_neg2_spec i
  dsimp only at hs
  have hdot : qdot3 (R15_C i) (fun j => match j with | 0 => x 0 | 1 => x 1 | 2 => -x 2) =
      if r15_neg2_neg i then -qdot3 (R15_C (e i)) x else qdot3 (R15_C (e i)) x := by
    cases hb : r15_neg2_neg i <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hs ⊢
    · rcases hs with ⟨h0, h1, h2⟩
      unfold qdot3 R15_C V60_C
      simp only [Q4Z5.toC4_eq, Q4Z5.coord]
      have hc0 : (V60_Z5 (R15_idx i)).c0.toC = (V60_Z5 (R15_idx (e i))).c0.toC := congrArg Z5.toC h0
      have hc1 : (V60_Z5 (R15_idx i)).c1.toC = (V60_Z5 (R15_idx (e i))).c1.toC := congrArg Z5.toC h1
      have hc2 : (-(V60_Z5 (R15_idx i)).c2).toC = (V60_Z5 (R15_idx (e i))).c2.toC := congrArg Z5.toC h2
      rw [Z5.toC_neg] at hc2
      linear_combination (hc0 * x 0 + hc1 * x 1 + hc2 * x 2) / 4
    · rcases hs with ⟨h0, h1, h2⟩
      unfold qdot3 R15_C V60_C
      simp only [Q4Z5.toC4_eq, Q4Z5.coord]
      have hc0 : (V60_Z5 (R15_idx i)).c0.toC = (-(V60_Z5 (R15_idx (e i))).c0).toC := congrArg Z5.toC h0
      have hc1 : (V60_Z5 (R15_idx i)).c1.toC = (-(V60_Z5 (R15_idx (e i))).c1).toC := congrArg Z5.toC h1
      have hc2 : (-(V60_Z5 (R15_idx i)).c2).toC = (-(V60_Z5 (R15_idx (e i))).c2).toC := congrArg Z5.toC h2
      simp only [Z5.toC_neg] at hc0 hc1 hc2
      linear_combination (hc0 * x 0 + hc1 * x 1 + hc2 * x 2) / 4
  rw [hdot]
  split_ifs
  · exact Even.neg_pow (even_two_mul m) _
  · rfl

/-! ### 3. Pure-kernel homogeneous 3-variable `Z5` polynomial convolution -/

/-- Homogeneous polynomial of degree `d` in `(u, v, w)` stored as `p k i` for `u^i v^(k-i) w^(d-k)`. -/
def Hom3Z5 := ℕ → ℕ → Z5

noncomputable def evalHom3 (d : ℕ) (p : Hom3Z5) (u v w : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (k + 1),
    (p k i).toC * u ^ i * v ^ (k - i) * w ^ (d - k)

def addHom3 (p q : Hom3Z5) : Hom3Z5 := fun k i => p k i + q k i
def smulHom3 (c : ℤ) (p : Hom3Z5) : Hom3Z5 := fun k i => Z5.smul c (p k i)

def mulHom3 (d1 d2 : ℕ) (p q : Hom3Z5) : Hom3Z5 := fun k i =>
  (List.range (d1 + 1)).foldl (fun acc k1 =>
    if k1 ≤ k ∧ k - k1 ≤ d2 then
      (List.range (k1 + 1)).foldl (fun acc2 i1 =>
        if i1 ≤ i ∧ i - i1 ≤ k - k1 then
          acc2 + p k1 i1 * q (k - k1) (i - i1)
        else acc2) acc
    else acc) 0

private lemma evalHom3_add (d : ℕ) (p q : Hom3Z5) (u v w : ℂ) :
    evalHom3 d (addHom3 p q) u v w = evalHom3 d p u v w + evalHom3 d q u v w := by
  unfold evalHom3 addHom3
  simp_rw [Z5.toC_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma evalHom3_smul (d : ℕ) (c : ℤ) (p : Hom3Z5) (u v w : ℂ) :
    evalHom3 d (smulHom3 c p) u v w = (c : ℂ) * evalHom3 d p u v w := by
  unfold evalHom3 smulHom3
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Z5.toC_smul]; ring

private lemma list_range_map_sum (n : ℕ) (f : ℕ → ℂ) :
    ((List.range n).map f).sum = ∑ r ∈ Finset.range n, f r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Finset.sum_range_succ]

private lemma evalHom3_mul (d1 d2 : ℕ) (p q : Hom3Z5) (u v w : ℂ) :
    evalHom3 (d1 + d2) (mulHom3 d1 d2 p q) u v w =
      evalHom3 d1 p u v w * evalHom3 d2 q u v w := by
  have hcoeff : ∀ k i : ℕ,
      (mulHom3 d1 d2 p q k i).toC =
        ∑ k1 ∈ Finset.range (d1 + 1), ∑ i1 ∈ Finset.range (k1 + 1),
          if k1 ≤ k ∧ k - k1 ≤ d2 ∧ i1 ≤ i ∧ i - i1 ≤ k - k1 then
            (p k1 i1).toC * (q (k - k1) (i - i1)).toC
          else 0 := by
    intro k i
    unfold mulHom3
    have hfold_inner : ∀ (l : List ℕ) (z : Z5) (k1 : ℕ),
        (l.foldl (fun acc2 i1 => if i1 ≤ i ∧ i - i1 ≤ k - k1 then acc2 + p k1 i1 * q (k - k1) (i - i1) else acc2) z).toC =
          z.toC + (l.map (fun i1 => if i1 ≤ i ∧ i - i1 ≤ k - k1 then (p k1 i1).toC * (q (k - k1) (i - i1)).toC else 0)).sum := by
      intro l
      induction l with
      | nil => intro z k1; simp
      | cons hd tl ih =>
        intro z k1
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        split_ifs with h
        · rw [ih, Z5.toC_add, Z5.toC_mul]; ring
        · rw [ih]; ring
    have hfold_outer : ∀ (l : List ℕ) (z : Z5),
        (l.foldl (fun acc k1 =>
          if k1 ≤ k ∧ k - k1 ≤ d2 then
            (List.range (k1 + 1)).foldl (fun acc2 i1 =>
              if i1 ≤ i ∧ i - i1 ≤ k - k1 then acc2 + p k1 i1 * q (k - k1) (i - i1) else acc2) acc
          else acc) z).toC =
        z.toC + (l.map (fun k1 =>
          if k1 ≤ k ∧ k - k1 ≤ d2 then
            ∑ i1 ∈ Finset.range (k1 + 1),
              if i1 ≤ i ∧ i - i1 ≤ k - k1 then (p k1 i1).toC * (q (k - k1) (i - i1)).toC else 0
          else 0)).sum := by
      intro l
      induction l with
      | nil => intro z; simp
      | cons hd tl ih =>
        intro z
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        split_ifs with h
        · rw [ih, hfold_inner]
          have hsum : ((List.range (hd + 1)).map (fun i1 =>
              if i1 ≤ i ∧ i - i1 ≤ k - hd then (p hd i1).toC * (q (k - hd) (i - i1)).toC else 0)).sum =
              ∑ i1 ∈ Finset.range (hd + 1),
                if i1 ≤ i ∧ i - i1 ≤ k - hd then (p hd i1).toC * (q (k - hd) (i - i1)).toC else 0 := by
            exact list_range_map_sum (hd + 1) _
          rw [hsum]; ring
        · rw [ih]; ring
    rw [hfold_outer, Z5.toC_zero, zero_add, list_range_map_sum]
    refine Finset.sum_congr rfl fun k1 _ => ?_
    by_cases hk : k1 ≤ k ∧ k - k1 ≤ d2
    · simp only [hk, true_and, ↓reduceIte]
    · have hneg : ∀ i1, ¬(k1 ≤ k ∧ k - k1 ≤ d2 ∧ i1 ≤ i ∧ i - i1 ≤ k - k1) :=
        fun _ h => hk ⟨h.1, h.2.1⟩
      simp only [hk, hneg, ↓reduceIte, Finset.sum_const_zero]
  unfold evalHom3
  simp_rw [hcoeff]
  have hswap1 :
      (∑ x ∈ Finset.range (d1 + 1), ∑ k ∈ Finset.range (d1 + d2 + 1), ∑ i ∈ Finset.range (k + 1),
        ∑ i1 ∈ Finset.range (x + 1),
          (if x ≤ k ∧ k - x ≤ d2 ∧ i1 ≤ i ∧ i - i1 ≤ k - x then
            (p x i1).toC * (q (k - x) (i - i1)).toC else 0) * u ^ i * v ^ (k - i) * w ^ (d1 + d2 - k)) =
      ∑ k1 ∈ Finset.range (d1 + 1), ∑ i1 ∈ Finset.range (k1 + 1),
        ((p k1 i1).toC * u ^ i1 * v ^ (k1 - i1) * w ^ (d1 - k1)) *
        (∑ k2 ∈ Finset.range (d2 + 1), ∑ i2 ∈ Finset.range (k2 + 1),
          (q k2 i2).toC * u ^ i2 * v ^ (k2 - i2) * w ^ (d2 - k2)) := by
    refine Finset.sum_congr rfl fun k1 hk1 => ?_
    simp only [Finset.mem_range] at hk1
    -- Swap sums so i1 is outside k and i
    have hcomm_i1' :
        (∑ k ∈ Finset.range (d1 + d2 + 1), ∑ i ∈ Finset.range (k + 1), ∑ i1 ∈ Finset.range (k1 + 1),
          (if k1 ≤ k ∧ k - k1 ≤ d2 ∧ i1 ≤ i ∧ i - i1 ≤ k - k1 then
            (p k1 i1).toC * (q (k - k1) (i - i1)).toC else 0) * u ^ i * v ^ (k - i) * w ^ (d1 + d2 - k)) =
        ∑ i1 ∈ Finset.range (k1 + 1), ∑ k ∈ Finset.range (d1 + d2 + 1), ∑ i ∈ Finset.range (k + 1),
          (if k1 ≤ k ∧ k - k1 ≤ d2 ∧ i1 ≤ i ∧ i - i1 ≤ k - k1 then
            (p k1 i1).toC * (q (k - k1) (i - i1)).toC else 0) * u ^ i * v ^ (k - i) * w ^ (d1 + d2 - k) := by
      have h1 : ∀ k ∈ Finset.range (d1 + d2 + 1),
          (∑ i ∈ Finset.range (k + 1), ∑ i1 ∈ Finset.range (k1 + 1),
            (if k1 ≤ k ∧ k - k1 ≤ d2 ∧ i1 ≤ i ∧ i - i1 ≤ k - k1 then
              (p k1 i1).toC * (q (k - k1) (i - i1)).toC else 0) * u ^ i * v ^ (k - i) * w ^ (d1 + d2 - k)) =
          ∑ i1 ∈ Finset.range (k1 + 1), ∑ i ∈ Finset.range (k + 1),
            (if k1 ≤ k ∧ k - k1 ≤ d2 ∧ i1 ≤ i ∧ i - i1 ≤ k - k1 then
              (p k1 i1).toC * (q (k - k1) (i - i1)).toC else 0) * u ^ i * v ^ (k - i) * w ^ (d1 + d2 - k) :=
        fun k _ => Finset.sum_comm
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    rw [hcomm_i1']
    refine Finset.sum_congr rfl fun i1 hi1 => ?_
    simp only [Finset.mem_range] at hi1
    rw [Finset.mul_sum]
    -- Reindex k = k1 + k2 and i = i1 + i2!
    have hk_filt :
        (∑ k ∈ Finset.range (d1 + d2 + 1), ∑ i ∈ Finset.range (k + 1),
          (if k1 ≤ k ∧ k - k1 ≤ d2 ∧ i1 ≤ i ∧ i - i1 ≤ k - k1 then
            (p k1 i1).toC * (q (k - k1) (i - i1)).toC else 0) * u ^ i * v ^ (k - i) * w ^ (d1 + d2 - k)) =
        ∑ k ∈ (Finset.range (d1 + d2 + 1)).filter (fun k => k1 ≤ k ∧ k - k1 ≤ d2),
          ∑ i ∈ Finset.range (k + 1),
            (if i1 ≤ i ∧ i - i1 ≤ k - k1 then
              (p k1 i1).toC * (q (k - k1) (i - i1)).toC else 0) * u ^ i * v ^ (k - i) * w ^ (d1 + d2 - k) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hkk : k1 ≤ k ∧ k - k1 ≤ d2
      · simp only [hkk, hkk.1, hkk.2, true_and, ↓reduceIte]
      · have hneg : ∀ i, ¬(k1 ≤ k ∧ k - k1 ≤ d2 ∧ i1 ≤ i ∧ i - i1 ≤ k - k1) :=
          fun _ h => hkk ⟨h.1, h.2.1⟩
        simp only [hkk, hneg, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    rw [hk_filt]
    refine Finset.sum_bij (fun k _ => k - k1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
    · intro a ha b hb hab; simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
    · intro k2 hk2
      simp only [Finset.mem_range] at hk2
      refine ⟨k1 + k2, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]; omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      rw [Finset.mul_sum]
      have hi_filt :
          (∑ i ∈ Finset.range (k + 1),
            (if i1 ≤ i ∧ i - i1 ≤ k - k1 then
              (p k1 i1).toC * (q (k - k1) (i - i1)).toC else 0) * u ^ i * v ^ (k - i) * w ^ (d1 + d2 - k)) =
          ∑ i ∈ (Finset.range (k + 1)).filter (fun i => i1 ≤ i ∧ i - i1 ≤ k - k1),
            (p k1 i1).toC * (q (k - k1) (i - i1)).toC * u ^ i * v ^ (k - i) * w ^ (d1 + d2 - k) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
      rw [hi_filt]
      refine Finset.sum_bij (fun i _ => i - i1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_filter, Finset.mem_range] at ha hb; omega
      · intro i2 hi2
        simp only [Finset.mem_range] at hi2
        refine ⟨i1 + i2, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range]; omega
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi
        have hu : u ^ i = u ^ i1 * u ^ (i - i1) := by rw [← pow_add, Nat.add_sub_cancel' hi.2.1]
        have hv : v ^ (k - i) = v ^ (k1 - i1) * v ^ ((k - k1) - (i - i1)) := by
          rw [← pow_add]; congr 1; omega
        have hw : w ^ (d1 + d2 - k) = w ^ (d1 - k1) * w ^ (d2 - (k - k1)) := by
          rw [← pow_add]; congr 1; omega
        rw [hu, hv, hw]; ring
  have hL :
      (∑ x ∈ Finset.range (d1 + d2 + 1), ∑ x_1 ∈ Finset.range (x + 1),
        (∑ k1 ∈ Finset.range (d1 + 1), ∑ i1 ∈ Finset.range (k1 + 1),
          if k1 ≤ x ∧ x - k1 ≤ d2 ∧ i1 ≤ x_1 ∧ x_1 - i1 ≤ x - k1 then
            (p k1 i1).toC * (q (x - k1) (x_1 - i1)).toC
          else 0) * u ^ x_1 * v ^ (x - x_1) * w ^ (d1 + d2 - x)) =
      ∑ k1 ∈ Finset.range (d1 + 1), ∑ k ∈ Finset.range (d1 + d2 + 1), ∑ i ∈ Finset.range (k + 1),
        ∑ i1 ∈ Finset.range (k1 + 1),
          (if k1 ≤ k ∧ k - k1 ≤ d2 ∧ i1 ≤ i ∧ i - i1 ≤ k - k1 then
            (p k1 i1).toC * (q (k - k1) (i - i1)).toC else 0) * u ^ i * v ^ (k - i) * w ^ (d1 + d2 - k) := by
    have hpull : ∀ k ∈ Finset.range (d1 + d2 + 1),
        (∑ i ∈ Finset.range (k + 1),
          (∑ k1 ∈ Finset.range (d1 + 1), ∑ i1 ∈ Finset.range (k1 + 1),
            if k1 ≤ k ∧ k - k1 ≤ d2 ∧ i1 ≤ i ∧ i - i1 ≤ k - k1 then
              (p k1 i1).toC * (q (k - k1) (i - i1)).toC else 0) * u ^ i * v ^ (k - i) * w ^ (d1 + d2 - k)) =
        ∑ k1 ∈ Finset.range (d1 + 1), ∑ i ∈ Finset.range (k + 1), ∑ i1 ∈ Finset.range (k1 + 1),
          (if k1 ≤ k ∧ k - k1 ≤ d2 ∧ i1 ≤ i ∧ i - i1 ≤ k - k1 then
            (p k1 i1).toC * (q (k - k1) (i - i1)).toC else 0) * u ^ i * v ^ (k - i) * w ^ (d1 + d2 - k) := by
      intro k _
      have hin : ∀ i ∈ Finset.range (k + 1),
          (∑ k1 ∈ Finset.range (d1 + 1), ∑ i1 ∈ Finset.range (k1 + 1),
            if k1 ≤ k ∧ k - k1 ≤ d2 ∧ i1 ≤ i ∧ i - i1 ≤ k - k1 then
              (p k1 i1).toC * (q (k - k1) (i - i1)).toC else 0) * u ^ i * v ^ (k - i) * w ^ (d1 + d2 - k) =
          ∑ k1 ∈ Finset.range (d1 + 1), ∑ i1 ∈ Finset.range (k1 + 1),
            (if k1 ≤ k ∧ k - k1 ≤ d2 ∧ i1 ≤ i ∧ i - i1 ≤ k - k1 then
              (p k1 i1).toC * (q (k - k1) (i - i1)).toC else 0) * u ^ i * v ^ (k - i) * w ^ (d1 + d2 - k) := by
        intro i _; simp only [Finset.sum_mul]
      rw [Finset.sum_congr rfl hin, Finset.sum_comm]
    rw [Finset.sum_congr rfl hpull, Finset.sum_comm]
  rw [hL, hswap1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k1 _ => ?_
  rw [Finset.sum_mul]

private lemma evalHom3_congr (d : ℕ) (p q : Hom3Z5)
    (h : ∀ k : Fin (d + 1), ∀ i : Fin (k.val + 1), p k.val i.val = q k.val i.val)
    (u v w : ℂ) : evalHom3 d p u v w = evalHom3 d q u v w := by
  unfold evalHom3
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_range] at hk
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_range] at hi
  rw [h ⟨k, hk⟩ ⟨i, hi⟩]

/-! ### 4. Exact `Z5` verification of `J6, J10, P12, P20, S20` on `{x₄ = 0}` -/

private def J2_hom : Hom3Z5 := fun k i =>
  match k, i with
  | 0, 0 => ⟨1, 0⟩
  | 1, 0 => ⟨1, 0⟩
  | 1, 1 => ⟨1, 0⟩
  | _, _ => 0

private lemma evalHom3_J2 (u v w : ℂ) : evalHom3 1 J2_hom u v w = u + v + w := by
  unfold evalHom3 J2_hom
  simp [Finset.sum_range_succ, Z5.toC, Z5.toR]; ring

private def J6_32_hom : Hom3Z5 := fun k i =>
  match k, i with
  | 0, 0 => ⟨70, 0⟩
  | 1, 0 => ⟨195, -15⟩
  | 1, 1 => ⟨195, 15⟩
  | 2, 0 => ⟨195, 15⟩
  | 2, 1 => ⟨540, 0⟩
  | 2, 2 => ⟨195, -15⟩
  | 3, 0 => ⟨70, 0⟩
  | 3, 1 => ⟨195, -15⟩
  | 3, 2 => ⟨195, 15⟩
  | 3, 3 => ⟨70, 0⟩
  | _, _ => 0

private lemma evalHom3_J6_32 (u v w : ℂ) : evalHom3 3 J6_32_hom u v w = 32 * J6_uvw u v w := by
  unfold evalHom3 J6_32_hom J6_uvw s5C
  simp [Finset.sum_range_succ, Z5.toC, Z5.toR]; ring

private def J10_128_hom : Hom3Z5 := fun k i =>
  match k, i with
  | 0, 0 => ⟨190, 0⟩
  | 1, 0 => ⟨765, -135⟩
  | 1, 1 => ⟨765, 135⟩
  | 2, 0 => ⟨1470, -210⟩
  | 2, 1 => ⟨5040, 0⟩
  | 2, 2 => ⟨1470, 210⟩
  | 3, 0 => ⟨1470, 210⟩
  | 3, 1 => ⟨6300, 0⟩
  | 3, 2 => ⟨6300, 0⟩
  | 3, 3 => ⟨1470, -210⟩
  | 4, 0 => ⟨765, 135⟩
  | 4, 1 => ⟨5040, 0⟩
  | 4, 2 => ⟨6300, 0⟩
  | 4, 3 => ⟨5040, 0⟩
  | 4, 4 => ⟨765, -135⟩
  | 5, 0 => ⟨190, 0⟩
  | 5, 1 => ⟨765, -135⟩
  | 5, 2 => ⟨1470, -210⟩
  | 5, 3 => ⟨1470, 210⟩
  | 5, 4 => ⟨765, 135⟩
  | 5, 5 => ⟨190, 0⟩
  | _, _ => 0

private lemma evalHom3_J10_128 (u v w : ℂ) : evalHom3 5 J10_128_hom u v w = 128 * J10_uvw u v w := by
  unfold evalHom3 J10_128_hom J10_uvw s5C
  simp [Finset.sum_range_succ, Z5.toC, Z5.toR]; ring

private def R15_raw_hom (n : ℕ) : Hom3Z5 := fun k i =>
  let coeff : ℤ := (Nat.choose (2 * n) (2 * k) * Nat.choose (2 * k) (2 * i) : ℕ)
  Z5.smul coeff ((List.finRange 15).foldl (fun acc idx =>
    let q := V60_Z5 (R15_idx idx)
    acc + (q.c0 * q.c0).pow i * (q.c1 * q.c1).pow (k - i) * (q.c2 * q.c2).pow (n - k)) 0)

private def V60_raw_hom (n : ℕ) : Hom3Z5 := fun k i =>
  let coeff : ℤ := (Nat.choose (2 * n) (2 * k) * Nat.choose (2 * k) (2 * i) : ℕ)
  Z5.smul coeff ((List.finRange 60).foldl (fun acc idx =>
    let q := V60_Z5 idx
    acc + (q.c0 * q.c0).pow i * (q.c1 * q.c1).pow (k - i) * (q.c2 * q.c2).pow (n - k)) 0)

private lemma evalHom3_R15_raw (n : ℕ) (x : C3) :
    evalHom3 n (R15_raw_hom n) (x 0 ^ 2) (x 1 ^ 2) (x 2 ^ 2) =
      (4 : ℂ) ^ (2 * n) * ∑ i : Fin 15, (qdot3 (R15_C i) x) ^ (2 * n) := by
  have hinv : (4 : ℂ) * ∑ i : Fin 15, (qdot3 (R15_C i) x) ^ (2 * n) =
      ∑ i : Fin 15,
        ((R15_C i 0 * x 0 + R15_C i 1 * x 1 + R15_C i 2 * x 2) ^ (2 * n)
         + (R15_C i 0 * x 0 + R15_C i 1 * x 1 - R15_C i 2 * x 2) ^ (2 * n)
         + (R15_C i 0 * x 0 - R15_C i 1 * x 1 + R15_C i 2 * x 2) ^ (2 * n)
         + (R15_C i 0 * x 0 - R15_C i 1 * x 1 - R15_C i 2 * x 2) ^ (2 * n)) := by
    have h1 := Jk_3_neg2 n x
    have h2 := Jk_3_neg1 n x
    have h3 := Jk_3_neg2 n (fun j => match j with | 0 => x 0 | 1 => -x 1 | 2 => x 2)
    rw [h2] at h3
    have hsum : (4 : ℂ) * ∑ i : Fin 15, (qdot3 (R15_C i) x) ^ (2 * n) =
        (∑ i : Fin 15, (qdot3 (R15_C i) x) ^ (2 * n))
        + (∑ i : Fin 15, (qdot3 (R15_C i) (fun j => match j with | 0 => x 0 | 1 => x 1 | 2 => -x 2)) ^ (2 * n))
        + (∑ i : Fin 15, (qdot3 (R15_C i) (fun j => match j with | 0 => x 0 | 1 => -x 1 | 2 => x 2)) ^ (2 * n))
        + (∑ i : Fin 15, (qdot3 (R15_C i) (fun j => match j with | 0 => x 0 | 1 => -x 1 | 2 => -x 2)) ^ (2 * n)) := by
      rw [h1, h2]; have h3' : (fun j : Fin 3 => match j with | 0 => x 0 | 1 => -x 1 | 2 => -x 2) =
        (fun j : Fin 3 => match j with
          | 0 => (fun l : Fin 3 => match l with | 0 => x 0 | 1 => -x 1 | 2 => x 2) 0
          | 1 => (fun l : Fin 3 => match l with | 0 => x 0 | 1 => -x 1 | 2 => x 2) 1
          | 2 => -(fun l : Fin 3 => match l with | 0 => x 0 | 1 => -x 1 | 2 => x 2) 2) := by
        ext j; fin_cases j <;> rfl
      rw [h3', h3]; ring
    rw [hsum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by simp [qdot3]; ring
  simp_rw [even_trinomial_sum] at hinv
  rw [← Finset.mul_sum] at hinv
  have hdiv : ∑ i : Fin 15, (qdot3 (R15_C i) x) ^ (2 * n) =
      ∑ idx : Fin 15, ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
        ((Nat.choose (2 * n) (2 * k) * Nat.choose (2 * k) (2 * i) : ℕ) : ℂ) *
          ((R15_C idx 0 * x 0) ^ 2) ^ i * ((R15_C idx 1 * x 1) ^ 2) ^ (k - i) * ((R15_C idx 2 * x 2) ^ 2) ^ (n - k) := by
    linear_combination hinv / 4
  rw [hdiv]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold evalHom3 R15_raw_hom
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_range] at hk
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_range] at hi
  rw [Z5.toC_smul]
  have hfold : ∀ (l : List (Fin 15)) (init : Z5),
      (l.foldl (fun acc idx => acc +
        ((V60_Z5 (R15_idx idx)).c0 * (V60_Z5 (R15_idx idx)).c0).pow i *
        ((V60_Z5 (R15_idx idx)).c1 * (V60_Z5 (R15_idx idx)).c1).pow (k - i) *
        ((V60_Z5 (R15_idx idx)).c2 * (V60_Z5 (R15_idx idx)).c2).pow (n - k)) init).toC =
      init.toC + (l.map (fun idx =>
        (((V60_Z5 (R15_idx idx)).c0 * (V60_Z5 (R15_idx idx)).c0).pow i *
         ((V60_Z5 (R15_idx idx)).c1 * (V60_Z5 (R15_idx idx)).c1).pow (k - i) *
         ((V60_Z5 (R15_idx idx)).c2 * (V60_Z5 (R15_idx idx)).c2).pow (n - k)).toC)).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons hd tl ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Z5.toC_add]; ring
  rw [hfold, Z5.toC_zero, zero_add, ← Fin.sum_univ_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun idx _ => ?_
  simp only [Z5.toC_mul, Z5.toC_pow]
  have h0 : (V60_Z5 (R15_idx idx)).c0.toC = 4 * R15_C idx 0 := by rw [R15_C, V60_C, Q4Z5.toC4_eq]; simp [Q4Z5.coord]; ring
  have h1 : (V60_Z5 (R15_idx idx)).c1.toC = 4 * R15_C idx 1 := by rw [R15_C, V60_C, Q4Z5.toC4_eq]; simp [Q4Z5.coord]; ring
  have h2 : (V60_Z5 (R15_idx idx)).c2.toC = 4 * R15_C idx 2 := by rw [R15_C, V60_C, Q4Z5.toC4_eq]; simp [Q4Z5.coord]; ring
  rw [h0, h1, h2]
  have hpow4 : (4 : ℂ) ^ (2 * n) = ((4 : ℂ) ^ 2) ^ i * ((4 : ℂ) ^ 2) ^ (k - i) * ((4 : ℂ) ^ 2) ^ (n - k) := by
    rw [← pow_add, ← pow_add, ← pow_mul]
    congr 1; omega
  rw [hpow4]; push_cast; ring

private lemma evalHom3_V60_raw (n : ℕ) (x : C3) :
    evalHom3 n (V60_raw_hom n) (x 0 ^ 2) (x 1 ^ 2) (x 2 ^ 2) =
      (4 : ℂ) ^ (2 * n) * Pk (2 * n) (embed3 x) := by
  have hsf : ∀ b2 b3 : Bool,
      Pk (2 * n) (embed3 (fun j => match j with
        | 0 => x 0 | 1 => if b2 then -x 1 else x 1 | 2 => if b3 then -x 2 else x 2)) =
      Pk (2 * n) (embed3 x) := fun b2 b3 => by
    have h := T_act_signFlip false b2 b3 x
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [← h, Pk_even_T_act]
  have hinv : (4 : ℂ) * Pk (2 * n) (embed3 x) =
      ∑ i : Fin 60,
        ((V60_C i 0 * x 0 + V60_C i 1 * x 1 + V60_C i 2 * x 2) ^ (2 * n)
         + (V60_C i 0 * x 0 + V60_C i 1 * x 1 - V60_C i 2 * x 2) ^ (2 * n)
         + (V60_C i 0 * x 0 - V60_C i 1 * x 1 + V60_C i 2 * x 2) ^ (2 * n)
         + (V60_C i 0 * x 0 - V60_C i 1 * x 1 - V60_C i 2 * x 2) ^ (2 * n)) := by
    have hsum : (4 : ℂ) * Pk (2 * n) (embed3 x) =
        Pk (2 * n) (embed3 x)
        + Pk (2 * n) (embed3 (fun j => match j with | 0 => x 0 | 1 => x 1 | 2 => -x 2))
        + Pk (2 * n) (embed3 (fun j => match j with | 0 => x 0 | 1 => -x 1 | 2 => x 2))
        + Pk (2 * n) (embed3 (fun j => match j with | 0 => x 0 | 1 => -x 1 | 2 => -x 2)) := by
      have hft := hsf false true; have htf := hsf true false; have htt := hsf true true
      simp only [Bool.false_eq_true, ↓reduceIte] at hft htf htt
      rw [hft, htf, htt]; ring
    rw [hsum]; unfold Pk
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by simp [qdotC_V60_embed3]; ring
  simp_rw [even_trinomial_sum] at hinv
  rw [← Finset.mul_sum] at hinv
  have hdiv : Pk (2 * n) (embed3 x) =
      ∑ idx : Fin 60, ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (k + 1),
        ((Nat.choose (2 * n) (2 * k) * Nat.choose (2 * k) (2 * i) : ℕ) : ℂ) *
          ((V60_C idx 0 * x 0) ^ 2) ^ i * ((V60_C idx 1 * x 1) ^ 2) ^ (k - i) * ((V60_C idx 2 * x 2) ^ 2) ^ (n - k) := by
    linear_combination hinv / 4
  rw [hdiv]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold evalHom3 V60_raw_hom
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_range] at hk
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_range] at hi
  rw [Z5.toC_smul]
  have hfold : ∀ (l : List (Fin 60)) (init : Z5),
      (l.foldl (fun acc idx => acc +
        ((V60_Z5 idx).c0 * (V60_Z5 idx).c0).pow i *
        ((V60_Z5 idx).c1 * (V60_Z5 idx).c1).pow (k - i) *
        ((V60_Z5 idx).c2 * (V60_Z5 idx).c2).pow (n - k)) init).toC =
      init.toC + (l.map (fun idx =>
        (((V60_Z5 idx).c0 * (V60_Z5 idx).c0).pow i *
         ((V60_Z5 idx).c1 * (V60_Z5 idx).c1).pow (k - i) *
         ((V60_Z5 idx).c2 * (V60_Z5 idx).c2).pow (n - k)).toC)).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons hd tl ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Z5.toC_add]; ring
  rw [hfold, Z5.toC_zero, zero_add, ← Fin.sum_univ_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun idx _ => ?_
  simp only [Z5.toC_mul, Z5.toC_pow]
  have h0 : (V60_Z5 idx).c0.toC = 4 * V60_C idx 0 := by rw [V60_C, Q4Z5.toC4_eq]; simp [Q4Z5.coord]; ring
  have h1 : (V60_Z5 idx).c1.toC = 4 * V60_C idx 1 := by rw [V60_C, Q4Z5.toC4_eq]; simp [Q4Z5.coord]; ring
  have h2 : (V60_Z5 idx).c2.toC = 4 * V60_C idx 2 := by rw [V60_C, Q4Z5.toC4_eq]; simp [Q4Z5.coord]; ring
  rw [h0, h1, h2]
  have hpow4 : (4 : ℂ) ^ (2 * n) = ((4 : ℂ) ^ 2) ^ i * ((4 : ℂ) ^ 2) ^ (k - i) * ((4 : ℂ) ^ 2) ^ (n - k) := by
    rw [← pow_add, ← pow_add, ← pow_mul]; congr 1; omega
  rw [hpow4]; push_cast; ring

-- Pure-kernel decide checks for J6, J10, P12, P20!
private lemma J6_raw_eq : ∀ k : Fin 4, ∀ i : Fin (k.val + 1),
    R15_raw_hom 3 k.val i.val = smulHom3 128 J6_32_hom k.val i.val := by decide

private lemma J10_raw_eq : ∀ k : Fin 6, ∀ i : Fin (k.val + 1),
    R15_raw_hom 5 k.val i.val = smulHom3 8192 J10_128_hom k.val i.val := by decide

theorem J6_3_eq_uvw (x : C3) : J6_3 x = J6_uvw (x 0 ^ 2) (x 1 ^ 2) (x 2 ^ 2) := by
  have h1 := evalHom3_R15_raw 3 x
  have h2 := evalHom3_congr 3 (R15_raw_hom 3) (smulHom3 128 J6_32_hom) J6_raw_eq (x 0 ^ 2) (x 1 ^ 2) (x 2 ^ 2)
  rw [h2, evalHom3_smul, evalHom3_J6_32] at h1
  unfold J6_3
  linear_combination -h1 / (4 : ℂ) ^ 6

theorem J10_3_eq_uvw (x : C3) : J10_3 x = J10_uvw (x 0 ^ 2) (x 1 ^ 2) (x 2 ^ 2) := by
  have h1 := evalHom3_R15_raw 5 x
  have h2 := evalHom3_congr 5 (R15_raw_hom 5) (smulHom3 8192 J10_128_hom) J10_raw_eq (x 0 ^ 2) (x 1 ^ 2) (x 2 ^ 2)
  rw [h2, evalHom3_smul, evalHom3_J10_128] at h1
  unfold J10_3
  linear_combination -h1 / (4 : ℂ) ^ 10

-- Flat precomputed literal tables for intermediate powers of J2 and 32*J6 (O(1) lookup in kernel)
private def J2_2_lit : Hom3Z5 := fun k i =>
  match k, i with
  | 0, 0 => ⟨1, 0⟩
  | 1, 0 => ⟨2, 0⟩
  | 1, 1 => ⟨2, 0⟩
  | 2, 0 => ⟨1, 0⟩
  | 2, 1 => ⟨2, 0⟩
  | 2, 2 => ⟨1, 0⟩
  | _, _ => 0

private def J2_3_lit : Hom3Z5 := fun k i =>
  match k, i with
  | 0, 0 => ⟨1, 0⟩
  | 1, 0 => ⟨3, 0⟩
  | 1, 1 => ⟨3, 0⟩
  | 2, 0 => ⟨3, 0⟩
  | 2, 1 => ⟨6, 0⟩
  | 2, 2 => ⟨3, 0⟩
  | 3, 0 => ⟨1, 0⟩
  | 3, 1 => ⟨3, 0⟩
  | 3, 2 => ⟨3, 0⟩
  | 3, 3 => ⟨1, 0⟩
  | _, _ => 0

private def J2_4_lit : Hom3Z5 := fun k i =>
  match k, i with
  | 0, 0 => ⟨1, 0⟩
  | 1, 0 => ⟨4, 0⟩
  | 1, 1 => ⟨4, 0⟩
  | 2, 0 => ⟨6, 0⟩
  | 2, 1 => ⟨12, 0⟩
  | 2, 2 => ⟨6, 0⟩
  | 3, 0 => ⟨4, 0⟩
  | 3, 1 => ⟨12, 0⟩
  | 3, 2 => ⟨12, 0⟩
  | 3, 3 => ⟨4, 0⟩
  | 4, 0 => ⟨1, 0⟩
  | 4, 1 => ⟨4, 0⟩
  | 4, 2 => ⟨6, 0⟩
  | 4, 3 => ⟨4, 0⟩
  | 4, 4 => ⟨1, 0⟩
  | _, _ => 0

private def J2_5_lit : Hom3Z5 := fun k i =>
  match k, i with
  | 0, 0 => ⟨1, 0⟩
  | 1, 0 => ⟨5, 0⟩
  | 1, 1 => ⟨5, 0⟩
  | 2, 0 => ⟨10, 0⟩
  | 2, 1 => ⟨20, 0⟩
  | 2, 2 => ⟨10, 0⟩
  | 3, 0 => ⟨10, 0⟩
  | 3, 1 => ⟨30, 0⟩
  | 3, 2 => ⟨30, 0⟩
  | 3, 3 => ⟨10, 0⟩
  | 4, 0 => ⟨5, 0⟩
  | 4, 1 => ⟨20, 0⟩
  | 4, 2 => ⟨30, 0⟩
  | 4, 3 => ⟨20, 0⟩
  | 4, 4 => ⟨5, 0⟩
  | 5, 0 => ⟨1, 0⟩
  | 5, 1 => ⟨5, 0⟩
  | 5, 2 => ⟨10, 0⟩
  | 5, 3 => ⟨10, 0⟩
  | 5, 4 => ⟨5, 0⟩
  | 5, 5 => ⟨1, 0⟩
  | _, _ => 0

private def J2_6_lit : Hom3Z5 := fun k i =>
  match k, i with
  | 0, 0 => ⟨1, 0⟩
  | 1, 0 => ⟨6, 0⟩
  | 1, 1 => ⟨6, 0⟩
  | 2, 0 => ⟨15, 0⟩
  | 2, 1 => ⟨30, 0⟩
  | 2, 2 => ⟨15, 0⟩
  | 3, 0 => ⟨20, 0⟩
  | 3, 1 => ⟨60, 0⟩
  | 3, 2 => ⟨60, 0⟩
  | 3, 3 => ⟨20, 0⟩
  | 4, 0 => ⟨15, 0⟩
  | 4, 1 => ⟨60, 0⟩
  | 4, 2 => ⟨90, 0⟩
  | 4, 3 => ⟨60, 0⟩
  | 4, 4 => ⟨15, 0⟩
  | 5, 0 => ⟨6, 0⟩
  | 5, 1 => ⟨30, 0⟩
  | 5, 2 => ⟨60, 0⟩
  | 5, 3 => ⟨60, 0⟩
  | 5, 4 => ⟨30, 0⟩
  | 5, 5 => ⟨6, 0⟩
  | 6, 0 => ⟨1, 0⟩
  | 6, 1 => ⟨6, 0⟩
  | 6, 2 => ⟨15, 0⟩
  | 6, 3 => ⟨20, 0⟩
  | 6, 4 => ⟨15, 0⟩
  | 6, 5 => ⟨6, 0⟩
  | 6, 6 => ⟨1, 0⟩
  | _, _ => 0

private def J2_7_lit : Hom3Z5 := fun k i =>
  match k, i with
  | 0, 0 => ⟨1, 0⟩
  | 1, 0 => ⟨7, 0⟩
  | 1, 1 => ⟨7, 0⟩
  | 2, 0 => ⟨21, 0⟩
  | 2, 1 => ⟨42, 0⟩
  | 2, 2 => ⟨21, 0⟩
  | 3, 0 => ⟨35, 0⟩
  | 3, 1 => ⟨105, 0⟩
  | 3, 2 => ⟨105, 0⟩
  | 3, 3 => ⟨35, 0⟩
  | 4, 0 => ⟨35, 0⟩
  | 4, 1 => ⟨140, 0⟩
  | 4, 2 => ⟨210, 0⟩
  | 4, 3 => ⟨140, 0⟩
  | 4, 4 => ⟨35, 0⟩
  | 5, 0 => ⟨21, 0⟩
  | 5, 1 => ⟨105, 0⟩
  | 5, 2 => ⟨210, 0⟩
  | 5, 3 => ⟨210, 0⟩
  | 5, 4 => ⟨105, 0⟩
  | 5, 5 => ⟨21, 0⟩
  | 6, 0 => ⟨7, 0⟩
  | 6, 1 => ⟨42, 0⟩
  | 6, 2 => ⟨105, 0⟩
  | 6, 3 => ⟨140, 0⟩
  | 6, 4 => ⟨105, 0⟩
  | 6, 5 => ⟨42, 0⟩
  | 6, 6 => ⟨7, 0⟩
  | 7, 0 => ⟨1, 0⟩
  | 7, 1 => ⟨7, 0⟩
  | 7, 2 => ⟨21, 0⟩
  | 7, 3 => ⟨35, 0⟩
  | 7, 4 => ⟨35, 0⟩
  | 7, 5 => ⟨21, 0⟩
  | 7, 6 => ⟨7, 0⟩
  | 7, 7 => ⟨1, 0⟩
  | _, _ => 0

private def J2_10_lit : Hom3Z5 := fun k i =>
  match k, i with
  | 0, 0 => ⟨1, 0⟩
  | 1, 0 => ⟨10, 0⟩
  | 1, 1 => ⟨10, 0⟩
  | 2, 0 => ⟨45, 0⟩
  | 2, 1 => ⟨90, 0⟩
  | 2, 2 => ⟨45, 0⟩
  | 3, 0 => ⟨120, 0⟩
  | 3, 1 => ⟨360, 0⟩
  | 3, 2 => ⟨360, 0⟩
  | 3, 3 => ⟨120, 0⟩
  | 4, 0 => ⟨210, 0⟩
  | 4, 1 => ⟨840, 0⟩
  | 4, 2 => ⟨1260, 0⟩
  | 4, 3 => ⟨840, 0⟩
  | 4, 4 => ⟨210, 0⟩
  | 5, 0 => ⟨252, 0⟩
  | 5, 1 => ⟨1260, 0⟩
  | 5, 2 => ⟨2520, 0⟩
  | 5, 3 => ⟨2520, 0⟩
  | 5, 4 => ⟨1260, 0⟩
  | 5, 5 => ⟨252, 0⟩
  | 6, 0 => ⟨210, 0⟩
  | 6, 1 => ⟨1260, 0⟩
  | 6, 2 => ⟨3150, 0⟩
  | 6, 3 => ⟨4200, 0⟩
  | 6, 4 => ⟨3150, 0⟩
  | 6, 5 => ⟨1260, 0⟩
  | 6, 6 => ⟨210, 0⟩
  | 7, 0 => ⟨120, 0⟩
  | 7, 1 => ⟨840, 0⟩
  | 7, 2 => ⟨2520, 0⟩
  | 7, 3 => ⟨4200, 0⟩
  | 7, 4 => ⟨4200, 0⟩
  | 7, 5 => ⟨2520, 0⟩
  | 7, 6 => ⟨840, 0⟩
  | 7, 7 => ⟨120, 0⟩
  | 8, 0 => ⟨45, 0⟩
  | 8, 1 => ⟨360, 0⟩
  | 8, 2 => ⟨1260, 0⟩
  | 8, 3 => ⟨2520, 0⟩
  | 8, 4 => ⟨3150, 0⟩
  | 8, 5 => ⟨2520, 0⟩
  | 8, 6 => ⟨1260, 0⟩
  | 8, 7 => ⟨360, 0⟩
  | 8, 8 => ⟨45, 0⟩
  | 9, 0 => ⟨10, 0⟩
  | 9, 1 => ⟨90, 0⟩
  | 9, 2 => ⟨360, 0⟩
  | 9, 3 => ⟨840, 0⟩
  | 9, 4 => ⟨1260, 0⟩
  | 9, 5 => ⟨1260, 0⟩
  | 9, 6 => ⟨840, 0⟩
  | 9, 7 => ⟨360, 0⟩
  | 9, 8 => ⟨90, 0⟩
  | 9, 9 => ⟨10, 0⟩
  | 10, 0 => ⟨1, 0⟩
  | 10, 1 => ⟨10, 0⟩
  | 10, 2 => ⟨45, 0⟩
  | 10, 3 => ⟨120, 0⟩
  | 10, 4 => ⟨210, 0⟩
  | 10, 5 => ⟨252, 0⟩
  | 10, 6 => ⟨210, 0⟩
  | 10, 7 => ⟨120, 0⟩
  | 10, 8 => ⟨45, 0⟩
  | 10, 9 => ⟨10, 0⟩
  | 10, 10 => ⟨1, 0⟩
  | _, _ => 0

private def J6_2_lit : Hom3Z5 := fun k i =>
  match k, i with
  | 0, 0 => ⟨4900, 0⟩
  | 1, 0 => ⟨27300, -2100⟩
  | 1, 1 => ⟨27300, 2100⟩
  | 2, 0 => ⟨66450, -3750⟩
  | 2, 1 => ⟨149400, 0⟩
  | 2, 2 => ⟨66450, 3750⟩
  | 3, 0 => ⟨83600, 0⟩
  | 3, 1 => ⟨316200, -6600⟩
  | 3, 2 => ⟨316200, 6600⟩
  | 3, 3 => ⟨83600, 0⟩
  | 4, 0 => ⟨66450, 3750⟩
  | 4, 1 => ⟨316200, 6600⟩
  | 4, 2 => ⟨513000, 0⟩
  | 4, 3 => ⟨316200, -6600⟩
  | 4, 4 => ⟨66450, -3750⟩
  | 5, 0 => ⟨27300, 2100⟩
  | 5, 1 => ⟨149400, 0⟩
  | 5, 2 => ⟨316200, -6600⟩
  | 5, 3 => ⟨316200, 6600⟩
  | 5, 4 => ⟨149400, 0⟩
  | 5, 5 => ⟨27300, -2100⟩
  | 6, 0 => ⟨4900, 0⟩
  | 6, 1 => ⟨27300, -2100⟩
  | 6, 2 => ⟨66450, -3750⟩
  | 6, 3 => ⟨83600, 0⟩
  | 6, 4 => ⟨66450, 3750⟩
  | 6, 5 => ⟨27300, 2100⟩
  | 6, 6 => ⟨4900, 0⟩
  | _, _ => 0

private def J6_3_lit : Hom3Z5 := fun k i =>
  match k, i with
  | 0, 0 => ⟨343000, 0⟩
  | 1, 0 => ⟨2866500, -220500⟩
  | 1, 1 => ⟨2866500, 220500⟩
  | 2, 0 => ⟨11088000, -1008000⟩
  | 2, 1 => ⟨23436000, 0⟩
  | 2, 2 => ⟨11088000, 1008000⟩
  | 3, 0 => ⟨24600000, -1728000⟩
  | 3, 1 => ⟨85122000, -2826000⟩
  | 3, 2 => ⟨85122000, 2826000⟩
  | 3, 3 => ⟨24600000, 1728000⟩
  | 4, 0 => ⟨35541000, -873000⟩
  | 4, 1 => ⟨172998000, -4770000⟩
  | 4, 2 => ⟨275724000, 0⟩
  | 4, 3 => ⟨172998000, 4770000⟩
  | 4, 4 => ⟨35541000, 873000⟩
  | 5, 0 => ⟨35541000, 873000⟩
  | 5, 1 => ⟨214866000, 0⟩
  | 5, 2 => ⟨479988000, -2628000⟩
  | 5, 3 => ⟨479988000, 2628000⟩
  | 5, 4 => ⟨214866000, 0⟩
  | 5, 5 => ⟨35541000, -873000⟩
  | 6, 0 => ⟨24600000, 1728000⟩
  | 6, 1 => ⟨172998000, 4770000⟩
  | 6, 2 => ⟨479988000, 2628000⟩
  | 6, 3 => ⟨661560000, 0⟩
  | 6, 4 => ⟨479988000, -2628000⟩
  | 6, 5 => ⟨172998000, -4770000⟩
  | 6, 6 => ⟨24600000, -1728000⟩
  | 7, 0 => ⟨11088000, 1008000⟩
  | 7, 1 => ⟨85122000, 2826000⟩
  | 7, 2 => ⟨275724000, 0⟩
  | 7, 3 => ⟨479988000, -2628000⟩
  | 7, 4 => ⟨479988000, 2628000⟩
  | 7, 5 => ⟨275724000, 0⟩
  | 7, 6 => ⟨85122000, -2826000⟩
  | 7, 7 => ⟨11088000, -1008000⟩
  | 8, 0 => ⟨2866500, 220500⟩
  | 8, 1 => ⟨23436000, 0⟩
  | 8, 2 => ⟨85122000, -2826000⟩
  | 8, 3 => ⟨172998000, -4770000⟩
  | 8, 4 => ⟨214866000, 0⟩
  | 8, 5 => ⟨172998000, 4770000⟩
  | 8, 6 => ⟨85122000, 2826000⟩
  | 8, 7 => ⟨23436000, 0⟩
  | 8, 8 => ⟨2866500, -220500⟩
  | 9, 0 => ⟨343000, 0⟩
  | 9, 1 => ⟨2866500, -220500⟩
  | 9, 2 => ⟨11088000, -1008000⟩
  | 9, 3 => ⟨24600000, -1728000⟩
  | 9, 4 => ⟨35541000, -873000⟩
  | 9, 5 => ⟨35541000, 873000⟩
  | 9, 6 => ⟨24600000, 1728000⟩
  | 9, 7 => ⟨11088000, 1008000⟩
  | 9, 8 => ⟨2866500, 220500⟩
  | 9, 9 => ⟨343000, 0⟩
  | _, _ => 0

private def J2_2_J6_lit : Hom3Z5 := fun k i =>
  match k, i with
  | 0, 0 => ⟨70, 0⟩
  | 1, 0 => ⟨335, -15⟩
  | 1, 1 => ⟨335, 15⟩
  | 2, 0 => ⟨655, -15⟩
  | 2, 1 => ⟨1460, 0⟩
  | 2, 2 => ⟨655, 15⟩
  | 3, 0 => ⟨655, 15⟩
  | 3, 1 => ⟨2250, 0⟩
  | 3, 2 => ⟨2250, 0⟩
  | 3, 3 => ⟨655, -15⟩
  | 4, 0 => ⟨335, 15⟩
  | 4, 1 => ⟨1460, 0⟩
  | 4, 2 => ⟨2250, 0⟩
  | 4, 3 => ⟨1460, 0⟩
  | 4, 4 => ⟨335, -15⟩
  | 5, 0 => ⟨70, 0⟩
  | 5, 1 => ⟨335, -15⟩
  | 5, 2 => ⟨655, -15⟩
  | 5, 3 => ⟨655, 15⟩
  | 5, 4 => ⟨335, 15⟩
  | 5, 5 => ⟨70, 0⟩
  | _, _ => 0

private lemma J2_2_lit_eq : ∀ k : Fin 3, ∀ i : Fin (k.val + 1), J2_2_lit k.val i.val = mulHom3 1 1 J2_hom J2_hom k.val i.val := by decide
private lemma J2_3_lit_eq : ∀ k : Fin 4, ∀ i : Fin (k.val + 1), J2_3_lit k.val i.val = mulHom3 2 1 J2_2_lit J2_hom k.val i.val := by decide
private lemma J2_4_lit_eq : ∀ k : Fin 5, ∀ i : Fin (k.val + 1), J2_4_lit k.val i.val = mulHom3 2 2 J2_2_lit J2_2_lit k.val i.val := by decide
private lemma J2_5_lit_eq : ∀ k : Fin 6, ∀ i : Fin (k.val + 1), J2_5_lit k.val i.val = mulHom3 4 1 J2_4_lit J2_hom k.val i.val := by decide
private lemma J2_6_lit_eq : ∀ k : Fin 7, ∀ i : Fin (k.val + 1), J2_6_lit k.val i.val = mulHom3 3 3 J2_3_lit J2_3_lit k.val i.val := by decide
private lemma J2_7_lit_eq : ∀ k : Fin 8, ∀ i : Fin (k.val + 1), J2_7_lit k.val i.val = mulHom3 5 2 J2_5_lit J2_2_lit k.val i.val := by decide
private lemma J2_10_lit_eq : ∀ k : Fin 11, ∀ i : Fin (k.val + 1), J2_10_lit k.val i.val = mulHom3 5 5 J2_5_lit J2_5_lit k.val i.val := by decide
private lemma J6_2_lit_eq : ∀ k : Fin 7, ∀ i : Fin (k.val + 1), J6_2_lit k.val i.val = mulHom3 3 3 J6_32_hom J6_32_hom k.val i.val := by decide
private lemma J6_3_lit_eq : ∀ k : Fin 10, ∀ i : Fin (k.val + 1), J6_3_lit k.val i.val = mulHom3 6 3 J6_2_lit J6_32_hom k.val i.val := by decide
private lemma J2_2_J6_lit_eq : ∀ k : Fin 6, ∀ i : Fin (k.val + 1), J2_2_J6_lit k.val i.val = mulHom3 2 3 J2_2_lit J6_32_hom k.val i.val := by decide

private lemma evalHom3_mul_eq (d d1 d2 : ℕ) (hd : d = d1 + d2) (p q : Hom3Z5) (u v w : ℂ) :
    evalHom3 d (mulHom3 d1 d2 p q) u v w = evalHom3 d1 p u v w * evalHom3 d2 q u v w := by
  subst hd; exact evalHom3_mul d1 d2 p q u v w

private lemma evalHom3_J2_2 (u v w : ℂ) : evalHom3 2 J2_2_lit u v w = (u + v + w) ^ 2 := by
  rw [evalHom3_congr 2 J2_2_lit _ J2_2_lit_eq, evalHom3_mul_eq 2 1 1 rfl, evalHom3_J2]; ring
private lemma evalHom3_J2_3 (u v w : ℂ) : evalHom3 3 J2_3_lit u v w = (u + v + w) ^ 3 := by
  rw [evalHom3_congr 3 J2_3_lit _ J2_3_lit_eq, evalHom3_mul_eq 3 2 1 rfl, evalHom3_J2_2, evalHom3_J2]; ring
private lemma evalHom3_J2_4 (u v w : ℂ) : evalHom3 4 J2_4_lit u v w = (u + v + w) ^ 4 := by
  rw [evalHom3_congr 4 J2_4_lit _ J2_4_lit_eq, evalHom3_mul_eq 4 2 2 rfl, evalHom3_J2_2]; ring
private lemma evalHom3_J2_5 (u v w : ℂ) : evalHom3 5 J2_5_lit u v w = (u + v + w) ^ 5 := by
  rw [evalHom3_congr 5 J2_5_lit _ J2_5_lit_eq, evalHom3_mul_eq 5 4 1 rfl, evalHom3_J2_4, evalHom3_J2]; ring
private lemma evalHom3_J2_6 (u v w : ℂ) : evalHom3 6 J2_6_lit u v w = (u + v + w) ^ 6 := by
  rw [evalHom3_congr 6 J2_6_lit _ J2_6_lit_eq, evalHom3_mul_eq 6 3 3 rfl, evalHom3_J2_3]; ring
private lemma evalHom3_J2_7 (u v w : ℂ) : evalHom3 7 J2_7_lit u v w = (u + v + w) ^ 7 := by
  rw [evalHom3_congr 7 J2_7_lit _ J2_7_lit_eq, evalHom3_mul_eq 7 5 2 rfl, evalHom3_J2_5, evalHom3_J2_2]; ring
private lemma evalHom3_J2_10 (u v w : ℂ) : evalHom3 10 J2_10_lit u v w = (u + v + w) ^ 10 := by
  rw [evalHom3_congr 10 J2_10_lit _ J2_10_lit_eq, evalHom3_mul_eq 10 5 5 rfl, evalHom3_J2_5]; ring
private lemma evalHom3_J6_2 (u v w : ℂ) : evalHom3 6 J6_2_lit u v w = (32 * J6_uvw u v w) ^ 2 := by
  rw [evalHom3_congr 6 J6_2_lit _ J6_2_lit_eq, evalHom3_mul_eq 6 3 3 rfl, evalHom3_J6_32]; ring
private lemma evalHom3_J6_3 (u v w : ℂ) : evalHom3 9 J6_3_lit u v w = (32 * J6_uvw u v w) ^ 3 := by
  rw [evalHom3_congr 9 J6_3_lit _ J6_3_lit_eq, evalHom3_mul_eq 9 6 3 rfl, evalHom3_J6_2, evalHom3_J6_32]; ring
private lemma evalHom3_J2_2_J6 (u v w : ℂ) : evalHom3 5 J2_2_J6_lit u v w = (u + v + w) ^ 2 * (32 * J6_uvw u v w) := by
  rw [evalHom3_congr 5 J2_2_J6_lit _ J2_2_J6_lit_eq, evalHom3_mul_eq 5 2 3 rfl, evalHom3_J2_2, evalHom3_J6_32]

private def P12_H3_hom : Hom3Z5 :=
  addHom3
    (addHom3 (smulHom3 1028177920 J2_6_lit) (smulHom3 (-22249472) (mulHom3 3 3 J2_3_lit J6_32_hom)))
    (addHom3 (smulHom3 114688 J6_2_lit) (smulHom3 688128 (mulHom3 1 5 J2_hom J10_128_hom)))

private def P20_H3_hom : Hom3Z5 :=
  addHom3
    (addHom3
      (addHom3 (smulHom3 188901832314060800 J2_10_lit)
               (smulHom3 (-4859904141557760) (mulHom3 7 3 J2_7_lit J6_32_hom)))
      (addHom3 (smulHom3 25132655443968 (mulHom3 4 6 J2_4_lit J6_2_lit))
               (smulHom3 7843348480 (mulHom3 1 9 J2_hom J6_3_lit))))
    (addHom3
      (addHom3 (smulHom3 171803557232640 (mulHom3 5 5 J2_5_lit J10_128_hom))
               (smulHom3 (-508248981504) (mulHom3 5 5 J2_2_J6_lit J10_128_hom)))
      (smulHom3 28236054528 (mulHom3 5 5 J10_128_hom J10_128_hom)))

private lemma P12_raw_eq : ∀ k : Fin 7, ∀ i : Fin (k.val + 1),
    smulHom3 5 (V60_raw_hom 6) k.val i.val = P12_H3_hom k.val i.val := by decide

private lemma P20_raw_eq : ∀ k : Fin 11, ∀ i : Fin (k.val + 1),
    smulHom3 1125 (V60_raw_hom 10) k.val i.val = P20_H3_hom k.val i.val := by decide

theorem P12_embed3 (x : C3) :
    P12 (embed3 x) = P12_H3 (J2_3 x) (J6_3 x) (J10_3 x) := by
  have h1 := evalHom3_V60_raw 6 x
  have h2 := evalHom3_congr 6 (smulHom3 5 (V60_raw_hom 6)) P12_H3_hom P12_raw_eq (x 0 ^ 2) (x 1 ^ 2) (x 2 ^ 2)
  rw [evalHom3_smul, h1] at h2
  unfold P12_H3_hom at h2
  simp only [evalHom3_add, evalHom3_smul, evalHom3_mul_eq 6 3 3 rfl,
    evalHom3_mul_eq 6 1 5 rfl, evalHom3_J2, evalHom3_J6_32, evalHom3_J10_128,
    evalHom3_J2_6, evalHom3_J2_3, evalHom3_J6_2] at h2
  rw [← J6_3_eq_uvw, ← J10_3_eq_uvw] at h2
  have hJ2 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = J2_3 x := rfl
  rw [hJ2] at h2
  unfold P12 P12_H3
  push_cast at h2
  linear_combination h2 / (5 * (4 : ℂ) ^ 12)

theorem P20_embed3 (x : C3) :
    P20 (embed3 x) = P20_H3 (J2_3 x) (J6_3 x) (J10_3 x) := by
  have h1 := evalHom3_V60_raw 10 x
  have h2 := evalHom3_congr 10 (smulHom3 1125 (V60_raw_hom 10)) P20_H3_hom P20_raw_eq (x 0 ^ 2) (x 1 ^ 2) (x 2 ^ 2)
  rw [evalHom3_smul, h1] at h2
  unfold P20_H3_hom at h2
  simp only [evalHom3_add, evalHom3_smul,
    evalHom3_mul_eq 10 7 3 rfl, evalHom3_mul_eq 10 4 6 rfl,
    evalHom3_mul_eq 10 1 9 rfl, evalHom3_mul_eq 10 5 5 rfl,
    evalHom3_J2, evalHom3_J6_32, evalHom3_J10_128,
    evalHom3_J2_10, evalHom3_J2_7, evalHom3_J2_4, evalHom3_J6_2, evalHom3_J6_3,
    evalHom3_J2_5, evalHom3_J2_2_J6] at h2
  rw [← J6_3_eq_uvw, ← J10_3_eq_uvw] at h2
  have hJ2 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = J2_3 x := rfl
  rw [hJ2] at h2
  unfold P20 P20_H3
  push_cast at h2
  linear_combination h2 / (1125 * (4 : ℂ) ^ 20)

theorem S20_embed3 (x : C3) :
    S20 (embed3 x) = S20_H3 (J2_3 x) (J6_3 x) (J10_3 x) := by
  unfold S20 S20_H3
  rw [P20_embed3, P12_embed3, I2_embed3]

/-! ### 5. Analytic 3D gradient chain rule via `HasDerivAt.unique` -/

def upd3 (x : C3) (j : Fin 3) (t : ℂ) : C3 := Function.update x j t

lemma embed3_upd3 (x : C3) (j : Fin 3) (t : ℂ) :
    embed3 (upd3 x j t) = upd (embed3 x) ⟨j.val, by omega⟩ t := by
  ext i; fin_cases j <;> fin_cases i <;> simp [embed3, upd3, upd, Function.update]

def J2_3_d (j : Fin 3) (x : C3) : ℂ := 2 * x j
noncomputable def J6_3_d (j : Fin 3) (x : C3) : ℂ :=
  6 * ∑ i : Fin 15, (qdot3 (R15_C i) x) ^ 5 * R15_C i j
noncomputable def J10_3_d (j : Fin 3) (x : C3) : ℂ :=
  10 * ∑ i : Fin 15, (qdot3 (R15_C i) x) ^ 9 * R15_C i j

private lemma hasDerivAt_upd3_coord (x : C3) (j l : Fin 3) :
    HasDerivAt (fun t => upd3 x j t l) (if l = j then 1 else 0) (x j) := by
  by_cases h : l = j
  · subst h; simp [upd3]; exact hasDerivAt_id' (x l)
  · simp [upd3, Function.update_of_ne h, h]; exact hasDerivAt_const (x j) (x l)

private lemma hasDerivAt_qdot3_upd3 (r x : C3) (j : Fin 3) :
    HasDerivAt (fun t => qdot3 r (upd3 x j t)) (r j) (x j) := by
  unfold qdot3
  have h0 := (hasDerivAt_upd3_coord x j 0).const_mul (r 0)
  have h1 := (hasDerivAt_upd3_coord x j 1).const_mul (r 1)
  have h2 := (hasDerivAt_upd3_coord x j 2).const_mul (r 2)
  convert (h0.add h1).add h2 using 1
  fin_cases j <;> simp

lemma hasDerivAt_J2_3 (x : C3) (j : Fin 3) :
    HasDerivAt (fun t => J2_3 (upd3 x j t)) (J2_3_d j x) (x j) := by
  unfold J2_3 J2_3_d
  have h0 := hasDerivAt_pow' (hasDerivAt_upd3_coord x j 0) 2
  have h1 := hasDerivAt_pow' (hasDerivAt_upd3_coord x j 1) 2
  have h2 := hasDerivAt_pow' (hasDerivAt_upd3_coord x j 2) 2
  convert hasDerivAt_add' (hasDerivAt_add' h0 h1) h2 using 1
  fin_cases j <;> simp [upd3] <;> ring

lemma hasDerivAt_J6_3 (x : C3) (j : Fin 3) :
    HasDerivAt (fun t => J6_3 (upd3 x j t)) (J6_3_d j x) (x j) := by
  unfold J6_3 J6_3_d
  have hterm : ∀ i : Fin 15,
      HasDerivAt (fun t => (qdot3 (R15_C i) (upd3 x j t)) ^ 6)
        (6 * (qdot3 (R15_C i) x) ^ 5 * R15_C i j) (x j) := fun i => by
    have h := hasDerivAt_pow' (hasDerivAt_qdot3_upd3 (R15_C i) x j) 6
    simpa [upd3, Function.update_eq_self] using h
  convert HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i) using 1
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring

lemma hasDerivAt_J10_3 (x : C3) (j : Fin 3) :
    HasDerivAt (fun t => J10_3 (upd3 x j t)) (J10_3_d j x) (x j) := by
  unfold J10_3 J10_3_d
  have hterm : ∀ i : Fin 15,
      HasDerivAt (fun t => (qdot3 (R15_C i) (upd3 x j t)) ^ 10)
        (10 * (qdot3 (R15_C i) x) ^ 9 * R15_C i j) (x j) := fun i => by
    have h := hasDerivAt_pow' (hasDerivAt_qdot3_upd3 (R15_C i) x j) 10
    simpa [upd3, Function.update_eq_self] using h
  convert HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i) using 1
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring

/-- Exact 3D chain rule for `S20_d j (embed3 x)` obtained analytically via `HasDerivAt.unique`. -/
theorem S20_d_embed3 (x : C3) (j : Fin 3) :
    S20_d ⟨j.val, by omega⟩ (embed3 x) =
      S20_H3_d2 (J2_3 x) (J6_3 x) (J10_3 x) * J2_3_d j x
      + S20_H3_d6 (J2_3 x) (J6_3 x) (J10_3 x) * J6_3_d j x
      + S20_H3_d10 (J2_3 x) (J6_3 x) (J10_3 x) * J10_3_d j x := by
  have hL : HasDerivAt (fun t => S20 (embed3 (upd3 x j t))) (S20_d ⟨j.val, by omega⟩ (embed3 x)) (x j) := by
    have h := hasDerivAt_S20 (embed3 x) ⟨j.val, by omega⟩
    have hx : embed3 x ⟨j.val, by omega⟩ = x j := by fin_cases j <;> rfl
    rw [hx] at h
    convert h using 1
    ext t; rw [embed3_upd3]
  have hR : HasDerivAt (fun t => S20_H3 (J2_3 (upd3 x j t)) (J6_3 (upd3 x j t)) (J10_3 (upd3 x j t)))
      (S20_H3_d2 (J2_3 x) (J6_3 x) (J10_3 x) * J2_3_d j x
      + S20_H3_d6 (J2_3 x) (J6_3 x) (J10_3 x) * J6_3_d j x
      + S20_H3_d10 (J2_3 x) (J6_3 x) (J10_3 x) * J10_3_d j x) (x j) := by
    have h2 := hasDerivAt_J2_3 x j
    have h6 := hasDerivAt_J6_3 x j
    have h10 := hasDerivAt_J10_3 x j
    have heq : (fun t => S20_H3 (J2_3 (upd3 x j t)) (J6_3 (upd3 x j t)) (J10_3 (upd3 x j t))) =
        fun t =>
          (187 / 500 : ℂ) * (J10_3 (upd3 x j t)) ^ 2
          + (25993 / 10000 : ℂ) * J10_3 (upd3 x j t) * (J2_3 (upd3 x j t)) ^ 5
          - (1683 / 1000 : ℂ) * J10_3 (upd3 x j t) * (J2_3 (upd3 x j t)) ^ 2 * J6_3 (upd3 x j t)
          + (145160588023 / 57600000000 : ℂ) * (J2_3 (upd3 x j t)) ^ 10
          - (5816261 / 1920000 : ℂ) * (J2_3 (upd3 x j t)) ^ 7 * J6_3 (upd3 x j t)
          + (17017 / 30000 : ℂ) * (J2_3 (upd3 x j t)) ^ 4 * (J6_3 (upd3 x j t)) ^ 2
          + (187 / 900 : ℂ) * J2_3 (upd3 x j t) * (J6_3 (upd3 x j t)) ^ 3 := by
      ext t; exact S20_H3_expanded _ _ _
    rw [heq]
    have t1 := (hasDerivAt_pow' h10 2).const_mul (187 / 500 : ℂ)
    have t2 := hasDerivAt_mul' (h10.const_mul (25993 / 10000 : ℂ)) (hasDerivAt_pow' h2 5)
    have t3 := hasDerivAt_mul' (hasDerivAt_mul' (h10.const_mul (1683 / 1000 : ℂ)) (hasDerivAt_pow' h2 2)) h6
    have t4 := (hasDerivAt_pow' h2 10).const_mul (145160588023 / 57600000000 : ℂ)
    have t5 := hasDerivAt_mul' ((hasDerivAt_pow' h2 7).const_mul (5816261 / 1920000 : ℂ)) h6
    have t6 := hasDerivAt_mul' ((hasDerivAt_pow' h2 4).const_mul (17017 / 30000 : ℂ)) (hasDerivAt_pow' h6 2)
    have t7 := hasDerivAt_mul' (h2.const_mul (187 / 900 : ℂ)) (hasDerivAt_pow' h6 3)
    have hall := hasDerivAt_add' (hasDerivAt_add' (hasDerivAt_sub' (hasDerivAt_add' (hasDerivAt_sub' (hasDerivAt_add' t1 t2) t3) t4) t5) t6) t7
    convert hall using 1
    simp only [upd3, Function.update_eq_self, S20_H3_d2, S20_H3_d6, S20_H3_d10]
    ring
  have hfun : (fun t => S20 (embed3 (upd3 x j t))) =
      fun t => S20_H3 (J2_3 (upd3 x j t)) (J6_3 (upd3 x j t)) (J10_3 (upd3 x j t)) := by
    ext t; exact S20_embed3 _
  rw [hfun] at hL
  exact hL.unique hR

/-! ### 6. `H₃` Chevalley–Shephard–Todd mirror theorem -/

noncomputable def J_H3_mat (x : C3) : Matrix (Fin 3) (Fin 3) ℂ
  | 0, j => J2_3_d j x
  | 1, j => J6_3_d j x
  | 2, j => J10_3_d j x

noncomputable def refl3 (i : Fin 15) (x : C3) : C3 :=
  fun j => x j - 2 * qdot3 (R15_C i) x * R15_C i j

noncomputable def refl3Mat (i : Fin 15) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun j l => (if j = l then 1 else 0) - 2 * R15_C i j * R15_C i l

lemma refl3_eq_mulVec (i : Fin 15) (x : C3) (j : Fin 3) :
    refl3 i x j = ∑ l : Fin 3, refl3Mat i j l * x l := by
  unfold refl3 refl3Mat qdot3
  fin_cases j <;> simp [Fin.sum_univ_three] <;> ring

lemma refl3Mat_det (i : Fin 15) : (refl3Mat i).det = -1 := by
  have hr := R15_qnorm2 i
  unfold qdot3 at hr
  rw [Matrix.det_fin_three]
  simp only [refl3Mat, Fin.reduceEq, ↓reduceIte]
  linear_combination -2 * hr

lemma refl3_on_mirror (i : Fin 15) (x : C3) (h : qdot3 (R15_C i) x = 0) :
    refl3 i x = x := by
  ext j; simp [refl3, h]

lemma qdot3_refl3 (i : Fin 15) (a x : C3) :
    qdot3 a (refl3 i x) = qdot3 (refl3 i a) x := by
  unfold refl3 qdot3; ring

lemma refl3_invol (i : Fin 15) (x : C3) : refl3 i (refl3 i x) = x := by
  have hr := R15_qnorm2 i
  unfold qdot3 at hr
  ext j; fin_cases j
  · simp [refl3, qdot3]; linear_combination 4 * (R15_C i 0 * x 0 + R15_C i 1 * x 1 + R15_C i 2 * x 2) * R15_C i 0 * hr
  · simp [refl3, qdot3]; linear_combination 4 * (R15_C i 0 * x 0 + R15_C i 1 * x 1 + R15_C i 2 * x 2) * R15_C i 1 * hr
  · simp [refl3, qdot3]; linear_combination 4 * (R15_C i 0 * x 0 + R15_C i 1 * x 1 + R15_C i 2 * x 2) * R15_C i 2 * hr

private def r15_refl_perm_arr : Array (Array (Fin 15)) := #[
  #[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, ⟨6, by decide⟩, ⟨9, by decide⟩, ⟨8, by decide⟩, ⟨11, by decide⟩, ⟨10, by decide⟩, ⟨13, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩],
  #[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨14, by decide⟩],
  #[⟨3, by decide⟩, ⟨6, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨4, by decide⟩, ⟨11, by decide⟩, ⟨5, by decide⟩, ⟨9, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨13, by decide⟩],
  #[⟨2, by decide⟩, ⟨7, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨11, by decide⟩, ⟨9, by decide⟩, ⟨6, by decide⟩, ⟨1, by decide⟩, ⟨10, by decide⟩, ⟨5, by decide⟩, ⟨8, by decide⟩, ⟨4, by decide⟩, ⟨14, by decide⟩, ⟨13, by decide⟩, ⟨12, by decide⟩],
  #[⟨5, by decide⟩, ⟨8, by decide⟩, ⟨6, by decide⟩, ⟨12, by decide⟩, ⟨4, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨13, by decide⟩, ⟨1, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨14, by decide⟩, ⟨3, by decide⟩, ⟨7, by decide⟩, ⟨11, by decide⟩],
  #[⟨4, by decide⟩, ⟨9, by decide⟩, ⟨13, by decide⟩, ⟨7, by decide⟩, ⟨0, by decide⟩, ⟨5, by decide⟩, ⟨12, by decide⟩, ⟨3, by decide⟩, ⟨8, by decide⟩, ⟨1, by decide⟩, ⟨14, by decide⟩, ⟨11, by decide⟩, ⟨6, by decide⟩, ⟨2, by decide⟩, ⟨10, by decide⟩],
  #[⟨10, by decide⟩, ⟨4, by decide⟩, ⟨8, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨12, by decide⟩, ⟨6, by decide⟩, ⟨11, by decide⟩, ⟨2, by decide⟩, ⟨14, by decide⟩, ⟨0, by decide⟩, ⟨7, by decide⟩, ⟨5, by decide⟩, ⟨13, by decide⟩, ⟨9, by decide⟩],
  #[⟨11, by decide⟩, ⟨5, by decide⟩, ⟨2, by decide⟩, ⟨9, by decide⟩, ⟨13, by decide⟩, ⟨1, by decide⟩, ⟨10, by decide⟩, ⟨7, by decide⟩, ⟨14, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩, ⟨0, by decide⟩, ⟨12, by decide⟩, ⟨4, by decide⟩, ⟨8, by decide⟩],
  #[⟨12, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨10, by decide⟩, ⟨6, by decide⟩, ⟨5, by decide⟩, ⟨4, by decide⟩, ⟨14, by decide⟩, ⟨8, by decide⟩, ⟨13, by decide⟩, ⟨3, by decide⟩, ⟨11, by decide⟩, ⟨0, by decide⟩, ⟨9, by decide⟩, ⟨7, by decide⟩],
  #[⟨13, by decide⟩, ⟨3, by decide⟩, ⟨11, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, ⟨14, by decide⟩, ⟨5, by decide⟩, ⟨12, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨2, by decide⟩, ⟨8, by decide⟩, ⟨0, by decide⟩, ⟨6, by decide⟩],
  #[⟨7, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨8, by decide⟩, ⟨4, by decide⟩, ⟨13, by decide⟩, ⟨11, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨6, by decide⟩, ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨2, by decide⟩],
  #[⟨6, by decide⟩, ⟨13, by decide⟩, ⟨9, by decide⟩, ⟨14, by decide⟩, ⟨12, by decide⟩, ⟨5, by decide⟩, ⟨0, by decide⟩, ⟨10, by decide⟩, ⟨8, by decide⟩, ⟨2, by decide⟩, ⟨7, by decide⟩, ⟨11, by decide⟩, ⟨4, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩],
  #[⟨9, by decide⟩, ⟨10, by decide⟩, ⟨2, by decide⟩, ⟨11, by decide⟩, ⟨14, by decide⟩, ⟨6, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨13, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨12, by decide⟩, ⟨8, by decide⟩, ⟨4, by decide⟩],
  #[⟨8, by decide⟩, ⟨11, by decide⟩, ⟨10, by decide⟩, ⟨3, by decide⟩, ⟨7, by decide⟩, ⟨14, by decide⟩, ⟨6, by decide⟩, ⟨4, by decide⟩, ⟨0, by decide⟩, ⟨12, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨9, by decide⟩, ⟨13, by decide⟩, ⟨5, by decide⟩],
  #[⟨0, by decide⟩, ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨4, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨9, by decide⟩, ⟨8, by decide⟩, ⟨7, by decide⟩, ⟨6, by decide⟩, ⟨13, by decide⟩, ⟨12, by decide⟩, ⟨11, by decide⟩, ⟨10, by decide⟩, ⟨14, by decide⟩]
]
private def r15_refl_neg_arr : Array (Array Bool) := #[
  #[true, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, true, false, false, false, false, false, false, false, false, false, false, false, false, false],
  #[false, false, true, false, false, false, false, false, false, false, false, false, false, false, false],
  #[true, false, true, true, false, false, false, false, false, false, false, false, false, false, false],
  #[false, true, false, false, true, false, false, false, true, false, false, false, false, false, false],
  #[true, true, false, false, true, true, false, false, false, true, false, false, false, false, false],
  #[false, false, true, false, false, false, true, false, true, false, false, false, false, false, false],
  #[true, false, false, true, false, false, false, true, false, true, false, true, false, false, false],
  #[false, true, true, false, true, false, true, false, true, false, false, false, false, false, false],
  #[true, true, false, true, false, true, false, true, false, true, false, false, false, true, false],
  #[false, false, true, true, false, false, true, false, true, false, true, true, false, false, true],
  #[true, false, true, true, false, false, true, true, false, true, true, true, false, false, true],
  #[false, true, false, false, true, true, true, false, true, false, true, false, true, true, true],
  #[true, true, false, false, true, true, false, true, true, true, false, true, true, true, true],
  #[false, false, true, true, true, true, true, true, true, true, true, true, true, true, true]
]

private lemma r15_refl_perm_arr_size : r15_refl_perm_arr.size = 15 := rfl
private lemma r15_refl_neg_arr_size : r15_refl_neg_arr.size = 15 := rfl

private def r15_refl_perm (i j : Fin 15) : Fin 15 :=
  (r15_refl_perm_arr[i.val]'(by rw [r15_refl_perm_arr_size]; exact i.isLt))[j.val]'(by
    have h : ∀ a : Fin 15, (r15_refl_perm_arr[a.val]'(by rw [r15_refl_perm_arr_size]; exact a.isLt)).size = 15 := by decide
    rw [h i]; exact j.isLt)

private def r15_refl_neg (i j : Fin 15) : Bool :=
  (r15_refl_neg_arr[i.val]'(by rw [r15_refl_neg_arr_size]; exact i.isLt))[j.val]'(by
    have h : ∀ a : Fin 15, (r15_refl_neg_arr[a.val]'(by rw [r15_refl_neg_arr_size]; exact a.isLt)).size = 15 := by decide
    rw [h i]; exact j.isLt)

private lemma r15_refl_invol (i j : Fin 15) : r15_refl_perm i (r15_refl_perm i j) = j := by
  revert i j; decide

private lemma r15_refl_spec (i j : Fin 15) :
    let r := V60_Z5 (R15_idx i)
    let q := V60_Z5 (R15_idx j)
    let d := r.c0 * q.c0 + r.c1 * q.c1 + r.c2 * q.c2
    let t := V60_Z5 (R15_idx (r15_refl_perm i j))
    let t' := if r15_refl_neg i j then t.qneg else t
    Z5.smul 8 q.c0 - d * r.c0 = Z5.smul 8 t'.c0 ∧
    Z5.smul 8 q.c1 - d * r.c1 = Z5.smul 8 t'.c1 ∧
    Z5.smul 8 q.c2 - d * r.c2 = Z5.smul 8 t'.c2 := by
  revert i j; decide

private lemma refl3_R15_C (i j : Fin 15) :
    refl3 i (R15_C j) =
      if r15_refl_neg i j then fun l => -R15_C (r15_refl_perm i j) l
      else R15_C (r15_refl_perm i j) := by
  have hs := r15_refl_spec i j
  dsimp only at hs
  have hcoord : ∀ l : Fin 3, ((V60_Z5 (R15_idx i)).coord ⟨l.val, by omega⟩).toC = 4 * R15_C i l := fun l => by
    rw [R15_C, V60_C, Q4Z5.toC4_eq]; ring
  have hcoord_j : ∀ l : Fin 3, ((V60_Z5 (R15_idx j)).coord ⟨l.val, by omega⟩).toC = 4 * R15_C j l := fun l => by
    rw [R15_C, V60_C, Q4Z5.toC4_eq]; ring
  have hcoord_t : ∀ l : Fin 3, ((V60_Z5 (R15_idx (r15_refl_perm i j))).coord ⟨l.val, by omega⟩).toC = 4 * R15_C (r15_refl_perm i j) l := fun l => by
    rw [R15_C, V60_C, Q4Z5.toC4_eq]; ring
  cases hb : r15_refl_neg i j <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hs ⊢
  · rcases hs with ⟨h0, h1, h2⟩
    ext l
    have hl : (Z5.smul 8 ((V60_Z5 (R15_idx j)).coord ⟨l.val, by omega⟩)
        - ((V60_Z5 (R15_idx i)).c0 * (V60_Z5 (R15_idx j)).c0
          + (V60_Z5 (R15_idx i)).c1 * (V60_Z5 (R15_idx j)).c1
          + (V60_Z5 (R15_idx i)).c2 * (V60_Z5 (R15_idx j)).c2) * (V60_Z5 (R15_idx i)).coord ⟨l.val, by omega⟩).toC =
        (Z5.smul 8 ((V60_Z5 (R15_idx (r15_refl_perm i j))).coord ⟨l.val, by omega⟩)).toC := by
      fin_cases l
      · exact congrArg Z5.toC h0
      · exact congrArg Z5.toC h1
      · exact congrArg Z5.toC h2
    simp only [Z5.toC_sub, Z5.toC_smul, Z5.toC_mul, Z5.toC_add] at hl
    have hc0i := hcoord 0; have hc1i := hcoord 1; have hc2i := hcoord 2
    have hc0j := hcoord_j 0; have hc1j := hcoord_j 1; have hc2j := hcoord_j 2
    have hcli := hcoord l; have hclj := hcoord_j l; have hclt := hcoord_t l
    simp only [Q4Z5.coord] at hc0i hc1i hc2i hc0j hc1j hc2j
    rw [hc0i, hc1i, hc2i, hc0j, hc1j, hc2j, hcli, hclj, hclt] at hl
    unfold refl3 qdot3; push_cast at hl
    linear_combination hl / 32
  · rcases hs with ⟨h0, h1, h2⟩
    ext l
    have hl : (Z5.smul 8 ((V60_Z5 (R15_idx j)).coord ⟨l.val, by omega⟩)
        - ((V60_Z5 (R15_idx i)).c0 * (V60_Z5 (R15_idx j)).c0
          + (V60_Z5 (R15_idx i)).c1 * (V60_Z5 (R15_idx j)).c1
          + (V60_Z5 (R15_idx i)).c2 * (V60_Z5 (R15_idx j)).c2) * (V60_Z5 (R15_idx i)).coord ⟨l.val, by omega⟩).toC =
        (Z5.smul 8 (-((V60_Z5 (R15_idx (r15_refl_perm i j))).coord ⟨l.val, by omega⟩))).toC := by
      fin_cases l
      · exact congrArg Z5.toC h0
      · exact congrArg Z5.toC h1
      · exact congrArg Z5.toC h2
    simp only [Z5.toC_sub, Z5.toC_smul, Z5.toC_mul, Z5.toC_add, Z5.toC_neg] at hl
    have hc0i := hcoord 0; have hc1i := hcoord 1; have hc2i := hcoord 2
    have hc0j := hcoord_j 0; have hc1j := hcoord_j 1; have hc2j := hcoord_j 2
    have hcli := hcoord l; have hclj := hcoord_j l; have hclt := hcoord_t l
    simp only [Q4Z5.coord] at hc0i hc1i hc2i hc0j hc1j hc2j
    rw [hc0i, hc1i, hc2i, hc0j, hc1j, hc2j, hcli, hclj, hclt] at hl
    unfold refl3 qdot3; push_cast at hl
    linear_combination hl / 32

private lemma Jk_3_d_refl3 (m : ℕ) (hm : 1 ≤ m) (i : Fin 15) (x : C3) (j : Fin 3) :
    (∑ a : Fin 15, (qdot3 (R15_C a) (refl3 i x)) ^ (2 * m - 1) * R15_C a j) =
      ∑ l : Fin 3, refl3Mat i j l * (∑ a : Fin 15, (qdot3 (R15_C a) x) ^ (2 * m - 1) * R15_C a l) := by
  let e : Fin 15 ≃ Fin 15 := ⟨r15_refl_perm i, r15_refl_perm i, r15_refl_invol i, r15_refl_invol i⟩
  have hsum : (∑ a : Fin 15, (qdot3 (R15_C a) (refl3 i x)) ^ (2 * m - 1) * R15_C a j) =
      ∑ a : Fin 15, (qdot3 (R15_C a) x) ^ (2 * m - 1) * refl3 i (R15_C a) j := by
    refine Fintype.sum_equiv e _ _ fun a => ?_
    rw [qdot3_refl3, refl3_R15_C i a]
    have hodd : Odd (2 * m - 1) := ⟨m - 1, by omega⟩
    cases hb : r15_refl_neg i a <;> simp only [hb, Bool.false_eq_true, ↓reduceIte]
    · have hback : refl3 i (R15_C (r15_refl_perm i a)) = R15_C a := by
        have h1 := congrArg (refl3 i) (refl3_R15_C i a)
        rw [refl3_invol, hb] at h1; simpa using h1.symm
      change (qdot3 (R15_C (r15_refl_perm i a)) x) ^ (2 * m - 1) * R15_C a j =
        (qdot3 (R15_C (r15_refl_perm i a)) x) ^ (2 * m - 1) * refl3 i (R15_C (r15_refl_perm i a)) j
      rw [hback]
    · have hback : refl3 i (R15_C (r15_refl_perm i a)) = fun l => -R15_C a l := by
        have h1 := congrArg (refl3 i) (refl3_R15_C i a)
        rw [refl3_invol, hb] at h1
        have hneg : refl3 i (fun l => -R15_C (r15_refl_perm i a) l) = fun l => -refl3 i (R15_C (r15_refl_perm i a)) l := by
          ext l; unfold refl3 qdot3; ring
        simp only [↓reduceIte, hneg] at h1
        ext l; have := congrFun h1 l; linear_combination this
      have hdn : qdot3 (fun l => -R15_C (r15_refl_perm i a) l) x = -qdot3 (R15_C (r15_refl_perm i a)) x := by unfold qdot3; ring
      change (qdot3 (fun l => -R15_C (r15_refl_perm i a) l) x) ^ (2 * m - 1) * R15_C a j =
        (qdot3 (R15_C (r15_refl_perm i a)) x) ^ (2 * m - 1) * refl3 i (R15_C (r15_refl_perm i a)) j
      rw [hdn, Odd.neg_pow hodd, hback]; ring
  rw [hsum]
  simp_rw [refl3_eq_mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine Finset.sum_congr rfl fun a _ => by ring

lemma J_H3_det_refl3 (i : Fin 15) (x : C3) :
    (J_H3_mat (refl3 i x)).det = -(J_H3_mat x).det := by
  have hmat : J_H3_mat (refl3 i x) = J_H3_mat x * (refl3Mat i)ᵀ := by
    ext r j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    fin_cases r
    · simp only [J_H3_mat, J2_3_d]
      rw [refl3_eq_mulVec, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    · simp only [J_H3_mat, J6_3_d]
      rw [Jk_3_d_refl3 3 (by omega), Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    · simp only [J_H3_mat, J10_3_d]
      rw [Jk_3_d_refl3 5 (by omega), Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
  rw [hmat, Matrix.det_mul, Matrix.det_transpose, refl3Mat_det]; ring

lemma J_H3_det_eq_zero_of_mirror (i : Fin 15) (x : C3) (h : qdot3 (R15_C i) x = 0) :
    (J_H3_mat x).det = 0 := by
  have h1 := J_H3_det_refl3 i x
  rw [refl3_on_mirror i x h] at h1
  linear_combination h1 / 2

lemma J_H3_det_smul (c : ℂ) (x : C3) :
    (J_H3_mat (fun j => c * x j)).det = c ^ 15 * (J_H3_mat x).det := by
  let scale : Fin 3 → ℂ := ![c, c ^ 5, c ^ 9]
  have hrow : J_H3_mat (fun j => c * x j) = Matrix.diagonal scale * J_H3_mat x := by
    ext r j
    rw [Matrix.diagonal_mul]
    fin_cases r
    · simp [J_H3_mat, scale, J2_3_d]; ring
    · change J6_3_d j (fun l => c * x l) = c ^ 5 * J6_3_d j x
      unfold J6_3_d
      have hterm : ∀ i : Fin 15, (qdot3 (R15_C i) (fun l => c * x l)) ^ 5 * R15_C i j =
          c ^ 5 * ((qdot3 (R15_C i) x) ^ 5 * R15_C i j) := fun i => by unfold qdot3; ring
      simp_rw [hterm, ← Finset.mul_sum]; ring
    · change J10_3_d j (fun l => c * x l) = c ^ 9 * J10_3_d j x
      unfold J10_3_d
      have hterm : ∀ i : Fin 15, (qdot3 (R15_C i) (fun l => c * x l)) ^ 9 * R15_C i j =
          c ^ 9 * ((qdot3 (R15_C i) x) ^ 9 * R15_C i j) := fun i => by unfold qdot3; ring
      simp_rw [hterm, ← Finset.mul_sum]; ring
  rw [hrow, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_three]
  dsimp [scale]
  ring

-- 1-point evaluation at y0_3 = (1, 2, 3) in Z5
def y0_3C : C3
  | 0 => 1
  | 1 => 2
  | 2 => 3

private def y0_3_dot_Z5 (i : Fin 15) : Z5 :=
  let w := V60_Z5 (R15_idx i)
  w.c0 + Z5.smul 2 w.c1 + Z5.smul 3 w.c2

private lemma y0_3_dot_Z5_toC (i : Fin 15) :
    (y0_3_dot_Z5 i).toC / 4 = qdot3 (R15_C i) y0_3C := by
  unfold y0_3_dot_Z5 qdot3 R15_C V60_C y0_3C
  simp only [Q4Z5.toC4_eq, Q4Z5.coord, Z5.toC_add, Z5.toC_smul]
  push_cast; ring

private lemma y0_3_dot_ne_zero (i : Fin 15) : y0_3_dot_Z5 i ≠ 0 := by revert i; decide

lemma y0_3_mirror_ne_zero (i : Fin 15) : qdot3 (R15_C i) y0_3C ≠ 0 := by
  rw [← y0_3_dot_Z5_toC]
  intro h
  exact y0_3_dot_ne_zero i ((Z5.toC_eq_zero_iff _).mp (by linear_combination 4 * h))

private def sum3_pow_d_Z5 (k : ℕ) (j : Fin 3) : Z5 :=
  (List.finRange 15).foldl (fun acc i => acc + (y0_3_dot_Z5 i).pow (k - 1) * (V60_Z5 (R15_idx i)).coord ⟨j.val, by omega⟩) 0

private lemma sum3_pow_d_Z5_toC (k : ℕ) (hk : 1 ≤ k) (j : Fin 3) :
    (sum3_pow_d_Z5 k j).toC = (4 : ℂ) ^ k * ∑ i : Fin 15, (qdot3 (R15_C i) y0_3C) ^ (k - 1) * R15_C i j := by
  have hfold : ∀ (l : List (Fin 15)) (init : Z5),
      (l.foldl (fun acc i => acc + (y0_3_dot_Z5 i).pow (k - 1) * (V60_Z5 (R15_idx i)).coord ⟨j.val, by omega⟩) init).toC =
        init.toC + (l.map (fun i => ((y0_3_dot_Z5 i).pow (k - 1) * (V60_Z5 (R15_idx i)).coord ⟨j.val, by omega⟩).toC)).sum := by
    intro l; induction l with
    | nil => intro init; simp
    | cons hd tl ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Z5.toC_add]; ring
  unfold sum3_pow_d_Z5
  rw [hfold, Z5.toC_zero, zero_add, ← Fin.sum_univ_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Z5.toC_mul, Z5.toC_pow, ← y0_3_dot_Z5_toC i]
  have hcoord : ((V60_Z5 (R15_idx i)).coord ⟨j.val, by omega⟩).toC = 4 * R15_C i j := by
    rw [R15_C, V60_C, Q4Z5.toC4_eq]; ring
  rw [hcoord, div_pow]
  have hk1 : (4 : ℂ) ^ k = (4 : ℂ) ^ (k - 1) * 4 := by conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  rw [hk1]
  have h4ne : (4 : ℂ) ^ (k - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [h4ne]

private def J_H3_y0_Z5 (r j : Fin 3) : Z5 :=
  match r with
  | 0 => match j with | 0 => ⟨2, 0⟩ | 1 => ⟨4, 0⟩ | 2 => ⟨6, 0⟩
  | 1 => Z5.smul 6 (sum3_pow_d_Z5 6 j)
  | 2 => Z5.smul 10 (sum3_pow_d_Z5 10 j)

private def det3_Z5 (M : Fin 3 → Fin 3 → Z5) : Z5 :=
  M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1)
  - M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0)
  + M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)

private lemma det3_Z5_y0_ne_zero : det3_Z5 J_H3_y0_Z5 ≠ 0 := by decide

lemma J_H3_det_y0_ne_zero : (J_H3_mat y0_3C).det ≠ 0 := by
  have hdet_toC : (det3_Z5 J_H3_y0_Z5).toC = (4 : ℂ) ^ 16 * (J_H3_mat y0_3C).det := by
    have hr0 : ∀ j : Fin 3, (J_H3_y0_Z5 0 j).toC = J_H3_mat y0_3C 0 j := fun j => by
      fin_cases j <;> simp [J_H3_y0_Z5, J_H3_mat, J2_3_d, y0_3C, Z5.toC, Z5.toR] <;> norm_num
    have hr1 : ∀ j : Fin 3, (J_H3_y0_Z5 1 j).toC = (4 : ℂ) ^ 6 * J_H3_mat y0_3C 1 j := fun j => by
      simp only [J_H3_y0_Z5, J_H3_mat, J6_3_d, Z5.toC_smul, sum3_pow_d_Z5_toC 6 (by omega)]
      push_cast; ring
    have hr2 : ∀ j : Fin 3, (J_H3_y0_Z5 2 j).toC = (4 : ℂ) ^ 10 * J_H3_mat y0_3C 2 j := fun j => by
      simp only [J_H3_y0_Z5, J_H3_mat, J10_3_d, Z5.toC_smul, sum3_pow_d_Z5_toC 10 (by omega)]
      push_cast; ring
    rw [Matrix.det_fin_three]
    unfold det3_Z5
    simp only [Z5.toC_add, Z5.toC_sub, Z5.toC_mul, hr0, hr1, hr2]
    ring
  intro h0
  rw [h0, mul_zero] at hdet_toC
  exact det3_Z5_y0_ne_zero ((Z5.toC_eq_zero_iff _).mp hdet_toC)

private lemma R15_pairwise_noncollinear :
    ∀ i j : Fin 15, i ≠ j → ¬ (∃ c : ℂ, ∀ k : Fin 3, R15_C i k = c * R15_C j k) := by
  intro i j hij ⟨c, hc⟩
  have hidx_ne : R15_idx i ≠ R15_idx j := by
    have hinj : ∀ a b : Fin 15, R15_idx a = R15_idx b → a = b := by decide
    exact fun h => hij (hinj i j h)
  apply V60_pairwise_noncollinear (R15_idx i) (R15_idx j) hidx_ne
  refine ⟨c, fun k => ?_⟩
  fin_cases k
  · exact hc 0
  · exact hc 1
  · exact hc 2
  · change V60_C (R15_idx i) 3 = c * V60_C (R15_idx j) 3
    rw [R15_C_coord3_zero i, R15_C_coord3_zero j, mul_zero]

noncomputable def J_H3_mat_poly (p : Fin 3 → Polynomial ℂ) : Matrix (Fin 3) (Fin 3) (Polynomial ℂ)
  | 0, j => C 2 * p j
  | 1, j => C 6 * ∑ i : Fin 15, (∑ m : Fin 3, C (R15_C i m) * p m) ^ 5 * C (R15_C i j)
  | 2, j => C 10 * ∑ i : Fin 15, (∑ m : Fin 3, C (R15_C i m) * p m) ^ 9 * C (R15_C i j)

private lemma eval_finset_sum_poly3 {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (t : ℂ) :
    (∑ i ∈ s, f i).eval t = ∑ i ∈ s, (f i).eval t := by
  change (Polynomial.evalRingHom t) (∑ i ∈ s, f i) = ∑ i ∈ s, (Polynomial.evalRingHom t) (f i)
  exact map_sum (Polynomial.evalRingHom t) f s

private lemma eval_J_H3_mat_poly (p : Fin 3 → Polynomial ℂ) (t : ℂ) :
    (J_H3_mat_poly p).det.eval t = (J_H3_mat (fun i => (p i).eval t)).det := by
  have hmap : (J_H3_mat_poly p).det.eval t = ((J_H3_mat_poly p).map (Polynomial.evalRingHom t)).det :=
    RingHom.map_det (Polynomial.evalRingHom t) (J_H3_mat_poly p)
  rw [hmap]
  congr 1; ext r j
  fin_cases r <;> simp [J_H3_mat_poly, J_H3_mat, J2_3_d, J6_3_d, J10_3_d, qdot3, Fin.sum_univ_three, eval_finset_sum_poly3]

private lemma natDegree_linear3_le_one (a b r : C3) :
    (∑ m : Fin 3, C (r m) * (C (a m) + C (b m) * X)).natDegree ≤ 1 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ => ?_
  calc (C (r m) * (C (a m) + C (b m) * X)).natDegree
      ≤ (C (r m)).natDegree + (C (a m) + C (b m) * X).natDegree := Polynomial.natDegree_mul_le
    _ ≤ 0 + ((C (a m)).natDegree ⊔ (C (b m) * X).natDegree) := by
        simpa using Polynomial.natDegree_add_le (C (a m)) (C (b m) * X)
    _ ≤ 1 := by
        simp only [zero_add, natDegree_C]
        exact max_le (by omega) (le_trans Polynomial.natDegree_mul_le (by simp))

private lemma natDegree_J_H3_line_le (a b : C3) :
    (J_H3_mat_poly (fun m => C (a m) + C (b m) * X)).det.natDegree ≤ 15 := by
  let p : Fin 3 → Polynomial ℂ := fun m => C (a m) + C (b m) * X
  have hp : ∀ m, (p m).natDegree ≤ 1 := fun m =>
    le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (le_trans Polynomial.natDegree_mul_le (by simp)))
  have hrow : ∀ r j : Fin 3, (J_H3_mat_poly p r j).natDegree ≤ ![1, 5, 9] r := by
    intro r j; fin_cases r
    · change (J_H3_mat_poly p 0 j).natDegree ≤ 1
      simp only [J_H3_mat_poly]
      exact le_trans Polynomial.natDegree_mul_le (by simpa using hp j)
    · change (J_H3_mat_poly p 1 j).natDegree ≤ 5
      simp only [J_H3_mat_poly]
      refine le_trans Polynomial.natDegree_mul_le ?_; simp only [natDegree_C, zero_add]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      refine le_trans Polynomial.natDegree_mul_le ?_; simp only [natDegree_C, add_zero]
      exact le_trans Polynomial.natDegree_pow_le (by dsimp only [p]; have := natDegree_linear3_le_one a b (R15_C i); omega)
    · change (J_H3_mat_poly p 2 j).natDegree ≤ 9
      simp only [J_H3_mat_poly]
      refine le_trans Polynomial.natDegree_mul_le ?_; simp only [natDegree_C, zero_add]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      refine le_trans Polynomial.natDegree_mul_le ?_; simp only [natDegree_C, add_zero]
      exact le_trans Polynomial.natDegree_pow_le (by dsimp only [p]; have := natDegree_linear3_le_one a b (R15_C i); omega)
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  calc (Equiv.Perm.sign σ • ∏ r : Fin 3, J_H3_mat_poly p (σ r) r).natDegree
      ≤ (∏ r : Fin 3, J_H3_mat_poly p (σ r) r).natDegree := by
        cases Int.units_eq_one_or (Equiv.Perm.sign σ) with
        | inl h => simp [h]
        | inr h => simp [h]
    _ ≤ ∑ r : Fin 3, (J_H3_mat_poly p (σ r) r).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ r : Fin 3, (![1, 5, 9] : Fin 3 → ℕ) (σ r) := Finset.sum_le_sum fun r _ => hrow (σ r) r
    _ = ∑ r : Fin 3, (![1, 5, 9] : Fin 3 → ℕ) r := Equiv.sum_comp σ _
    _ = 15 := by decide

private noncomputable def yCurve3Poly : Fin 3 → Polynomial ℂ
  | 0 => C (y0_3C 0) + X
  | 1 => C (y0_3C 1) + X ^ 2
  | 2 => C (y0_3C 2) + X ^ 3

private lemma yCurve3Poly_eval_zero (m : Fin 3) : (yCurve3Poly m).eval 0 = y0_3C m := by
  fin_cases m <;> simp [yCurve3Poly]

private lemma coeff_yCurve3Poly_linear (v : C3) (j : Fin 3) :
    (∑ m : Fin 3, C (v m) * yCurve3Poly m).coeff (j.val + 1) = v j := by
  fin_cases j <;>
    simp [Fin.sum_univ_three, yCurve3Poly, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_C]

/-- **Chevalley–Shephard–Todd Theorem for `H₃`:** vanishing of `det J(J₂, J₆, J₁₀)`
    forces `x ∈ ℂ³` onto at least one of the 15 `H₃` reflection mirrors `r · x = 0`. -/
theorem det_J_H3_eq_zero_imp_mirror {x : C3} (hdet : (J_H3_mat x).det = 0) :
    ∃ i : Fin 15, qdot3 (R15_C i) x = 0 := by
  by_contra hno
  push_neg at hno
  let P_det : Polynomial ℂ := (J_H3_mat_poly yCurve3Poly).det
  have hP_det_ne : P_det ≠ 0 := by
    intro h0
    have he := congrArg (fun q => Polynomial.eval 0 q) h0
    rw [eval_J_H3_mat_poly] at he
    have hy : (fun i => (yCurve3Poly i).eval 0) = y0_3C := funext yCurve3Poly_eval_zero
    rw [hy, eval_zero] at he
    exact J_H3_det_y0_ne_zero he
  let P_mir : Fin 15 → Polynomial ℂ := fun w => ∑ m : Fin 3, C (R15_C w m) * yCurve3Poly m
  have hP_mir_ne : ∀ w : Fin 15, P_mir w ≠ 0 := fun w h0 => by
    have he := congrArg (fun q => Polynomial.eval 0 q) h0
    simp only [P_mir, eval_finset_sum_poly3, eval_mul, eval_C, yCurve3Poly_eval_zero, eval_zero] at he
    have hq : ∑ m : Fin 3, R15_C w m * y0_3C m = qdot3 (R15_C w) y0_3C := by simp [Fin.sum_univ_three, qdot3]
    rw [hq] at he
    exact y0_3_mirror_ne_zero w he
  let P_pair : Fin 15 → Fin 15 → Polynomial ℂ := fun w1 w2 =>
    ∑ m : Fin 3, C (qdot3 (R15_C w1) x * R15_C w2 m - qdot3 (R15_C w2) x * R15_C w1 m) * yCurve3Poly m
  have hP_pair_ne : ∀ w1 w2 : Fin 15, w1 ≠ w2 → P_pair w1 w2 ≠ 0 := by
    intro w1 w2 hne h0
    have hcoeff : ∀ j : Fin 3,
        qdot3 (R15_C w1) x * R15_C w2 j - qdot3 (R15_C w2) x * R15_C w1 j = 0 := by
      intro j
      have hc := congrArg (fun q : Polynomial ℂ => q.coeff (j.val + 1)) h0
      rw [coeff_yCurve3Poly_linear, coeff_zero] at hc
      exact hc
    apply R15_pairwise_noncollinear w2 w1 hne.symm
    refine ⟨qdot3 (R15_C w2) x / qdot3 (R15_C w1) x, fun j => ?_⟩
    have hj := hcoeff j; have h1ne := hno w1
    field_simp [h1ne]; linear_combination hj
  have : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective
  let badFinset : Finset ℂ :=
    P_det.roots.toFinset
      ∪ Finset.univ.biUnion (fun w : Fin 15 => (P_mir w).roots.toFinset)
      ∪ Finset.univ.biUnion (fun p : Fin 15 × Fin 15 =>
          if p.1 ≠ p.2 then (P_pair p.1 p.2).roots.toFinset else ∅)
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset badFinset
  have hs_det : P_det.eval s ≠ 0 := by
    intro h0; apply hs
    simp only [badFinset, Finset.mem_union, Multiset.mem_toFinset, Polynomial.mem_roots hP_det_ne]
    left; left; exact h0
  have hs_mir : ∀ w : Fin 15, (P_mir w).eval s ≠ 0 := by
    intro w h0; apply hs
    simp only [badFinset, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Multiset.mem_toFinset]
    left; right; exact ⟨w, (Polynomial.mem_roots (hP_mir_ne w)).mpr h0⟩
  have hs_pair : ∀ w1 w2 : Fin 15, w1 ≠ w2 → (P_pair w1 w2).eval s ≠ 0 := by
    intro w1 w2 hne h0; apply hs
    simp only [badFinset, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    right; refine ⟨(w1, w2), ?_⟩
    simp [hne, Multiset.mem_toFinset, Polynomial.mem_roots (hP_pair_ne w1 w2 hne), h0]
  let y : C3 := fun m => (yCurve3Poly m).eval s
  have hy_det : (J_H3_mat y).det ≠ 0 := by simpa [P_det, eval_J_H3_mat_poly, y] using hs_det
  have hy_mir : ∀ w : Fin 15, qdot3 (R15_C w) y ≠ 0 := fun w => by
    simpa [P_mir, eval_finset_sum_poly3, y, qdot3, Fin.sum_univ_three] using hs_mir w
  have hy_pair : ∀ w1 w2 : Fin 15, w1 ≠ w2 →
      qdot3 (R15_C w1) x * qdot3 (R15_C w2) y ≠ qdot3 (R15_C w2) x * qdot3 (R15_C w1) y := by
    intro w1 w2 hne heq
    apply hs_pair w1 w2 hne
    simp only [P_pair, eval_finset_sum_poly3, eval_mul, eval_C]
    have hexp : ∑ m : Fin 3,
        (qdot3 (R15_C w1) x * R15_C w2 m - qdot3 (R15_C w2) x * R15_C w1 m) * y m =
        qdot3 (R15_C w1) x * qdot3 (R15_C w2) y - qdot3 (R15_C w2) x * qdot3 (R15_C w1) y := by
      simp [Fin.sum_univ_three, qdot3]; ring
    change ∑ m : Fin 3,
        (qdot3 (R15_C w1) x * R15_C w2 m - qdot3 (R15_C w2) x * R15_C w1 m) * y m = 0
    rw [hexp, heq, sub_self]
  let Q : Polynomial ℂ := (J_H3_mat_poly (fun m => C (x m) + C (y m) * X)).det
  have hQ_eval : ∀ u : ℂ, Q.eval u = (J_H3_mat (fun m => x m + u * y m)).det := fun u => by
    rw [eval_J_H3_mat_poly]
    exact congrArg (fun z => (J_H3_mat z).det) (funext fun m => by simp only [eval_add, eval_mul, eval_C, eval_X]; ring)
  have hQ_deg : Q.natDegree ≤ 15 := natDegree_J_H3_line_le x y
  let uRoot : Fin 15 → ℂ := fun w => -qdot3 (R15_C w) x / qdot3 (R15_C w) y
  have huRoot_ne0 : ∀ w : Fin 15, uRoot w ≠ 0 := fun w =>
    div_ne_zero (neg_ne_zero.mpr (hno w)) (hy_mir w)
  have huRoot_inj : Function.Injective uRoot := by
    intro w1 w2 h; by_contra hne; apply hy_pair w1 w2 hne
    have hcross := (div_eq_div_iff (hy_mir w1) (hy_mir w2)).mp h
    linear_combination -hcross
  have hQ_root_0 : Q.eval 0 = 0 := by rw [hQ_eval]; simpa using hdet
  have hQ_root_w : ∀ w : Fin 15, Q.eval (uRoot w) = 0 := fun w => by
    rw [hQ_eval]
    apply J_H3_det_eq_zero_of_mirror w
    have hlin : qdot3 (R15_C w) (fun m => x m + uRoot w * y m) =
        qdot3 (R15_C w) x + uRoot w * qdot3 (R15_C w) y := by simp [qdot3]; ring
    rw [hlin]; unfold uRoot; rw [div_mul_cancel₀ _ (hy_mir w)]; ring
  have hQ_zero : Q = 0 := by
    by_contra hQne
    let R : Finset ℂ := insert 0 (Finset.univ.image uRoot)
    have hR_card : R.card = 16 := by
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
  let P : Polynomial ℂ := (J_H3_mat_poly (fun m => C (y m) + C (x m) * X)).det
  have hP_eval : ∀ t : ℂ, P.eval t = (J_H3_mat (fun m => y m + t * x m)).det := fun t => by
    rw [eval_J_H3_mat_poly]
    exact congrArg (fun z => (J_H3_mat z).det) (funext fun m => by simp only [eval_add, eval_mul, eval_C, eval_X]; ring)
  have hP_vanish : ∀ t : ℂ, t ≠ 0 → P.eval t = 0 := fun t ht => by
    rw [hP_eval]
    have hscale : (fun m => y m + t * x m) = fun m => t * (x m + t⁻¹ * y m) := by
      ext m; rw [mul_add, ← mul_assoc, mul_inv_cancel₀ ht, one_mul, add_comm]
    rw [hscale, J_H3_det_smul, ← hQ_eval t⁻¹, hQ_zero, eval_zero, mul_zero]
  have hP_zero : P = 0 := by
    by_contra hPne
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (insert (0 : ℂ) P.roots.toFinset)
    simp only [Finset.mem_insert, Multiset.mem_toFinset, Polynomial.mem_roots hPne,
      Polynomial.IsRoot, not_or] at ht
    exact ht.2 (hP_vanish t ht.1)
  have hP0 := congrArg (fun q => Polynomial.eval 0 q) hP_zero
  rw [hP_eval, eval_zero] at hP0
  exact hy_det (by simpa using hP0)

end Icosic3000
