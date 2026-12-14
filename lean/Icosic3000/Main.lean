import Icosic3000.H4Jacobian
import Icosic3000.H3Cases

/-!
# Main Theorems: Exact 3,000 Real Conical Ordinary Double Points on the `H₄`-Symmetric Icosic `X₂₀`

This module assembles:
1. `all3000Nodes = orbit1 ∪ orbit2` (`1800 + 1200 = 3000` pairwise projectively distinct real
   conical `A₁` nodes in `ℙ³(ℝ) ⊂ ℙ³(ℂ)`).
2. `proj_singular_iff_mem_all3000Nodes`: global completeness over all of `ℙ³(ℂ)` — a point
   `x ∈ ℂ⁴` is a projective singularity of `S₂₀` if and only if `[x] ∈ all3000Nodes`.
3. `icosic_exact_3000_A1_nodes`: the combined flagship theorem certifying exact cardinality `3,000`,
   real conical `A₁` type at every node, and zero other singularities anywhere in `ℙ³(ℂ)`.
-/

namespace Icosic3000

open Complex

lemma orbitOf_closed_T_act {p : C4} (u v : Fin 120) {y : C4} (hy : mkProj y ∈ orbitOf p) :
    mkProj (T_act u v y) ∈ orbitOf p := by
  classical
  simp only [orbitOf, Finset.mem_image, Finset.mem_univ, true_and] at hy ⊢
  rcases hy with ⟨g, hg⟩
  have hpeq : ProjEq (T_act g.1 g.2 p) y := mkProj_eq_iff.mp hg
  refine ⟨(gmul u g.1, gmul v g.2), mkProj_eq_iff.mpr ?_⟩
  rw [← T_act_comp]
  exact ProjEq_T_act hpeq

lemma all3000Nodes_closed_T_act (u v : Fin 120) {y : C4} (hy : mkProj y ∈ all3000Nodes) :
    mkProj (T_act u v y) ∈ all3000Nodes := by
  classical
  unfold all3000Nodes at hy ⊢
  rcases Finset.mem_union.mp hy with h1 | h2
  · exact Finset.mem_union_left _ (orbitOf_closed_T_act u v h1)
  · exact Finset.mem_union_right _ (orbitOf_closed_T_act u v h2)

/-- **Global Completeness in `ℙ³(ℂ)`:** `x ∈ ℂ⁴` is a projective singularity of `S₂₀`
    if and only if `[x] ∈ all3000Nodes`. -/
theorem proj_singular_iff_mem_all3000Nodes (x : C4) :
    IsProjSingular x ↔ mkProj x ∈ all3000Nodes := by
  constructor
  · intro hx
    obtain ⟨u, hsing_u, hx4⟩ := singular_exists_T_x4_zero hx
    let y3 : C3 := fun j => T_act u idx_1 x ⟨j.val, by omega⟩
    have hy_eq : embed3 y3 = T_act u idx_1 x := by
      ext i; fin_cases i
      · rfl
      · rfl
      · rfl
      · exact hx4.symm
    have hmem_u : mkProj (T_act u idx_1 x) ∈ all3000Nodes := by
      rw [← hy_eq]
      exact singular_embed3_mem_all3000Nodes (hy_eq.symm ▸ hsing_u)
    have hback := all3000Nodes_closed_T_act (gconj u) (gconj idx_1) hmem_u
    rwa [T_act_inv] at hback
  · intro hmem
    have hnode : (mkProj x).IsRealConicalA1Node := all3000Nodes_isRealConicalA1Node _ hmem
    exact hnode.1.1

/-- Existence of 3,000 pairwise projectively distinct real conical `A₁` nodes on `X₂₀`. -/
theorem exists_3000_real_conical_A1_nodes :
    ∃ pts : Finset Proj3, pts.card = 3000 ∧ ∀ q ∈ pts, q.IsRealConicalA1Node :=
  ⟨all3000Nodes, all3000Nodes_card, all3000Nodes_isRealConicalA1Node⟩

/-- **Flagship Exactness Theorem:** the projective degree-20 (`H₄`-symmetric) icosic surface
    `X₂₀ = {S₂₀ = 0} ⊂ ℙ³(ℂ)` has **exact** singular locus consisting of **3,000** pairwise
    projectively distinct **real conical ordinary double points (`A₁` nodes)** (`1,800 + 1,200`)
    and **zero other singularities anywhere in `ℙ³(ℂ)`**. -/
theorem icosic_exact_3000_A1_nodes :
    ∃ pts : Finset Proj3,
      pts.card = 3000 ∧
      (∀ q ∈ pts, q.IsRealConicalA1Node) ∧
      (∀ x : C4, IsProjSingular x ↔ mkProj x ∈ pts) :=
  ⟨all3000Nodes, all3000Nodes_card, all3000Nodes_isRealConicalA1Node, proj_singular_iff_mem_all3000Nodes⟩

end Icosic3000
