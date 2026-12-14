# A Projective Icosic Surface with 3,000 Real Conical Ordinary Double Points

This repository provides a **fully machine-checked Lean 4 proof** (zero `sorry`, zero `native_decide`, standard Mathlib axioms `[propext, Classical.choice, Quot.sound]` only) of **both existence and global completeness in $\mathbb{P}^3(\mathbb{C})$** for an explicit $H_4$-symmetric homogeneous degree-20 (*icosic*) algebraic surface $X_{20} = \{S_{20} = 0\} \subset \mathbb{P}^3(\mathbb{C})$ whose singular locus in all of $\mathbb{P}^3(\mathbb{C})$ consists of **exactly 3,000 pairwise projectively distinct real conical ordinary double points ($A_1$ nodes)** and **zero other singularities anywhere in $\mathbb{P}^3(\mathbb{C})$**.

## Explicit Equation

Let $V_{60} \subset \mathbb{Q}(\sqrt{5})^4$ denote the 60 projective unit vertices (roots) of the regular 600-cell:
- 4 coordinate vectors $(1,0,0,0), (0,1,0,0), (0,0,1,0), (0,0,0,1)$,
- 8 half-integer vectors $\tfrac{1}{2}(1, \pm 1, \pm 1, \pm 1)$,
- 48 vectors $\tfrac{1}{2}\big(\text{even permutations of } (0, \pm 1, \pm \phi, \pm \phi^{-1})\big)$ with first nonzero entry positive, where $\phi = \frac{1+\sqrt{5}}{2}$ and $\phi^{-1} = \frac{\sqrt{5}-1}{2}$.

Then $\pm V_{60}$ is the binary icosahedral group $2I$ of order 120 under Hamilton quaternion multiplication, acting on $\mathbb{C}^4 \cong \mathbb{H}_{\mathbb{C}}$ via $(u, v) \cdot x = u x \bar{v}$ (a subgroup of the 4D Coxeter group $H_4$). Setting
$$I_2(x) = x_1^2 + x_2^2 + x_3^2 + x_4^2, \qquad P_{12}(x) = \sum_{v \in V_{60}} (v \cdot x)^{12}, \qquad P_{20}(x) = \sum_{v \in V_{60}} (v \cdot x)^{20},$$
the icosic surface $X_{20} \subset \mathbb{P}^3(\mathbb{C})$ is defined by
$$S_{20}(x_1, x_2, x_3, x_4) = P_{20}(x) - \frac{2428637}{168000}\, P_{12}(x)\, I_2(x)^4 + \frac{1381956502201}{51200000000}\, I_2(x)^{10} = 0.$$

## Exact Decomposition of the 3,000 Real Conical $A_1$ Nodes

| Orbit | Representative | $I_2(p)$ | $P_{12}(p)/I_2(p)^6$ | $\|\operatorname{Stab}_{2I \times 2I}([p])\|$ | Affine 3×3 Hessian Determinant | Real Signature | Nodes in $\mathbb{P}^3(\mathbb{R})$ |
|---|---|---|---|---|---|---|---|
| **Orbit 1** | $p_1 = (1, 2, 0, 0)$ | $5$ | $\dfrac{1235787}{640000}$ | $8$ | $-\dfrac{225318967744921875}{134217728}$ | $(2, 1)$ | **1,800** |
| **Orbit 2** | $p_2 = (2\sqrt{17}, \sqrt{5}-1, 1+\sqrt{5}, 0)$ | $80$ | $\dfrac{6172887}{3200000}$ | $12$ | $-33310399357424043800395209080423055360000$ | $(2, 1)$ | **1,200** |
| **Total** | **Exact singular locus in $\mathbb{P}^3(\mathbb{C})$** | — | Disjoint | — | All nondegenerate $A_1$ | All real conical | **3,000** |

## Formal Verification (Lean 4)

```bash
cd lean
lake exe cache get
lake build Icosic3000
lake env lean check_axioms.lean
```

### Module Structure (`lean/Icosic3000/`)
- `Q5.lean`: exact $\mathbb{Z}[\sqrt{5}]$ and $\mathbb{Z}[\sqrt{5}, \sqrt{17}]$ arithmetic, the 600-cell roots $V_{60}$, and pure-kernel group closure of $2I$ (order 120).
- `Surface.lean`: definition of $I_2, P_{12}, P_{20}, P_{30}, S_{20}$, homogeneity, analytic `HasDerivAt` proofs for all 4 first partials and all 16 second partials, $2I \times 2I$-invariance, coordinate-free `IsA1Node`, and real conical signature-(2,1) `IsRealConicalA1Node`.
- `Orbits.lean`: exact $\mathbb{Z}[\sqrt{5}]$ / $\mathbb{Z}[\sqrt{5},\sqrt{17}]$ verification at $p_1$ and $p_2$, exact stabilizer sizes 8 and 12, orbit cardinalities 1,800 and 1,200, and disjointness (`all3000Nodes_card : all3000Nodes.card = 3000`).
- `H4Jacobian.lean`: expansion-free Chevalley–Shephard–Todd Jacobian proof showing every singular point in $\mathbb{P}^3(\mathbb{C})$ lies on an $H_4$ mirror and maps to $\{x_4 = 0\}$ via $2I$.
- `H3Poly.lean`: exact $H_3$ invariant reduction $S_{20}(x_1, x_2, x_3, 0) = \widetilde{S}_{20}(J_2, J_6, J_{10})$, analytic 3D chain rule, and the $H_3$ Jacobian mirror theorem.
- `H3Cases.lean`: complete classification on $\{x_4 = 0\}$ covering Case 2A ($J_2 = 0$), Case 2B ($J_2 \neq 0, \det J_{H_3} \neq 0$), and Case 2C ($\det J_{H_3} = 0$).
- `Main.lean`: flagship theorems `exists_3000_real_conical_A1_nodes`, `proj_singular_iff_mem_all3000Nodes`, and `icosic_exact_3000_A1_nodes`:

```lean
theorem icosic_exact_3000_A1_nodes :
    ∃ pts : Finset Proj3,
      pts.card = 3000 ∧
      (∀ q ∈ pts, q.IsRealConicalA1Node) ∧
      (∀ x : C4, IsProjSingular x ↔ mkProj x ∈ pts)
```

Every exported theorem depends strictly on `[propext, Classical.choice, Quot.sound]`.

## Independent Symbolic & 60-Digit Numerical Verification (Python)

```bash
python3 verify_3000.py
```

Independently verifies $2I$ group closure, both nodal orbits, 60-digit `mpmath` enumeration of all 3,000 distinct real projective points, the $H_4$ and $H_3$ Jacobians, and every global completeness step.

## Paper & Figures

- **Zenodo Preprint (v1 DOI):** [10.5281/zenodo.25181507](https://doi.org/10.5281/zenodo.25181507) ([record page](https://zenodo.org/records/25181507)) · Concept DOI: [10.5281/zenodo.25181506](https://doi.org/10.5281/zenodo.25181506)
- **HexagonMath Identifier:** `hexagon:2612.01985` (submitted Dec 14, 2026)
- **Preprint PDF:** [`paper/icosic_3000_nodes.pdf`](paper/icosic_3000_nodes.pdf) — *A Projective Icosic Surface with 3,000 Real Conical Ordinary Double Points* (LaTeX source: [`paper/icosic_3000_nodes.tex`](paper/icosic_3000_nodes.tex))
- **Vector Figures:**
  - [`paper/figures/fig1_600cell_orbits.pdf`](paper/figures/fig1_600cell_orbits.pdf) — Coxeter-plane projection of all 3,000 real conical nodes and fundamental $H_4$ Weyl chamber
  - [`paper/figures/fig2_mirror_section.pdf`](paper/figures/fig2_mirror_section.pdf) — Icosahedral $H_3$ mirror section $\{S_{20}(x_1,x_2,x_3,0)=0\}$ and local conical saddle portraits around $p_1$ and $p_2$
  - [`paper/figures/fig3_mu20_bounds.pdf`](paper/figures/fig3_mu20_bounds.pdf) — Bounds landscape for $\mu(d)$ ($5 \le d \le 20$) and degree-20 comparison corridor

## Author

Ivan Bešević · Independent Researcher · ORCID `0009-0004-4124-1465` · `b.ivan.fr@gmail.com`
