import Icosic3000.H3Poly
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Step 2 (Part B): Complete Classification of Singular Points on `{x₄ = 0}`

This module classifies every projective singular point `x = (x₀, x₁, x₂, 0)` on the mirror `{x₄ = 0}`:
- **Case 2A (`J₂ = 0`):** impossible (homogenized degree-7 Bézout certificate forces `x₀ = x₁ = x₂ = 0`).
- **Case 2B (`J₂ ≠ 0`, `det J_H3 ≠ 0`):** uniquely forces `(J₆/J₂³, J₁₀/J₂⁵) = (827/400, 1883/1600)`;
  exact 3-step Euclidean elimination + `Z5_17` 15-root verification proves `x ∈ orbit2`.
- **Case 2C (`det J_H3 = 0`):** reduces via `H₃` mirror transitivity to `{x₃ = x₄ = 0}`, where the
  exact factorization of `S₂₀(1, y, 0, 0)` and 3 rational Bézout certificates force `y ∈ {±2, ±1/2}`,
  proving `x ∈ orbit1`.
-/

namespace Icosic3000

set_option maxRecDepth 8192

open Complex Matrix BigOperators

private lemma c_eq_zero_of_pow_eq_zero {a : ℂ} {n : ℕ} (h : a ^ n = 0) : a = 0 := by
  by_contra ha; exact pow_ne_zero n ha h

/-! ### 1. Case 2A: `J₂ = 0` has no singular points in `ℙ²(ℂ)` -/

private noncomputable def S_2A_poly (u v : ℂ) : ℂ :=
  (((591 : ℂ) / 2560) + ((1183 : ℂ) / 7680) * s5C) * u ^ 4 + (((211 : ℂ) / 7680) + ((1247 : ℂ) / 2560) * s5C) * u ^ 3 * v + (((-647 : ℂ) / 7680) + ((275 : ℂ) / 512) * s5C) * u ^ 2 * v ^ 2 + (((-143 : ℂ) / 640) + ((275 : ℂ) / 768) * s5C) * u * v ^ 3 + ((-143 : ℂ) / 1280) * v ^ 4

private noncomputable def T_2A_poly (u v : ℂ) : ℂ :=
  (((591 : ℂ) / 3200) + ((-759 : ℂ) / 16000) * s5C) * u ^ 2 + (((-143 : ℂ) / 1600) + ((-759 : ℂ) / 8000) * s5C) * u * v + ((-143 : ℂ) / 1600) * v ^ 2

private lemma bezout_2A (u v : ℂ) :
    S_2A_poly u v * J6_uvw u v (-u - v) + T_2A_poly u v * J10_uvw u v (-u - v) = u ^ 7 := by
  unfold S_2A_poly T_2A_poly J6_uvw J10_uvw
  linear_combination (((1 : ℂ) / 5) * u ^ 7 + ((591 : ℂ) / 640) * u ^ 6 * v + ((1671 : ℂ) / 1280) * u ^ 5 * v ^ 2 + ((203 : ℂ) / 640) * u ^ 4 * v ^ 3 + ((-1227 : ℂ) / 1280) * u ^ 3 * v ^ 4 + ((-429 : ℂ) / 320) * u ^ 2 * v ^ 5 + ((-143 : ℂ) / 320) * u * v ^ 6) * s5C_sq

theorem case2A_impossible {x : C3} (hsing : IsProjSingular (embed3 x)) (hJ2 : J2_3 x = 0) : False := by
  have hS : S20_H3 0 (J6_3 x) (J10_3 x) = 0 := by
    have h := hsing.2.1; rw [S20_embed3, hJ2] at h; exact h
  have hJ10 : J10_3 x = 0 := by
    rw [S20_H3_expanded] at hS
    have hsq : J10_3 x ^ 2 = 0 := by linear_combination (500 / 187 : ℂ) * hS
    exact c_eq_zero_of_pow_eq_zero hsq
  have hJ6 : J6_3 x = 0 := by
    have hgrad : ∀ j : Fin 3, (187 / 450 : ℂ) * J6_3 x ^ 3 * x j = 0 := fun j => by
      have hj := hsing.2.2 ⟨j.val, by omega⟩
      rw [S20_d_embed3 x j, hJ2, hJ10] at hj
      unfold S20_H3_d2 S20_H3_d6 S20_H3_d10 J2_3_d at hj
      linear_combination hj
    have hne : ∃ j : Fin 3, x j ≠ 0 := by
      by_contra hall; push_neg at hall
      apply hsing.1; ext i; fin_cases i
      · exact hall 0
      · exact hall 1
      · exact hall 2
      · rfl
    rcases hne with ⟨j, hxj⟩
    have hj := hgrad j
    have hcube : J6_3 x ^ 3 = 0 := by
      have h1 : (187 / 450 : ℂ) * J6_3 x ^ 3 = 0 := (mul_eq_zero.mp hj).resolve_right hxj
      linear_combination (450 / 187 : ℂ) * h1
    exact c_eq_zero_of_pow_eq_zero hcube
  set u := x 0 ^ 2; set v := x 1 ^ 2; set w := x 2 ^ 2
  have hsum : u + v + w = 0 := hJ2
  have hw : w = -u - v := by linear_combination hsum
  have h6 : J6_uvw u v w = 0 := by rw [← J6_3_eq_uvw]; exact hJ6
  have h10 : J10_uvw u v w = 0 := by rw [← J10_3_eq_uvw]; exact hJ10
  have hu0 : u = 0 := by
    have h7 := bezout_2A u v
    rw [← hw, h6, h10, mul_zero, mul_zero, add_zero] at h7
    exact c_eq_zero_of_pow_eq_zero h7.symm
  have hv0 : v = 0 := by
    have hu_eq : u = -v - w := by linear_combination hsum
    have h7 := bezout_2A v w
    rw [← hu_eq, J6_uvw_cyc, J10_uvw_cyc, h6, h10, mul_zero, mul_zero, add_zero] at h7
    exact c_eq_zero_of_pow_eq_zero h7.symm
  have hw0 : w = 0 := by linear_combination hsum - hu0 - hv0
  apply hsing.1
  ext i; fin_cases i
  · exact c_eq_zero_of_pow_eq_zero hu0
  · exact c_eq_zero_of_pow_eq_zero hv0
  · exact c_eq_zero_of_pow_eq_zero hw0
  · rfl

/-! ### 2. Case 2B: `J₂ ≠ 0` and `det J_H3 ≠ 0` forces `x ∈ orbit2` -/

private noncomputable def F6_p (u v : ℂ) : ℂ :=
  (-1 : ℂ) * u ^ 3 + (((-3 : ℂ) / 2) + ((11 : ℂ) / 10) * s5C) * u ^ 2 * v + ((120 : ℂ) + (-8 : ℂ) * s5C) * u ^ 2 + (((3 : ℂ) / 2) + ((11 : ℂ) / 10) * s5C) * u * v ^ 2 + ((-96 : ℂ) * s5C) * u * v + ((-3200 : ℂ) + (640 : ℂ) * s5C) * u + (1 : ℂ) * v ^ 3 + ((-120 : ℂ) + (-8 : ℂ) * s5C) * v ^ 2 + ((3200 : ℂ) + (640 : ℂ) * s5C) * v + (((-65536 : ℂ) / 5) * s5C)

private noncomputable def F10_p (u v : ℂ) : ℂ :=
  (-1 : ℂ) * u ^ 5 + (((-5 : ℂ) / 2) + ((-19 : ℂ) / 6) * s5C) * u ^ 4 * v + ((200 : ℂ) + ((40 : ℂ) / 3) * s5C) * u ^ 4 + ((-1 : ℂ) + ((-19 : ℂ) / 3) * s5C) * u ^ 3 * v ^ 2 + ((320 : ℂ) + ((1600 : ℂ) / 3) * s5C) * u ^ 3 * v + ((-1280 : ℂ) + ((-6400 : ℂ) / 3) * s5C) * u ^ 3 + ((1 : ℂ) + ((-19 : ℂ) / 3) * s5C) * u ^ 2 * v ^ 3 + ((800 : ℂ) * s5C) * u ^ 2 * v ^ 2 + ((7680 : ℂ) + (-44032 : ℂ) * s5C) * u ^ 2 * v + ((-1126400 : ℂ) + ((634880 : ℂ) / 3) * s5C) * u ^ 2 + (((5 : ℂ) / 2) + ((-19 : ℂ) / 6) * s5C) * u * v ^ 4 + ((-320 : ℂ) + ((1600 : ℂ) / 3) * s5C) * u * v ^ 3 + ((-7680 : ℂ) + (-44032 : ℂ) * s5C) * u * v ^ 2 + (((5570560 : ℂ) / 3) * s5C) * u * v + ((36864000 : ℂ) + ((-30310400 : ℂ) / 3) * s5C) * u + (1 : ℂ) * v ^ 5 + ((-200 : ℂ) + ((40 : ℂ) / 3) * s5C) * v ^ 4 + ((1280 : ℂ) + ((-6400 : ℂ) / 3) * s5C) * v ^ 3 + ((1126400 : ℂ) + ((634880 : ℂ) / 3) * s5C) * v ^ 2 + ((-36864000 : ℂ) + ((-30310400 : ℂ) / 3) * s5C) * v + ((171966464 : ℂ) * s5C)

private noncomputable def Q1_p (u v : ℂ) : ℂ :=
  (((367 : ℂ) / 15) + ((-32 : ℂ) / 15) * s5C) * u ^ 2 + ((1 : ℂ) + ((-64 : ℂ) / 15) * s5C) * u * v + ((-368 : ℂ) + ((544 : ℂ) / 3) * s5C) * u + (1 : ℂ) * v ^ 2 + ((-80 : ℂ) + ((64 : ℂ) / 3) * s5C) * v + (((-32000 : ℂ) / 3) + ((-2560 : ℂ) / 3) * s5C)

private noncomputable def R2_p (u v : ℂ) : ℂ :=
  (((352 : ℂ) / 15) + ((-32 : ℂ) / 15) * s5C) * u ^ 5 + (((704 : ℂ) / 15) + ((-2816 : ℂ) / 75) * s5C) * u ^ 4 * v + (((-9568 : ℂ) / 3) + ((3232 : ℂ) / 5) * s5C) * u ^ 4 + (((-2816 : ℂ) / 75) * s5C) * u ^ 3 * v ^ 2 + ((-2624 : ℂ) + ((61504 : ℂ) / 15) * s5C) * u ^ 3 * v + (((373760 : ℂ) / 3) + (-50176 : ℂ) * s5C) * u ^ 3 + (((16448 : ℂ) / 15) * s5C) * u ^ 2 * v ^ 2 + (((117760 : ℂ) / 3) + (-95232 : ℂ) * s5C) * u ^ 2 * v + (((-26673152 : ℂ) / 15) + ((102387712 : ℂ) / 75) * s5C) * u ^ 2 + (((-22528 : ℂ) / 3) * s5C) * u * v ^ 2 + (((-2080768 : ℂ) / 5) + ((9310208 : ℂ) / 15) * s5C) * u * v + (((52035584 : ℂ) / 3) + ((-162463744 : ℂ) / 15) * s5C) * u + (((299008 : ℂ) / 15) * s5C) * v ^ 2 + (((4194304 : ℂ) / 3) + ((-4784128 : ℂ) / 3) * s5C) * v + (((-167772160 : ℂ) / 3) + ((96468992 : ℂ) / 3) * s5C)

private noncomputable def r2_2_p (u : ℂ) : ℂ :=
  (((-2816 : ℂ) / 75) * s5C) * u ^ 3 + (((16448 : ℂ) / 15) * s5C) * u ^ 2 + (((-22528 : ℂ) / 3) * s5C) * u + (((299008 : ℂ) / 15) * s5C)

private noncomputable def r2_1_p (u : ℂ) : ℂ :=
  (((704 : ℂ) / 15) + ((-2816 : ℂ) / 75) * s5C) * u ^ 4 + ((-2624 : ℂ) + ((61504 : ℂ) / 15) * s5C) * u ^ 3 + (((117760 : ℂ) / 3) + (-95232 : ℂ) * s5C) * u ^ 2 + (((-2080768 : ℂ) / 5) + ((9310208 : ℂ) / 15) * s5C) * u + (((4194304 : ℂ) / 3) + ((-4784128 : ℂ) / 3) * s5C)

private noncomputable def r2_0_p (u : ℂ) : ℂ :=
  (((352 : ℂ) / 15) + ((-32 : ℂ) / 15) * s5C) * u ^ 5 + (((-9568 : ℂ) / 3) + ((3232 : ℂ) / 5) * s5C) * u ^ 4 + (((373760 : ℂ) / 3) + (-50176 : ℂ) * s5C) * u ^ 3 + (((-26673152 : ℂ) / 15) + ((102387712 : ℂ) / 75) * s5C) * u ^ 2 + (((52035584 : ℂ) / 3) + ((-162463744 : ℂ) / 15) * s5C) * u + (((-167772160 : ℂ) / 3) + ((96468992 : ℂ) / 3) * s5C)

private noncomputable def f6_0_p (u : ℂ) : ℂ :=
  (-1 : ℂ) * u ^ 3 + ((120 : ℂ) + (-8 : ℂ) * s5C) * u ^ 2 + ((-3200 : ℂ) + (640 : ℂ) * s5C) * u + (((-65536 : ℂ) / 5) * s5C)

private noncomputable def f6_1_p (u : ℂ) : ℂ :=
  (((-3 : ℂ) / 2) + ((11 : ℂ) / 10) * s5C) * u ^ 2 + ((-96 : ℂ) * s5C) * u + ((3200 : ℂ) + (640 : ℂ) * s5C)

private noncomputable def f6_2_p (u : ℂ) : ℂ :=
  (((3 : ℂ) / 2) + ((11 : ℂ) / 10) * s5C) * u + ((-120 : ℂ) + (-8 : ℂ) * s5C)

private noncomputable def Q2_p (u v : ℂ) : ℂ :=
  (((-6336 : ℂ) / 25) + ((-1408 : ℂ) / 75) * s5C) * u ^ 4 + (((-2816 : ℂ) / 75) * s5C) * u ^ 3 * v + (((50784 : ℂ) / 5) + ((30752 : ℂ) / 15) * s5C) * u ^ 3 + (((16448 : ℂ) / 15) * s5C) * u ^ 2 * v + ((-124416 : ℂ) + (-47616 : ℂ) * s5C) * u ^ 2 + (((-22528 : ℂ) / 3) * s5C) * u * v + (((4130816 : ℂ) / 5) + ((4655104 : ℂ) / 15) * s5C) * u + (((299008 : ℂ) / 15) * s5C) * v + ((-2195456 : ℂ) + ((-2392064 : ℂ) / 3) * s5C)

private noncomputable def A1_p (u : ℂ) : ℂ :=
  ((-585728 : ℂ) / 225) * u ^ 8 + ((3407872 : ℂ) / 9) * u ^ 7 + ((-190840832 : ℂ) / 9) * u ^ 6 + ((128843251712 : ℂ) / 225) * u ^ 5 + ((-71261224960 : ℂ) / 9) * u ^ 4 + ((544923975680 : ℂ) / 9) * u ^ 3 + ((-53735057260544 : ℂ) / 225) * u ^ 2 + ((16969952657408 : ℂ) / 45) * u + ((-1219770712064 : ℂ) / 9)

private noncomputable def B1_p (u : ℂ) : ℂ :=
  (((-292864 : ℂ) / 225) + ((-22528 : ℂ) / 225) * s5C) * u ^ 9 + (((13205504 : ℂ) / 45) + ((950272 : ℂ) / 45) * s5C) * u ^ 8 + (((-231735296 : ℂ) / 9) + ((-5242880 : ℂ) / 3) * s5C) * u ^ 7 + (((85087485952 : ℂ) / 75) + ((949747712 : ℂ) / 15) * s5C) * u ^ 6 + (((-1208899076096 : ℂ) / 45) + (-713031680 : ℂ) * s5C) * u ^ 5 + (((3122910986240 : ℂ) / 9) + (-8858370048 : ℂ) * s5C) * u ^ 4 + (((-63532389367808 : ℂ) / 25) + ((42589776510976 : ℂ) / 225) * s5C) * u ^ 3 + (((438365434413056 : ℂ) / 45) + ((-9468926492672 : ℂ) / 9) * s5C) * u ^ 2 + (((-136369506615296 : ℂ) / 9) + ((5196910428160 : ℂ) / 3) * s5C) * u + (((48790828482560 : ℂ) / 9) + ((-2611340115968 : ℂ) / 75) * s5C)

private noncomputable def lc2_p (u : ℂ) : ℂ := 44 * u ^ 3 - 1285 * u ^ 2 + 8800 * u - 23360

private noncomputable def R15_p (u : ℂ) : ℂ :=
  (1 : ℂ) * u ^ 15 + (-400 : ℂ) * u ^ 14 + (70400 : ℂ) * u ^ 13 + (-7179520 : ℂ) * u ^ 12 + (470261760 : ℂ) * u ^ 11 + (-20726988800 : ℂ) * u ^ 10 + (626455830528 : ℂ) * u ^ 9 + (-13000303575040 : ℂ) * u ^ 8 + (182974021632000 : ℂ) * u ^ 7 + (-1705314555527168 : ℂ) * u ^ 6 + (10167574729850880 : ℂ) * u ^ 5 + (-37020277669888000 : ℂ) * u ^ 4 + (77281684914962432 : ℂ) * u ^ 3 + (-82778173053337600 : ℂ) * u ^ 2 + (34915936632832000 : ℂ) * u + (-168225279049728 : ℂ)

private noncomputable def q_plc_p (u : ℂ) : ℂ :=
  (((-92274688 : ℂ) / 16875) + ((394264576 : ℂ) / 185625) * s5C) * u ^ 12 + (((7163871232 : ℂ) / 3375) + ((-1819911651328 : ℂ) / 2041875) * s5C) * u ^ 11 + (((-128941293568 : ℂ) / 375) + ((242472788688896 : ℂ) / 1497375) * s5C) * u ^ 10 + (((103324233760768 : ℂ) / 3375) + ((-20560701542997753856 : ℂ) / 1235334375) * s5C) * u ^ 9 + (((-28258712460197888 : ℂ) / 16875) + ((192607010793561604096 : ℂ) / 181182375) * s5C) * u ^ 8 + (((203898505926803456 : ℂ) / 3375) + ((-261418558221995548823552 : ℂ) / 5979018375) * s5C) * u ^ 7 + (((-43058971045082955776 : ℂ) / 28125) + ((383421384628717919961893888 : ℂ) / 328846010625) * s5C) * u ^ 6 + (((479419298921586884608 : ℂ) / 16875) + ((-72450666433447767629166027008 : ℂ) / 3617306116875) * s5C) * u ^ 5 + (((-16868123827542949888 : ℂ) / 45) + ((117720999348656266093062319168 : ℂ) / 530538230475) * s5C) * u ^ 4 + (((53683851348251269660672 : ℂ) / 16875) + ((-3571179190230857308931551992730064 : ℂ) / 2188470200709375) * s5C) * u ^ 3 + (((-55600574689906572394496 : ℂ) / 3375) + ((12443114969998069747364127838933124 : ℂ) / 1604878147186875) * s5C) * u ^ 2 + (((32615996242940370354176 : ℂ) / 675) + ((-230026309887755061363877856062581277 : ℂ) / 10592195771433375) * s5C) * u + (((-8628500569274661732352 : ℂ) / 135) + ((21791220600422237224049363552218910777 : ℂ) / 776761023238447500) * s5C)

private noncomputable def rem_plc_p (u : ℂ) : ℂ :=
  (((-336399874056175774433083419056147907 : ℂ) / 3452271214393100) * s5C) * u ^ 2 + (((1283231252436083615630122155616008 : ℂ) / 1426558353055) * s5C) * u + (((-8902689536245185779809108437792733296 : ℂ) / 4315339017991375) * s5C)

private noncomputable def s_lc_p (u : ℂ) : ℂ :=
  ((21986913691368487833872735938864303084232893024920130877004818425 : ℂ) / 3112954707648251827616162148131404279176081904326438911629890454290432) * u + ((-39431759819200264605452585966446235647008458139768058754881220375 : ℂ) / 194559669228015739226010134258212767448505119020402431976868153393152)

private noncomputable def t_lc_p (u : ℂ) : ℂ :=
  (((6724507913337364778783692912213375 : ℂ) / 10542346459849927503363191645280309728017593908998799622144) * s5C) * u ^ 2 + (((-4799928260932300845986795933854875625 : ℂ) / 154621081411132270049326810797444542677591377331982394458112) * s5C) * u + (((10495812433049099446867619347909436725 : ℂ) / 28991452764587300634248777024520851752048383249746698960896) * s5C)

private lemma F6_p_eq (u v : ℂ) :
    F6_p u v = (-16 * s5C / 75) * (J6_uvw u v (80 - u - v) - 1058560) := by
  unfold F6_p J6_uvw
  linear_combination (((1 : ℂ) / 5) * u ^ 3 + ((3 : ℂ) / 10) * u ^ 2 * v + (-24 : ℂ) * u ^ 2 + ((-3 : ℂ) / 10) * u * v ^ 2 + (640 : ℂ) * u + ((-1 : ℂ) / 5) * v ^ 3 + (24 : ℂ) * v ^ 2 + (-640 : ℂ) * v) * s5C_sq

private lemma F10_p_eq (u v : ℂ) :
    F10_p u v = (64 * s5C / 375) * (J10_uvw u v (80 - u - v) - 3856384000) := by
  unfold F10_p J10_uvw
  linear_combination (((1 : ℂ) / 5) * u ^ 5 + ((1 : ℂ) / 2) * u ^ 4 * v + (-40 : ℂ) * u ^ 4 + ((1 : ℂ) / 5) * u ^ 3 * v ^ 2 + (-64 : ℂ) * u ^ 3 * v + (256 : ℂ) * u ^ 3 + ((-1 : ℂ) / 5) * u ^ 2 * v ^ 3 + (-1536 : ℂ) * u ^ 2 * v + (225280 : ℂ) * u ^ 2 + ((-1 : ℂ) / 2) * u * v ^ 4 + (64 : ℂ) * u * v ^ 3 + (1536 : ℂ) * u * v ^ 2 + (-7372800 : ℂ) * u + ((-1 : ℂ) / 5) * v ^ 5 + (40 : ℂ) * v ^ 4 + (-256 : ℂ) * v ^ 3 + (-225280 : ℂ) * v ^ 2 + (7372800 : ℂ) * v) * s5C_sq

private lemma step_div1 (u v : ℂ) : F10_p u v = Q1_p u v * F6_p u v + R2_p u v := by
  unfold F10_p Q1_p F6_p R2_p
  linear_combination (((176 : ℂ) / 75) * u ^ 4 * v + ((-256 : ℂ) / 15) * u ^ 4 + ((176 : ℂ) / 25) * u ^ 3 * v ^ 2 + ((-2192 : ℂ) / 5) * u ^ 3 * v + (2816 : ℂ) * u ^ 3 + ((352 : ℂ) / 75) * u ^ 2 * v ^ 3 + ((-3248 : ℂ) / 5) * u ^ 2 * v ^ 2 + ((67840 : ℂ) / 3) * u ^ 2 * v + ((-11313152 : ℂ) / 75) * u ^ 2 + ((-288 : ℂ) / 5) * u * v ^ 3 + (7168 : ℂ) * u * v ^ 2 + ((-6688768 : ℂ) / 25) * u * v + ((14614528 : ℂ) / 5) * u + ((512 : ℂ) / 3) * v ^ 3 + (-20480 : ℂ) * v ^ 2 + ((4128768 : ℂ) / 5) * v + ((-33554432 : ℂ) / 3)) * s5C_sq

private lemma step_div2 (u v : ℂ) :
    (r2_2_p u) ^ 2 * F6_p u v = Q2_p u v * R2_p u v + (A1_p u * v + B1_p u) := by
  unfold r2_2_p F6_p Q2_p R2_p A1_p B1_p
  linear_combination (((-8155136 : ℂ) / 5625) * u ^ 9 + (((-16310272 : ℂ) / 5625) + ((43614208 : ℂ) / 28125) * s5C) * u ^ 8 * v + (((301523968 : ℂ) / 1125) + ((-63438848 : ℂ) / 5625) * s5C) * u ^ 8 + (((43614208 : ℂ) / 28125) * s5C) * u ^ 7 * v ^ 2 + (((342083584 : ℂ) / 1125) + ((-1270759424 : ℂ) / 5625) * s5C) * u ^ 7 * v + (((-4168649728 : ℂ) / 225) + ((585367552 : ℂ) / 375) * s5C) * u ^ 7 + (((-572932096 : ℂ) / 5625) * s5C) * u ^ 6 * v ^ 2 + (((-2863962112 : ℂ) / 225) + ((12093773824 : ℂ) / 1125) * s5C) * u ^ 6 * v + (((408345329664 : ℂ) / 625) + ((-2399267618816 : ℂ) / 28125) * s5C) * u ^ 6 + (((975620096 : ℂ) / 375) * s5C) * u ^ 5 * v ^ 2 + (((1622291709952 : ℂ) / 5625) + ((-453795905536 : ℂ) / 1875) * s5C) * u ^ 5 * v + (((-15189371846656 : ℂ) / 1125) + ((4412669427712 : ℂ) / 1875) * s5C) * u ^ 5 + (((-63547867136 : ℂ) / 1875) * s5C) * u ^ 4 * v ^ 2 + (((-884415266816 : ℂ) / 225) + ((14826078208 : ℂ) / 5) * s5C) * u ^ 4 * v + (((7816535343104 : ℂ) / 45) + ((-886243852288 : ℂ) / 25) * s5C) * u ^ 4 + (((95189991424 : ℂ) / 375) * s5C) * u ^ 3 * v ^ 2 + (((1482426417152 : ℂ) / 45) + ((-321560510464 : ℂ) / 15) * s5C) * u ^ 3 * v + (((-525745579360256 : ℂ) / 375) + ((566135275651072 : ℂ) / 1875) * s5C) * u ^ 3 + (((-84762689536 : ℂ) / 75) * s5C) * u ^ 2 * v ^ 2 + (((-189620641857536 : ℂ) / 1125) + ((104901380145152 : ℂ) / 1125) * s5C) * u ^ 2 * v + (((1571996013953024 : ℂ) / 225) + ((-1695258622558208 : ℂ) / 1125) * s5C) * u ^ 2 + (((3186152701952 : ℂ) / 1125) * s5C) * u * v ^ 2 + (((110061758185472 : ℂ) / 225) + ((-51693689503744 : ℂ) / 225) * s5C) * u * v + (((-894916565663744 : ℂ) / 45) + ((313375846301696 : ℂ) / 75) * s5C) * u + (((-715246272512 : ℂ) / 225) * s5C) * v ^ 2 + (((-28845000359936 : ℂ) / 45) + ((11443940360192 : ℂ) / 45) * s5C) * v + (((230760002879488 : ℂ) / 9) + ((-5859297464418304 : ℂ) / 1125) * s5C)) * s5C_sq

private lemma R2_p_expand (u v : ℂ) : R2_p u v = r2_2_p u * v ^ 2 + r2_1_p u * v + r2_0_p u := by
  unfold R2_p r2_2_p r2_1_p r2_0_p; ring

private lemma F6_p_expand (u v : ℂ) : F6_p u v = v ^ 3 + f6_2_p u * v ^ 2 + f6_1_p u * v + f6_0_p u := by
  unfold F6_p f6_2_p f6_1_p f6_0_p; ring

private lemma r2_2_eq_lc2 (u : ℂ) : r2_2_p u = (-64 * s5C / 75) * lc2_p u := by
  unfold r2_2_p lc2_p; ring

private lemma lc2_ne_zero_of_F6_R2 {u v : ℂ} (hF6 : F6_p u v = 0) (hR2 : R2_p u v = 0) :
    lc2_p u ≠ 0 := by
  intro hlc
  have hr22 : r2_2_p u = 0 := by rw [r2_2_eq_lc2, hlc, mul_zero]
  have hlin : r2_1_p u * v + r2_0_p u = 0 := by
    rw [R2_p_expand, hr22] at hR2; linear_combination hR2
  have hPlc : -(r2_0_p u) ^ 3 + f6_2_p u * (r2_0_p u) ^ 2 * r2_1_p u
      - f6_1_p u * r2_0_p u * (r2_1_p u) ^ 2 + f6_0_p u * (r2_1_p u) ^ 3 = 0 := by
    rw [F6_p_expand] at hF6
    linear_combination (r2_1_p u) ^ 3 * hF6
      - ((r2_1_p u) ^ 2 * v ^ 2 + (f6_2_p u * (r2_1_p u) ^ 2 - r2_1_p u * r2_0_p u) * v
        + (f6_1_p u * (r2_1_p u) ^ 2 - f6_2_p u * r2_1_p u * r2_0_p u + (r2_0_p u) ^ 2)) * hlin
  have hrem : rem_plc_p u = 0 := by
    have hdiv : -(r2_0_p u) ^ 3 + f6_2_p u * (r2_0_p u) ^ 2 * r2_1_p u
        - f6_1_p u * r2_0_p u * (r2_1_p u) ^ 2 + f6_0_p u * (r2_1_p u) ^ 3
        = q_plc_p u * lc2_p u + rem_plc_p u := by
      unfold r2_0_p r2_1_p f6_0_p f6_1_p f6_2_p q_plc_p lc2_p rem_plc_p
      linear_combination ((((-4060086272 : ℂ) / 84375) + ((221708288 : ℂ) / 28125) * s5C + ((1316356096 : ℂ) / 421875) * s5C ^ 2) * u ^ 15 + (((338924929024 : ℂ) / 16875) + ((-42417225728 : ℂ) / 9375) * s5C + ((-122714882048 : ℂ) / 84375) * s5C ^ 2) * u ^ 14 + (((-20142910078976 : ℂ) / 5625) + ((5973821095936 : ℂ) / 5625) * s5C + ((2745391382528 : ℂ) / 9375) * s5C ^ 2) * u ^ 13 + (((6100945519771648 : ℂ) / 16875) + ((-19287460984291328 : ℂ) / 140625) * s5C + ((-14086993470521344 : ℂ) / 421875) * s5C ^ 2) * u ^ 12 + (((-1959139042574467072 : ℂ) / 84375) + ((924387356712108032 : ℂ) / 84375) * s5C + ((333347220578369536 : ℂ) / 140625) * s5C ^ 2) * u ^ 11 + (((45787693967212544 : ℂ) / 45) + ((-645285456751099904 : ℂ) / 1125) * s5C + ((-609594369797783552 : ℂ) / 5625) * s5C ^ 2) * u ^ 10 + (((-13537748381614506770432 : ℂ) / 421875) + ((1712399306385818386432 : ℂ) / 84375) * s5C + ((6735124859509526233088 : ℂ) / 2109375) * s5C ^ 2) * u ^ 9 + (((63924573612158356553728 : ℂ) / 84375) + ((-41656895655147703631872 : ℂ) / 84375) * s5C + ((-24939767656498207916032 : ℂ) / 421875) * s5C ^ 2) * u ^ 8 + (((-8485515221325825703936 : ℂ) / 625) + ((47072258168753500454912 : ℂ) / 5625) * s5C + ((18136576085550061060096 : ℂ) / 28125) * s5C ^ 2) * u ^ 7 + (((5104273665799387378352128 : ℂ) / 28125) + ((-42377996558211846353453056 : ℂ) / 421875) * s5C + ((-1393483756846332692660224 : ℂ) / 421875) * s5C ^ 2) * u ^ 6 + (((-29615983773596466339119104 : ℂ) / 16875) + ((73188865499757605684248576 : ℂ) / 84375) * s5C + ((-191747272350290602360832 : ℂ) / 28125) * s5C ^ 2) * u ^ 5 + (((2702117186250057464152064 : ℂ) / 225) + ((-674113825345925120262144 : ℂ) / 125) * s5C + ((51696096943002009731072 : ℂ) / 225) * s5C ^ 2) * u ^ 4 + (((-106571681917477975150821376 : ℂ) / 1875) + ((400279573342407648291586048 : ℂ) / 16875) * s5C + ((-28294868721573889606418432 : ℂ) / 16875) * s5C ^ 2) * u ^ 3 + (((200741589348902822324731904 : ℂ) / 1125) + ((-238403098768703560544681984 : ℂ) / 3375) * s5C + ((22160029705118520847630336 : ℂ) / 3375) * s5C ^ 2) * u ^ 2 + (((-76104246485544811179802624 : ℂ) / 225) + ((29055543187722377067757568 : ℂ) / 225) * s5C + ((-3212627085629243053309952 : ℂ) / 225) * s5C ^ 2) * u + (((40312354659651219613548544 : ℂ) / 135) + ((-15056137973398358267527168 : ℂ) / 135) * s5C + ((1891485326301002362519552 : ℂ) / 135) * s5C ^ 2)) * s5C_sq
    rw [hPlc, hlc, mul_zero, zero_add] at hdiv
    exact hdiv.symm
  have h1 : (1 : ℂ) = 0 := by
    have hbez : s_lc_p u * lc2_p u + t_lc_p u * rem_plc_p u = 1 := by
      unfold s_lc_p lc2_p t_lc_p rem_plc_p
      linear_combination (((-4397382738273697566774547187772860616846578604984026175400963685 : ℂ) / 70748970628369359718549139730259188163092770552873611627952055779328) * u ^ 4 + ((1600375514460728375679002462909107981678092059069116615439644880575 : ℂ) / 444707815378321689659451735447343468453725986332348415947127207755776) * u ^ 3 + ((-597739179980238174539395978411988376216513903555314547451190650625 : ℂ) / 9264746153715035201238577821819655592785958048590591998898483494912) * u ^ 2 + ((18955019019918016038271847548773437809832722772317115406169088710025 : ℂ) / 48639917307003934806502533564553191862126279755100607994217038348288) * u + ((-11352597502320350655583785529968301519775194736321553445893080540107 : ℂ) / 15199974158438729627032041738922872456914462423468939998192824483840)) * s5C_sq
    rw [hlc, hrem, mul_zero, mul_zero, add_zero] at hbez
    exact hbez.symm
  norm_num at h1

private lemma step_R0 (u : ℂ) :
    r2_2_p u * (B1_p u) ^ 2 - r2_1_p u * A1_p u * B1_p u + r2_0_p u * (A1_p u) ^ 2 =
      ((68719476736 : ℂ) / 3796875) * s5C * (lc2_p u) ^ 2 * R15_p u := by
  unfold r2_2_p r2_1_p r2_0_p A1_p B1_p lc2_p R15_p
  linear_combination ((((-1429150367744 : ℂ) / 3796875) * s5C) * u ^ 21 + (((1591553818624 : ℂ) / 9375) * s5C) * u ^ 20 + (((-5254170932150272 : ℂ) / 151875) * s5C) * u ^ 19 + (((3152961553855152128 : ℂ) / 759375) * s5C) * u ^ 18 + (((-5422604912250847232 : ℂ) / 16875) * s5C) * u ^ 17 + (((2502391392235094540288 : ℂ) / 151875) * s5C) * u ^ 16 + (((-2081399603003544572002304 : ℂ) / 3796875) * s5C) * u ^ 15 + (((2680167648601201407164416 : ℂ) / 253125) * s5C) * u ^ 14 + (((-1737803724823243834523648 : ℂ) / 30375) * s5C) * u ^ 13 + (((-9328785950115284853859549184 : ℂ) / 3796875) * s5C) * u ^ 12 + (((16594510967018344265428238336 : ℂ) / 253125) * s5C) * u ^ 11 + (((-95783734409497502879838109696 : ℂ) / 151875) * s5C) * u ^ 10 + (((-1729567973861645720142391279616 : ℂ) / 3796875) * s5C) * u ^ 9 + (((2216093304318907528453505941504 : ℂ) / 28125) * s5C) * u ^ 8 + (((-145734753873950001462653835280384 : ℂ) / 151875) * s5C) * u ^ 7 + (((24028341477931400033313264467181568 : ℂ) / 3796875) * s5C) * u ^ 6 + (((-6560720429998226512455814074073088 : ℂ) / 253125) * s5C) * u ^ 5 + (((10023317001035592052415603979321344 : ℂ) / 151875) * s5C) * u ^ 4 + (((-13519857502631353551027151399026688 : ℂ) / 140625) * s5C) * u ^ 3 + (((15740999515737914366952656554950656 : ℂ) / 253125) * s5C) * u ^ 2 + (((-4525744369715882695463438123008 : ℂ) / 1875) * s5C) * u + (((2038964615955476649026038792192 : ℂ) / 84375) * s5C)) * s5C_sq

-- Exact Z5_17 data for the 15 H₃-orbit triples (16*q_k, u_k, v_k, w_k) of p2 on x₄ = 0
private def orb15_g_arr : Array (Fin 120 × Fin 120) := #[
  (⟨2, by decide⟩, ⟨63, by decide⟩),
  (⟨11, by decide⟩, ⟨70, by decide⟩),
  (⟨30, by decide⟩, ⟨44, by decide⟩),
  (⟨13, by decide⟩, ⟨72, by decide⟩),
  (⟨4, by decide⟩, ⟨65, by decide⟩),
  (⟨5, by decide⟩, ⟨64, by decide⟩),
  (⟨29, by decide⟩, ⟨43, by decide⟩),
  (⟨7, by decide⟩, ⟨66, by decide⟩),
  (⟨3, by decide⟩, ⟨62, by decide⟩),
  (⟨9, by decide⟩, ⟨68, by decide⟩),
  (⟨12, by decide⟩, ⟨73, by decide⟩),
  (⟨8, by decide⟩, ⟨69, by decide⟩),
  (⟨10, by decide⟩, ⟨71, by decide⟩),
  (⟨0, by decide⟩, ⟨0, by decide⟩),
  (⟨6, by decide⟩, ⟨67, by decide⟩)
]
private lemma orb15_g_arr_size : orb15_g_arr.size = 15 := rfl
private def orb15_g (k : Fin 15) : Fin 120 × Fin 120 := orb15_g_arr[k.val]'(by rw [orb15_g_arr_size]; exact k.isLt)

private def orb15_u_arr : Array Z5_17 := #[
  ⟨29, -7, -1, -1⟩,
  ⟨26, 0, -6, 0⟩,
  ⟨6, -2, 0, 0⟩,
  ⟨22, 0, 0, -2⟩,
  ⟨27, -9, -3, 1⟩,
  ⟨27, -9, 3, -1⟩,
  ⟨6, 2, 0, 0⟩,
  ⟨27, 9, -3, -1⟩,
  ⟨29, -7, 1, 1⟩,
  ⟨29, 7, 1, -1⟩,
  ⟨22, 0, 0, 2⟩,
  ⟨29, 7, -1, 1⟩,
  ⟨26, 0, 6, 0⟩,
  ⟨68, 0, 0, 0⟩,
  ⟨27, 9, 3, 1⟩
]
private lemma orb15_u_arr_size : orb15_u_arr.size = 15 := rfl
private def orb15_u (k : Fin 15) : Z5_17 := orb15_u_arr[k.val]'(by rw [orb15_u_arr_size]; exact k.isLt)

private def orb15_v_arr : Array Z5_17 := #[
  ⟨29, 7, 1, -1⟩,
  ⟨27, -9, 3, -1⟩,
  ⟨6, 2, 0, 0⟩,
  ⟨29, -7, 1, 1⟩,
  ⟨27, 9, -3, -1⟩,
  ⟨27, 9, 3, 1⟩,
  ⟨68, 0, 0, 0⟩,
  ⟨26, 0, 6, 0⟩,
  ⟨29, 7, -1, 1⟩,
  ⟨22, 0, 0, 2⟩,
  ⟨29, -7, -1, -1⟩,
  ⟨22, 0, 0, -2⟩,
  ⟨27, -9, -3, 1⟩,
  ⟨6, -2, 0, 0⟩,
  ⟨26, 0, -6, 0⟩
]
private lemma orb15_v_arr_size : orb15_v_arr.size = 15 := rfl
private def orb15_v (k : Fin 15) : Z5_17 := orb15_v_arr[k.val]'(by rw [orb15_v_arr_size]; exact k.isLt)

private def orb15_w_arr : Array Z5_17 := #[
  ⟨22, 0, 0, 2⟩,
  ⟨27, 9, 3, 1⟩,
  ⟨68, 0, 0, 0⟩,
  ⟨29, 7, -1, 1⟩,
  ⟨26, 0, 6, 0⟩,
  ⟨26, 0, -6, 0⟩,
  ⟨6, -2, 0, 0⟩,
  ⟨27, -9, -3, 1⟩,
  ⟨22, 0, 0, -2⟩,
  ⟨29, -7, -1, -1⟩,
  ⟨29, 7, 1, -1⟩,
  ⟨29, -7, 1, 1⟩,
  ⟨27, 9, -3, -1⟩,
  ⟨6, 2, 0, 0⟩,
  ⟨27, -9, 3, -1⟩
]
private lemma orb15_w_arr_size : orb15_w_arr.size = 15 := rfl
private def orb15_w (k : Fin 15) : Z5_17 := orb15_w_arr[k.val]'(by rw [orb15_w_arr_size]; exact k.isLt)

private def R15_coeffs_Z5 : List Z5_17 := [
  Z5_17.ofZ5 ⟨-168225279049728, 0⟩, Z5_17.ofZ5 ⟨34915936632832000, 0⟩, Z5_17.ofZ5 ⟨-82778173053337600, 0⟩, Z5_17.ofZ5 ⟨77281684914962432, 0⟩, Z5_17.ofZ5 ⟨-37020277669888000, 0⟩, Z5_17.ofZ5 ⟨10167574729850880, 0⟩, Z5_17.ofZ5 ⟨-1705314555527168, 0⟩, Z5_17.ofZ5 ⟨182974021632000, 0⟩, Z5_17.ofZ5 ⟨-13000303575040, 0⟩, Z5_17.ofZ5 ⟨626455830528, 0⟩, Z5_17.ofZ5 ⟨-20726988800, 0⟩, Z5_17.ofZ5 ⟨470261760, 0⟩, Z5_17.ofZ5 ⟨-7179520, 0⟩, Z5_17.ofZ5 ⟨70400, 0⟩, Z5_17.ofZ5 ⟨-400, 0⟩, Z5_17.ofZ5 ⟨1, 0⟩
]

private def A1_225_coeffs : List Z5_17 := [
  Z5_17.ofZ5 ⟨-30494267801600, 0⟩, Z5_17.ofZ5 ⟨84849763287040, 0⟩, Z5_17.ofZ5 ⟨-53735057260544, 0⟩, Z5_17.ofZ5 ⟨13623099392000, 0⟩, Z5_17.ofZ5 ⟨-1781530624000, 0⟩, Z5_17.ofZ5 ⟨128843251712, 0⟩, Z5_17.ofZ5 ⟨-4771020800, 0⟩, Z5_17.ofZ5 ⟨85196800, 0⟩, Z5_17.ofZ5 ⟨-585728, 0⟩
]

private def B1_225_coeffs : List Z5_17 := [
  Z5_17.ofZ5 ⟨1219770712064000, -7834020347904⟩, Z5_17.ofZ5 ⟨-3409237665382400, 389768282112000⟩, Z5_17.ofZ5 ⟨2191827172065280, -236723162316800⟩, Z5_17.ofZ5 ⟨-571791504310272, 42589776510976⟩, Z5_17.ofZ5 ⟨78072774656000, -1993133260800⟩, Z5_17.ofZ5 ⟨-6044495380480, -160432128000⟩, Z5_17.ofZ5 ⟨255262457856, 14246215680⟩, Z5_17.ofZ5 ⟨-5793382400, -393216000⟩, Z5_17.ofZ5 ⟨66027520, 4751360⟩, Z5_17.ofZ5 ⟨-292864, -22528⟩
]

private def evalPolyZ5_17 (cs : List Z5_17) (x : Z5_17) : Z5_17 :=
  cs.foldr (fun c acc => c + x * acc) 0

private noncomputable def evalPolyC (cs : List Z5_17) (x : ℂ) : ℂ :=
  cs.foldr (fun c acc => c.toC + x * acc) 0

private lemma evalPolyZ5_17_toC (cs : List Z5_17) (x : Z5_17) :
    (evalPolyZ5_17 cs x).toC = evalPolyC cs x.toC := by
  induction cs with
  | nil => simp [evalPolyZ5_17, evalPolyC, Z5_17.toC_zero]
  | cons hd tl ih =>
    simp only [evalPolyZ5_17, evalPolyC, List.foldr_cons, Z5_17.toC_add, Z5_17.toC_mul] at ih ⊢
    rw [ih]

private def polyMulLinear (cs : List Z5_17) (r : Z5_17) : List Z5_17 :=
  -- Multiply polynomial cs(X) by (X - r)
  let shifted : List Z5_17 := 0 :: cs
  let scaled : List Z5_17 := cs.map (fun c => -r * c) ++ [0]
  List.zipWith (fun a b => a + b) shifted scaled

private lemma evalPolyC_mulLinear (cs : List Z5_17) (r : Z5_17) (x : ℂ) :
    evalPolyC (polyMulLinear cs r) x = (x - r.toC) * evalPolyC cs x := by
  have hzip : ∀ (l : List Z5_17) (a : Z5_17),
      evalPolyC (List.zipWith (fun p q => p + q) (a :: l) (l.map (fun c => -r * c) ++ [0])) x =
        a.toC + (x - r.toC) * evalPolyC l x := by
    intro l
    induction l with
    | nil =>
      intro a
      simp [evalPolyC, Z5_17.toC_add, Z5_17.toC_zero]
    | cons hd tl ih =>
      intro a
      simp only [List.map_cons, List.cons_append, List.zipWith_cons_cons, evalPolyC, List.foldr_cons]
      rw [Z5_17.toC_add, Z5_17.toC_mul, Z5_17.toC_neg]
      have hrec := ih hd
      simp only [evalPolyC] at hrec
      rw [hrec]; ring
  unfold polyMulLinear
  rw [hzip cs 0, Z5_17.toC_zero, zero_add]

private def R15_from_roots : List Z5_17 :=
  (List.finRange 15).foldl (fun acc k => polyMulLinear acc (orb15_u k)) [1]

private lemma R15_coeffs_eq_from_roots : R15_coeffs_Z5 = R15_from_roots := by decide

private lemma evalPolyC_R15_eq_R15_p (u : ℂ) : evalPolyC R15_coeffs_Z5 u = R15_p u := by
  unfold R15_coeffs_Z5 evalPolyC R15_p
  simp [List.foldr, Z5_17.toC_ofZ5, Z5.toC, Z5.toR]
  ring

private lemma evalPolyC_A1_225 (u : ℂ) : evalPolyC A1_225_coeffs u = 225 * A1_p u := by
  unfold A1_225_coeffs evalPolyC A1_p
  simp [List.foldr, Z5_17.toC_ofZ5, Z5.toC, Z5.toR]
  ring

private lemma evalPolyC_B1_225 (u : ℂ) : evalPolyC B1_225_coeffs u = 225 * B1_p u := by
  unfold B1_225_coeffs evalPolyC B1_p s5C
  simp [List.foldr, Z5_17.toC_ofZ5, Z5.toC, Z5.toR]
  ring

private lemma R15_p_eq_prod (u : ℂ) :
    R15_p u = ∏ k : Fin 15, (u - (orb15_u k).toC) := by
  rw [← evalPolyC_R15_eq_R15_p, R15_coeffs_eq_from_roots]
  unfold R15_from_roots
  have hfold : ∀ (l : List (Fin 15)) (init : List Z5_17),
      evalPolyC (l.foldl (fun acc k => polyMulLinear acc (orb15_u k)) init) u =
        (l.map (fun k => u - (orb15_u k).toC)).prod * evalPolyC init u := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons hd tl ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, evalPolyC_mulLinear]
      ring
  rw [hfold]
  have h1 : evalPolyC [1] u = 1 := by simp [evalPolyC, Z5_17.toC_one]
  rw [h1, mul_one, ← Fin.prod_univ_def]

private lemma orb15_A1_ne_zero (k : Fin 15) :
    evalPolyZ5_17 A1_225_coeffs (orb15_u k) ≠ 0 := by revert k; decide

private lemma orb15_AB_zero (k : Fin 15) :
    evalPolyZ5_17 A1_225_coeffs (orb15_u k) * orb15_v k + evalPolyZ5_17 B1_225_coeffs (orb15_u k) = 0 := by
  revert k; decide

private lemma orb15_sum80 (k : Fin 15) :
    orb15_u k + orb15_v k + orb15_w k = Z5_17.ofInt 80 := by revert k; decide

-- Verify T_act (orb15_g k) p2C has coord 3 = 0 and squares = (orb15_u k, orb15_v k, orb15_w k)!
private structure Q4Z5_17' where
  c0 : Z5_17
  c1 : Z5_17
  c2 : Z5_17
  c3 : Z5_17
  deriving DecidableEq

private def Q4Z5_17'.qmul (a b : Q4Z5_17') : Q4Z5_17' :=
  ⟨a.c0 * b.c0 - a.c1 * b.c1 - a.c2 * b.c2 - a.c3 * b.c3,
   a.c0 * b.c1 + a.c1 * b.c0 + a.c2 * b.c3 - a.c3 * b.c2,
   a.c0 * b.c2 - a.c1 * b.c3 + a.c2 * b.c0 + a.c3 * b.c1,
   a.c0 * b.c3 + a.c1 * b.c2 - a.c2 * b.c1 + a.c3 * b.c0⟩

private def Q4Z5_17'.ofQ4Z5 (a : Q4Z5) : Q4Z5_17' :=
  ⟨Z5_17.ofZ5 a.c0, Z5_17.ofZ5 a.c1, Z5_17.ofZ5 a.c2, Z5_17.ofZ5 a.c3⟩

private def orb15_T_raw (k : Fin 15) : Q4Z5_17' :=
  let g := orb15_g k
  let p2Q : Q4Z5_17' := ⟨⟨0, 0, 2, 0⟩, ⟨-1, 1, 0, 0⟩, ⟨1, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩
  Q4Z5_17'.qmul (Q4Z5_17'.qmul (Q4Z5_17'.ofQ4Z5 (G120_Z5 g.1)) p2Q)
    (Q4Z5_17'.ofQ4Z5 (G120_Z5 g.2).qconj)

private lemma orb15_T_raw_spec (k : Fin 15) :
    let q := orb15_T_raw k
    q.c3 = 0 ∧
    q.c0 * q.c0 = Z5_17.smul 256 (orb15_u k) ∧
    q.c1 * q.c1 = Z5_17.smul 256 (orb15_v k) ∧
    q.c2 * q.c2 = Z5_17.smul 256 (orb15_w k) := by revert k; decide

private noncomputable def Q4Z5_17'.toC4 (a : Q4Z5_17') : C4
  | 0 => a.c0.toC | 1 => a.c1.toC | 2 => a.c2.toC | 3 => a.c3.toC

private lemma Q4Z5_17'_qmul_toC4 (a b : Q4Z5_17') :
    (Q4Z5_17'.qmul a b).toC4 = qmulC a.toC4 b.toC4 := by
  ext i
  fin_cases i <;>
    simp [Q4Z5_17'.qmul, Q4Z5_17'.toC4, qmulC, Z5_17.toC_add, Z5_17.toC_sub, Z5_17.toC_mul]

private lemma orb15_T_raw_toC (k : Fin 15) :
    let q := orb15_T_raw k
    let p := T_act (orb15_g k).1 (orb15_g k).2 p2C
    p 0 = q.c0.toC / 16 ∧ p 1 = q.c1.toC / 16 ∧ p 2 = q.c2.toC / 16 ∧ p 3 = q.c3.toC / 16 := by
  have hraw : (orb15_T_raw k).toC4 = fun i => 16 * T_act (orb15_g k).1 (orb15_g k).2 p2C i := by
    unfold orb15_T_raw T_act
    rw [Q4Z5_17'_qmul_toC4, Q4Z5_17'_qmul_toC4]
    have hg1 : (Q4Z5_17'.ofQ4Z5 (G120_Z5 (orb15_g k).1)).toC4 = fun i => 4 * G120_C (orb15_g k).1 i := by
      ext i; fin_cases i <;>
        simp [Q4Z5_17'.ofQ4Z5, Q4Z5_17'.toC4, G120_C, Q4Z5.toC4_eq, Q4Z5.coord, Z5_17.toC_ofZ5] <;> ring
    have hg2 : (Q4Z5_17'.ofQ4Z5 (G120_Z5 (orb15_g k).2).qconj).toC4 =
        fun i => 4 * qconjC (G120_C (orb15_g k).2) i := by
      ext i; fin_cases i <;>
        simp [Q4Z5_17'.ofQ4Z5, Q4Z5_17'.toC4, Q4Z5.qconj, qconjC, G120_C, Q4Z5.toC4_eq, Q4Z5.coord,
          Z5_17.toC_ofZ5, Z5.toC_neg] <;> ring
    have hp2 : (⟨⟨0, 0, 2, 0⟩, ⟨-1, 1, 0, 0⟩, ⟨1, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩ : Q4Z5_17').toC4 = p2C := by
      ext i; fin_cases i <;> simp [Q4Z5_17'.toC4, p2C_val, Z5_17.toC, Z5_17.toR] <;> ring
    rw [hg1, hg2, hp2, qmulC_smul_left, qmulC_smul_left, qmulC_smul_right]
    ext i; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := congrFun hraw 0; change (orb15_T_raw k).c0.toC = _ at h; linear_combination -h / 16
  · have h := congrFun hraw 1; change (orb15_T_raw k).c1.toC = _ at h; linear_combination -h / 16
  · have h := congrFun hraw 2; change (orb15_T_raw k).c2.toC = _ at h; linear_combination -h / 16
  · have h := congrFun hraw 3; change (orb15_T_raw k).c3.toC = _ at h; linear_combination -h / 16

theorem case2B_mem_orbit2 {x : C3} (hsing : IsProjSingular (embed3 x))
    (hJ2 : J2_3 x ≠ 0) (hdet : (J_H3_mat x).det ≠ 0) :
    mkProj (embed3 x) ∈ orbit2 := by
  classical
  -- Scale x by c with c^2 = 80 / J2_3 x so J2_3 y = 80
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (80 / J2_3 x) (by omega : 0 < 2)
  have hc_ne : c ≠ 0 := by
    intro h0; rw [h0] at hc; norm_num at hc
    have h80 : (80 : ℂ) = 0 := by
      have := (div_eq_zero_iff.mp hc.symm).resolve_right hJ2; exact this
    norm_num at h80
  let y : C3 := fun j => c * x j
  have hpeq : ProjEq (embed3 y) (embed3 x) := ⟨c, hc_ne, fun i => by fin_cases i <;> simp [embed3, y]⟩
  have hsing_y : IsProjSingular (embed3 y) := IsProjSingular_of_ProjEq hpeq.symm hsing
  have hJ2_y : J2_3 y = 80 := by
    have hsc : J2_3 y = c ^ 2 * J2_3 x := by unfold J2_3 y; ring
    rw [hsc, hc, div_mul_cancel₀ _ hJ2]
  have hdet_y : (J_H3_mat y).det ≠ 0 := by
    have hsc : (J_H3_mat y).det = c ^ 15 * (J_H3_mat x).det := J_H3_det_smul c x
    rw [hsc]; exact mul_ne_zero (pow_ne_zero 15 hc_ne) hdet
  -- Since (J_H3_mat y)^T is invertible and kills (d2, d6, d10), all 3 partial derivatives of S20_H3 vanish!
  let dvec : Fin 3 → ℂ := ![S20_H3_d2 (J2_3 y) (J6_3 y) (J10_3 y),
                            S20_H3_d6 (J2_3 y) (J6_3 y) (J10_3 y),
                            S20_H3_d10 (J2_3 y) (J6_3 y) (J10_3 y)]
  have hMv : (J_H3_mat y)ᵀ.mulVec dvec = 0 := by
    ext j
    have hj := hsing_y.2.2 ⟨j.val, by omega⟩
    rw [S20_d_embed3 y j] at hj
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, J_H3_mat, dvec, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
      Pi.zero_apply]
    linear_combination hj
  have hdetT : (J_H3_mat y)ᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact hdet_y
  have hdvec0 : dvec = 0 := by
    have hinv := isUnit_iff_ne_zero.mpr hdetT
    have h1 := congrArg ((J_H3_mat y)ᵀ)⁻¹.mulVec hMv
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hinv, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  have hd6 : S20_H3_d6 80 (J6_3 y) (J10_3 y) = 0 := by
    simpa [dvec, hJ2_y] using congrFun hdvec0 1
  have hd10 : S20_H3_d10 80 (J6_3 y) (J10_3 y) = 0 := by
    simpa [dvec, hJ2_y] using congrFun hdvec0 2
  have hS : S20_H3 80 (J6_3 y) (J10_3 y) = 0 := by
    have h := hsing_y.2.1; rw [S20_embed3, hJ2_y] at h; exact h
  -- Uniquely solve for J6_3 y = 1058560 and J10_3 y = 3856384000!
  have hJ10_expr : J10_3 y = 14400 * J6_3 y - 11386880000 := by
    unfold S20_H3_d10 at hd10
    linear_combination (250 / 187 : ℂ) * hd10
  have hJ6_eq : J6_3 y = 1058560 := by
    unfold S20_H3_d6 at hd6
    rw [S20_H3_expanded] at hS
    rw [hJ10_expr] at hd6 hS
    have hfac1 : (J6_3 y - 1120000) * (J6_3 y - 1058560) = 0 := by
      linear_combination (15 / 748 : ℂ) * hd6
    have hfac2 : (J6_3 y - 1150720) * (J6_3 y - 1058560) ^ 2 = 0 := by
      linear_combination (45 / 748 : ℂ) * hS
    rcases mul_eq_zero.mp hfac1 with hbad | hgood
    · have hj : J6_3 y = 1120000 := by linear_combination hbad
      rw [hj] at hfac2; norm_num at hfac2
    · linear_combination hgood
  have hJ10_eq : J10_3 y = 3856384000 := by rw [hJ10_expr, hJ6_eq]; norm_num
  -- Now eliminate v and solve for (u, v, w) = (y 0 ^ 2, y 1 ^ 2, y 2 ^ 2)
  set u := y 0 ^ 2; set v := y 1 ^ 2; set w := y 2 ^ 2
  have hsum_y : u + v + w = 80 := hJ2_y
  have hw_eq : w = 80 - u - v := by linear_combination hsum_y
  have hF6 : F6_p u v = 0 := by
    rw [F6_p_eq, ← hw_eq, ← J6_3_eq_uvw, hJ6_eq]; ring
  have hF10 : F10_p u v = 0 := by
    rw [F10_p_eq, ← hw_eq, ← J10_3_eq_uvw, hJ10_eq]; ring
  have hR2 : R2_p u v = 0 := by
    have h := step_div1 u v; rw [hF6, hF10] at h; linear_combination -h
  have hR1 : A1_p u * v + B1_p u = 0 := by
    have h := step_div2 u v; rw [hF6, hR2] at h; linear_combination -h
  have hlc : lc2_p u ≠ 0 := lc2_ne_zero_of_F6_R2 hF6 hR2
  have hR0_zero : r2_2_p u * (B1_p u) ^ 2 - r2_1_p u * A1_p u * B1_p u + r2_0_p u * (A1_p u) ^ 2 = 0 := by
    rw [R2_p_expand] at hR2
    linear_combination (A1_p u) ^ 2 * hR2 - (r2_2_p u * A1_p u * v - r2_2_p u * B1_p u + r2_1_p u * A1_p u) * hR1
  have hR15 : R15_p u = 0 := by
    rw [step_R0] at hR0_zero
    have hs5_ne : s5C ≠ 0 := by
      intro h0; have h5 := s5C_sq; rw [h0] at h5; norm_num at h5
    have hc_ne : ((68719476736 : ℂ) / 3796875) * s5C * (lc2_p u) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hs5_ne) (pow_ne_zero 2 hlc)
    exact (mul_eq_zero.mp hR0_zero).resolve_left hc_ne
  rw [R15_p_eq_prod] at hR15
  obtain ⟨k, _, huk⟩ := Finset.prod_eq_zero_iff.mp hR15
  have hu_eq : u = (orb15_u k).toC := sub_eq_zero.mp huk
  have hv_eq : v = (orb15_v k).toC := by
    have hA_ne : A1_p u ≠ 0 := by
      intro hA0
      have h225 : evalPolyC A1_225_coeffs (orb15_u k).toC = 0 := by
        rw [evalPolyC_A1_225, ← hu_eq, hA0, mul_zero]
      rw [← evalPolyZ5_17_toC] at h225
      exact orb15_A1_ne_zero k ((Z5_17.toC_eq_zero_iff _).mp h225)
    have hAB_k : A1_p u * (orb15_v k).toC + B1_p u = 0 := by
      have hZ := congrArg Z5_17.toC (orb15_AB_zero k)
      rw [Z5_17.toC_add, Z5_17.toC_mul, Z5_17.toC_zero,
        evalPolyZ5_17_toC, evalPolyZ5_17_toC, evalPolyC_A1_225, evalPolyC_B1_225, ← hu_eq] at hZ
      linear_combination hZ / 225
    have hdiff : A1_p u * (v - (orb15_v k).toC) = 0 := by linear_combination hR1 - hAB_k
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hA_ne)
  have hw_k : w = (orb15_w k).toC := by
    have hsum80 := congrArg Z5_17.toC (orb15_sum80 k)
    rw [Z5_17.toC_add, Z5_17.toC_add, Z5_17.toC_ofInt] at hsum80
    push_cast at hsum80
    linear_combination hw_eq - hu_eq - hv_eq - hsum80
  -- Match y with T_act (orb15_g k) p2C up to one of the 8 sign flips in 2I × 2I!
  let q : C4 := T_act (orb15_g k).1 (orb15_g k).2 p2C
  obtain ⟨hq3, hq0sq, hq1sq, hq2sq⟩ := orb15_T_raw_spec k
  obtain ⟨hp0, hp1, hp2, hp3⟩ := orb15_T_raw_toC k
  have hq3C : q 3 = 0 := by change T_act (orb15_g k).1 (orb15_g k).2 p2C 3 = 0; rw [hp3, hq3, Z5_17.toC_zero]; ring
  have hsq0 : y 0 ^ 2 = q 0 ^ 2 := by
    have hZ := congrArg Z5_17.toC hq0sq
    rw [Z5_17.toC_mul, Z5_17.toC_smul] at hZ
    change u = T_act (orb15_g k).1 (orb15_g k).2 p2C 0 ^ 2
    rw [hu_eq, hp0]; push_cast at hZ; linear_combination -hZ / 256
  have hsq1 : y 1 ^ 2 = q 1 ^ 2 := by
    have hZ := congrArg Z5_17.toC hq1sq
    rw [Z5_17.toC_mul, Z5_17.toC_smul] at hZ
    change v = T_act (orb15_g k).1 (orb15_g k).2 p2C 1 ^ 2
    rw [hv_eq, hp1]; push_cast at hZ; linear_combination -hZ / 256
  have hsq2 : y 2 ^ 2 = q 2 ^ 2 := by
    have hZ := congrArg Z5_17.toC hq2sq
    rw [Z5_17.toC_mul, Z5_17.toC_smul] at hZ
    change w = T_act (orb15_g k).1 (orb15_g k).2 p2C 2 ^ 2
    rw [hw_k, hp2]; push_cast at hZ; linear_combination -hZ / 256
  have hsign : ∀ a b : ℂ, a ^ 2 = b ^ 2 → ∃ s : Bool, a = if s then -b else b := fun a b hab => by
    have : (a - b) * (a + b) = 0 := by linear_combination hab
    rcases mul_eq_zero.mp this with h1 | h2
    · exact ⟨false, by simp; linear_combination h1⟩
    · exact ⟨true, by simp; linear_combination h2⟩
  obtain ⟨b1, hb1⟩ := hsign (y 0) (q 0) hsq0
  obtain ⟨b2, hb2⟩ := hsign (y 1) (q 1) hsq1
  obtain ⟨b3, hb3⟩ := hsign (y 2) (q 2) hsq2
  let sf := signFlip_pair b1 b2 b3
  have hy_eq_T : embed3 y = T_act (gmul sf.1 (orb15_g k).1) (gmul sf.2 (orb15_g k).2) p2C := by
    rw [← T_act_comp]
    have hq_emb : q = embed3 (fun j => q ⟨j.val, by omega⟩) := by
      ext i; fin_cases i <;> simp [embed3, hq3C]
    change embed3 y = T_act sf.1 sf.2 q
    rw [hq_emb, T_act_signFlip]
    ext i; fin_cases i
    · change y 0 = if b1 then -q 0 else q 0; exact hb1
    · change y 1 = if b2 then -q 1 else q 1; exact hb2
    · change y 2 = if b3 then -q 2 else q 2; exact hb3
    · rfl
  have hmk : mkProj (embed3 x) = mkProj (T_act (gmul sf.1 (orb15_g k).1) (gmul sf.2 (orb15_g k).2) p2C) := by
    rw [← hy_eq_T, mkProj_eq_iff]; exact hpeq.symm
  rw [hmk]
  unfold orbit2 orbitOf
  exact Finset.mem_image.mpr ⟨(gmul sf.1 (orb15_g k).1, gmul sf.2 (orb15_g k).2), Finset.mem_univ _, rfl⟩


/-! ### 3. Case 2C: `det J_H3 = 0` reduces to `{x₃ = x₄ = 0}` and forces `x ∈ orbit1` -/

private def r15_to_e3_neg3_arr : Array Bool := #[true, true, false, true, false, true, false, true, false, true, true, false, true, false, true]
private def r15_to_e3_neg4_arr : Array Bool := #[false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]

private lemma r15_to_e3_neg3_arr_size : r15_to_e3_neg3_arr.size = 15 := rfl
private lemma r15_to_e3_neg4_arr_size : r15_to_e3_neg4_arr.size = 15 := rfl

private def r15_to_e3_neg3 (i : Fin 15) : Bool := r15_to_e3_neg3_arr[i.val]'(by rw [r15_to_e3_neg3_arr_size]; exact i.isLt)
private def r15_to_e3_neg4 (i : Fin 15) : Bool := r15_to_e3_neg4_arr[i.val]'(by rw [r15_to_e3_neg4_arr_size]; exact i.isLt)

private lemma r15_to_e3_spec (i : Fin 15) :
    let g := R15_to_e3 i
    let r120 : Fin 120 := ⟨(R15_idx i).val, by omega⟩
    gmul (gmul g.1 r120) (gconj g.2) = (if r15_to_e3_neg3 i then gneg idx_j else idx_j) ∧
    gmul (gmul g.1 idx_k) (gconj g.2) = (if r15_to_e3_neg4 i then gneg idx_k else idx_k) := by
  revert i; decide

private lemma S20_line_factored (y : ℂ) :
    S20 (embed3 ![1, y, 0]) =
      (187 / 6400000000 : ℂ) * (y ^ 2 - 4) ^ 2 * (4 * y ^ 2 - 1) ^ 2
        * (13 * y ^ 6 - 131 * y ^ 4 + 174 * y ^ 2 - 57)
        * (57 * y ^ 6 - 174 * y ^ 4 + 131 * y ^ 2 - 13) := by
  rw [S20_embed3, J6_3_eq_uvw, J10_3_eq_uvw, S20_H3_expanded]
  simp only [J2_3, J6_uvw, J10_uvw, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  linear_combination (((1683 : ℂ) / 204800) * y ^ 16 + (((-156519 : ℂ) / 3276800) + ((-2805 : ℂ) / 131072) * s5C) * y ^ 14 + (((196911 : ℂ) / 1638400) + ((2805 : ℂ) / 65536) * s5C) * y ^ 12 + ((-264231 : ℂ) / 1638400) * y ^ 10 + (((196911 : ℂ) / 1638400) + ((-2805 : ℂ) / 65536) * s5C) * y ^ 8 + (((-156519 : ℂ) / 3276800) + ((2805 : ℂ) / 131072) * s5C) * y ^ 6 + ((1683 : ℂ) / 204800) * y ^ 4) * s5C_sq

private noncomputable def F3_p (t : ℂ) : ℂ := 13 * t ^ 3 - 131 * t ^ 2 + 174 * t - 57
private noncomputable def F3_d (t : ℂ) : ℂ := 39 * t ^ 2 - 262 * t + 174
private noncomputable def G3_p (t : ℂ) : ℂ := 57 * t ^ 3 - 174 * t ^ 2 + 131 * t - 13
private noncomputable def G3_d (t : ℂ) : ℂ := 171 * t ^ 2 - 348 * t + 131

private lemma bezout_F3_F3d (t : ℂ) :
    (38461 / 178125 - 2158 / 59375 * t) * F3_p t
      + (2158 / 178125 * t ^ 2 - 20069 / 178125 * t + 239 / 3125) * F3_d t = 1 := by
  unfold F3_p F3_d; ring

private lemma bezout_G3_G3d (t : ℂ) :
    (7263 / 59375 - 378 / 3125 * t) * G3_p t
      + (126 / 3125 * t ^ 2 - 4857 / 59375 * t + 1174 / 59375) * G3_d t = 1 := by
  unfold G3_p G3_d; ring

private lemma bezout_F3_G3 (t : ℂ) :
    (30058 / 53125 * t ^ 2 - 60539 / 53125 * t + 15809 / 159375) * F3_p t
      + (-20566 / 159375 * t ^ 2 + 61961 / 53125 * t - 27192 / 53125) * G3_p t = 1 := by
  unfold F3_p G3_p; ring

private lemma line_singular_roots {y : ℂ} (hsing : IsProjSingular (embed3 ![1, y, 0])) :
    y = 2 ∨ y = -2 ∨ y = 1 / 2 ∨ y = -1 / 2 := by
  have hf0 : S20 (embed3 ![1, y, 0]) = 0 := hsing.2.1
  rw [S20_line_factored] at hf0
  let A (t : ℂ) : ℂ := (187 / 6400000000 : ℂ) * (t ^ 2 - 4) ^ 2 * (4 * t ^ 2 - 1) ^ 2
  let C (t : ℂ) : ℂ := F3_p (t ^ 2) * G3_p (t ^ 2)
  have hAC : A y * C y = 0 := by unfold A C F3_p G3_p; linear_combination hf0
  by_cases hA0 : A y = 0
  · have hfac : (y - 2) * (y + 2) * (2 * y - 1) * (2 * y + 1) = 0 := by
      have hsq : ((y - 2) * (y + 2) * (2 * y - 1) * (2 * y + 1)) ^ 2 = 0 := by
        unfold A at hA0; linear_combination (6400000000 / 187 : ℂ) * hA0
      exact c_eq_zero_of_pow_eq_zero hsq
    rcases mul_eq_zero.mp hfac with h123 | h4
    · rcases mul_eq_zero.mp h123 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · left; linear_combination h1
        · right; left; linear_combination h2
      · right; right; left; linear_combination h3 / 2
    · right; right; right; linear_combination h4 / 2
  · exfalso
    have hC0 : C y = 0 := (mul_eq_zero.mp hAC).resolve_left hA0
    -- Compute derivative of S20(embed3 ![1, t, 0]) at t = y via HasDerivAt.unique!
    let A' (t : ℂ) : ℂ := (187 / 6400000000 : ℂ) * (4 * t * (t ^ 2 - 4) * (4 * t ^ 2 - 1) ^ 2
      + (t ^ 2 - 4) ^ 2 * 16 * t * (4 * t ^ 2 - 1))
    let C' (t : ℂ) : ℂ := 2 * t * (F3_d (t ^ 2) * G3_p (t ^ 2) + F3_p (t ^ 2) * G3_d (t ^ 2))
    have hL : HasDerivAt (fun t => S20 (embed3 ![1, t, 0])) (S20_d 1 (embed3 ![1, y, 0])) y := by
      have h := hasDerivAt_S20 (embed3 ![1, y, 0]) 1
      have hupd : (fun t => S20 (upd (embed3 ![1, y, 0]) 1 t)) = fun t => S20 (embed3 ![1, t, 0]) :=
        funext fun t => congrArg S20 (by ext i; fin_cases i <;> simp [upd, embed3, Function.update])
      have hy1 : embed3 ![1, y, 0] 1 = y := rfl
      rw [hupd, hy1] at h
      exact h
    have hR : HasDerivAt (fun t => A t * C t) (A' y * C y + A y * C' y) y := by
      have hdA : HasDerivAt A (A' y) y := by
        unfold A A'
        have hsq := hasDerivAt_pow' (hasDerivAt_id' y) 2
        have h1 := hsq.sub_const 4
        have h2 := (hsq.const_mul 4).sub_const 1
        convert hasDerivAt_mul' ((hasDerivAt_pow' h1 2).const_mul (187 / 6400000000 : ℂ)) (hasDerivAt_pow' h2 2) using 1
        ring
      have hdC : HasDerivAt C (C' y) y := by
        unfold C C' F3_p G3_p F3_d G3_d
        have hsq := hasDerivAt_pow' (hasDerivAt_id' y) 2
        have hF : HasDerivAt (fun t => 13 * (t ^ 2) ^ 3 - 131 * (t ^ 2) ^ 2 + 174 * t ^ 2 - 57)
            (2 * y * (39 * (y ^ 2) ^ 2 - 262 * y ^ 2 + 174)) y := by
          convert (hasDerivAt_add' (hasDerivAt_sub' ((hasDerivAt_pow' hsq 3).const_mul 13)
            ((hasDerivAt_pow' hsq 2).const_mul 131)) (hsq.const_mul 174)).sub_const 57 using 1
          ring
        have hG : HasDerivAt (fun t => 57 * (t ^ 2) ^ 3 - 174 * (t ^ 2) ^ 2 + 131 * t ^ 2 - 13)
            (2 * y * (171 * (y ^ 2) ^ 2 - 348 * y ^ 2 + 131)) y := by
          convert (hasDerivAt_add' (hasDerivAt_sub' ((hasDerivAt_pow' hsq 3).const_mul 57)
            ((hasDerivAt_pow' hsq 2).const_mul 174)) (hsq.const_mul 131)).sub_const 13 using 1
          ring
        convert hasDerivAt_mul' hF hG using 1; ring
      exact hasDerivAt_mul' hdA hdC
    have hfun : (fun t => S20 (embed3 ![1, t, 0])) = fun t => A t * C t := by
      ext t; rw [S20_line_factored]; unfold A C F3_p G3_p; ring
    rw [hfun] at hL
    have hderiv0 : A' y * C y + A y * C' y = 0 := by
      rw [← hL.unique hR]; exact hsing.2.2 1
    rw [hC0, mul_zero, zero_add] at hderiv0
    have hC'0 : C' y = 0 := (mul_eq_zero.mp hderiv0).resolve_left hA0
    have hy_ne0 : y ≠ 0 := by
      intro hy0; rw [hy0] at hC0; unfold C F3_p G3_p at hC0; norm_num at hC0
    have hFG' : F3_d (y ^ 2) * G3_p (y ^ 2) + F3_p (y ^ 2) * G3_d (y ^ 2) = 0 := by
      unfold C' at hC'0
      exact (mul_eq_zero.mp hC'0).resolve_left (mul_ne_zero (by norm_num) hy_ne0)
    rcases mul_eq_zero.mp hC0 with hF0 | hG0
    · rw [hF0, zero_mul, add_zero] at hFG'
      rcases mul_eq_zero.mp hFG' with hFd0 | hG0'
      · have h1 := bezout_F3_F3d (y ^ 2); rw [hF0, hFd0] at h1; norm_num at h1
      · have h1 := bezout_F3_G3 (y ^ 2); rw [hF0, hG0'] at h1; norm_num at h1
    · rw [hG0, mul_zero, zero_add] at hFG'
      rcases mul_eq_zero.mp hFG' with hF0' | hGd0
      · have h1 := bezout_F3_G3 (y ^ 2); rw [hF0', hG0] at h1; norm_num at h1
      · have h1 := bezout_G3_G3d (y ^ 2); rw [hG0, hGd0] at h1; norm_num at h1

theorem case2C_mem_orbit1 {x : C3} (hsing : IsProjSingular (embed3 x))
    (hdet : (J_H3_mat x).det = 0) :
    mkProj (embed3 x) ∈ orbit1 := by
  classical
  obtain ⟨i, hi⟩ := det_J_H3_eq_zero_imp_mirror hdet
  let g := R15_to_e3 i
  let z : C4 := T_act g.1 g.2 (embed3 x)
  have hsing_z : IsProjSingular z := IsProjSingular_T_act g.1 g.2 hsing
  obtain ⟨hspec3, hspec4⟩ := r15_to_e3_spec i
  have hz2 : z 2 = 0 := by
    have hcoord2 : z 2 = qdotC (G120_C idx_j) z := by rw [G120_C_idx_j]; simp [qdotC]
    rw [hcoord2]
    have hact : qdotC (G120_C idx_j) (T_act g.1 g.2 (embed3 x)) =
        qdotC (T_act (gconj g.1) (gconj g.2) (G120_C idx_j)) (embed3 x) := qdotC_T_act _ _ _ _
    rw [hact]
    have hback : T_act g.1 g.2 (V60_C (R15_idx i)) =
        if r15_to_e3_neg3 i then qnegC (G120_C idx_j) else G120_C idx_j := by
      have hr : V60_C (R15_idx i) = G120_C ⟨(R15_idx i).val, by omega⟩ := by
        simp [G120_C, G120_Z5, V60_C, (R15_idx i).isLt]
      rw [hr]; unfold T_act
      rw [← G120_C_gconj, ← G120_C_gmul, ← G120_C_gmul, hspec3]
      split_ifs <;> simp [G120_C_gneg]
    have hinv_b := congrArg (T_act (gconj g.1) (gconj g.2)) hback
    rw [T_act_inv] at hinv_b
    cases hb : r15_to_e3_neg3 i <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hinv_b
    · rw [← hinv_b, ← qdot3_R15_eq_qdotC]; exact hi
    · have hqneg : T_act (gconj g.1) (gconj g.2) (qnegC (G120_C idx_j)) =
          qnegC (T_act (gconj g.1) (gconj g.2) (G120_C idx_j)) := by
        have : qnegC (G120_C idx_j) = fun l => (-1 : ℂ) * G120_C idx_j l := by ext l; simp [qnegC]
        rw [this, T_act_smul]; ext l; simp [qnegC]
      rw [hqneg] at hinv_b
      have hpos : T_act (gconj g.1) (gconj g.2) (G120_C idx_j) = qnegC (V60_C (R15_idx i)) := by
        ext l; have := congrFun hinv_b l; simp only [qnegC] at this ⊢; linear_combination this
      rw [hpos]
      have hd : qdotC (qnegC (V60_C (R15_idx i))) (embed3 x) = -qdot3 (R15_C i) x := by
        rw [qdot3_R15_eq_qdotC]; unfold qdotC qnegC; ring
      rw [hd, hi, neg_zero]
  have hz3 : z 3 = 0 := by
    have hcoord3 : z 3 = qdotC (G120_C idx_k) z := by rw [G120_C_idx_k]; simp [qdotC]
    rw [hcoord3, qdotC_T_act]
    have hback : T_act g.1 g.2 (G120_C idx_k) =
        if r15_to_e3_neg4 i then qnegC (G120_C idx_k) else G120_C idx_k := by
      unfold T_act; rw [← G120_C_gconj, ← G120_C_gmul, ← G120_C_gmul, hspec4]
      split_ifs <;> simp [G120_C_gneg]
    have hinv_b := congrArg (T_act (gconj g.1) (gconj g.2)) hback
    rw [T_act_inv] at hinv_b
    have hdotk : qdotC (G120_C idx_k) (embed3 x) = 0 := by rw [G120_C_idx_k]; simp [qdotC, embed3]
    cases hb : r15_to_e3_neg4 i <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hinv_b
    · rw [← hinv_b]; exact hdotk
    · have hqneg : T_act (gconj g.1) (gconj g.2) (qnegC (G120_C idx_k)) =
          qnegC (T_act (gconj g.1) (gconj g.2) (G120_C idx_k)) := by
        have : qnegC (G120_C idx_k) = fun l => (-1 : ℂ) * G120_C idx_k l := by ext l; simp [qnegC]
        rw [this, T_act_smul]; ext l; simp [qnegC]
      rw [hqneg] at hinv_b
      have hpos : T_act (gconj g.1) (gconj g.2) (G120_C idx_k) = qnegC (G120_C idx_k) := by
        ext l; have := congrFun hinv_b l; simp only [qnegC] at this ⊢; linear_combination this
      rw [hpos]
      have hd : qdotC (qnegC (G120_C idx_k)) (embed3 x) = -qdotC (G120_C idx_k) (embed3 x) := by
        unfold qdotC qnegC; ring
      rw [hd, hdotk, neg_zero]
  have hz0_ne : z 0 ≠ 0 := by
    intro hz0
    have hz1_ne : z 1 ≠ 0 := by
      intro hz1; apply hsing_z.1; ext l; fin_cases l <;> simp only [Pi.zero_apply] <;> assumption
    have hz_eq : z = fun l => z 1 * embed3 ![0, 1, 0] l := by
      ext l; fin_cases l <;> simp [embed3, hz0, hz2, hz3]
    have hS0 : S20 (embed3 ![0, 1, 0]) = 0 := by
      have h := hsing_z.2.1; rw [hz_eq, S20_homog] at h
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 20 hz1_ne)
    -- Evaluate S20(0, 1, 0, 0) = S20(1, 0, 0, 0) (by S20_line_factored at y = 0 and cyclic/quaternion swap)!
    have hswap : T_act idx_i idx_1 (embed3 ![1, 0, 0]) = embed3 ![0, 1, 0] := by
      unfold T_act; rw [G120_C_idx_i, G120_C_idx_1]
      ext l; fin_cases l <;> simp [qmulC, qconjC, embed3]
    rw [← hswap, S20_T_act, S20_line_factored] at hS0
    norm_num at hS0
  -- Scale z by (z 0)⁻¹ to embed3 ![1, y, 0]
  let y : ℂ := z 1 / z 0
  have hpeq_zy : ProjEq z (embed3 ![1, y, 0]) := by
    refine ⟨z 0, hz0_ne, fun l => ?_⟩
    fin_cases l
    · simp [embed3]
    · simp [embed3, y, mul_div_cancel₀ _ hz0_ne]
    · simp [embed3, hz2]
    · simp [embed3, hz3]
  have hsing_y : IsProjSingular (embed3 ![1, y, 0]) := IsProjSingular_of_ProjEq hpeq_zy hsing_z
  have hroots := line_singular_roots hsing_y
  -- Show embed3 ![1, y, 0] is projectively in the 2I × 2I-orbit of p1C, then pull back by g⁻¹!
  have hmem_p1 : ∃ a b : Fin 120, ProjEq (embed3 ![1, y, 0]) (T_act a b p1C) := by
    rcases hroots with hy | hy | hy | hy
    · rw [hy]; refine ⟨idx_1, idx_1, 1, one_ne_zero, fun l => ?_⟩
      rw [T_act_id]; fin_cases l <;> simp [embed3, p1C_val]
    · rw [hy]; refine ⟨idx_j, idx_j, 1, one_ne_zero, fun l => ?_⟩
      unfold T_act; rw [G120_C_idx_j]
      fin_cases l <;> simp [embed3, qmulC, qconjC, p1C_val]
    · rw [hy]; refine ⟨idx_k, idx_j, 1 / 2, by norm_num, fun l => ?_⟩
      unfold T_act; rw [G120_C_idx_k, G120_C_idx_j]
      fin_cases l <;> simp [embed3, qmulC, qconjC, p1C_val] <;> norm_num
    · rw [hy]; refine ⟨idx_i, idx_neg1, 1 / 2, by norm_num, fun l => ?_⟩
      unfold T_act; rw [G120_C_idx_i, G120_C_idx_neg1]
      fin_cases l <;> simp [embed3, qmulC, qconjC, p1C_val] <;> norm_num
  rcases hmem_p1 with ⟨a, b, hab⟩
  have hzx : ProjEq (embed3 x) (T_act (gmul (gconj g.1) a) (gmul (gconj g.2) b) p1C) := by
    have h1 : ProjEq z (T_act a b p1C) := hpeq_zy.trans hab
    have h2 := ProjEq_T_act (u := gconj g.1) (v := gconj g.2) h1
    dsimp only [z] at h2
    rw [T_act_inv, T_act_comp] at h2
    exact h2
  have hmk : mkProj (embed3 x) = mkProj (T_act (gmul (gconj g.1) a) (gmul (gconj g.2) b) p1C) :=
    mkProj_eq_iff.mpr hzx
  rw [hmk]
  unfold orbit1 orbitOf
  exact Finset.mem_image.mpr ⟨(gmul (gconj g.1) a, gmul (gconj g.2) b), Finset.mem_univ _, rfl⟩

/-- **Complete Classification on `{x₄ = 0}`:** every singular point on `{x₄ = 0}` lies in `all3000Nodes`. -/
theorem singular_embed3_mem_all3000Nodes {x : C3} (hsing : IsProjSingular (embed3 x)) :
    mkProj (embed3 x) ∈ all3000Nodes := by
  classical
  unfold all3000Nodes
  by_cases hJ2 : J2_3 x = 0
  · exact False.elim (case2A_impossible hsing hJ2)
  · by_cases hdet : (J_H3_mat x).det = 0
    · exact Finset.mem_union_left _ (case2C_mem_orbit1 hsing hdet)
    · exact Finset.mem_union_right _ (case2B_mem_orbit2 hsing hJ2 hdet)

end Icosic3000
