module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
Compact two-point comparison for the logarithmic modulus.

The geometric contact comparisons and the boundary barrier remain explicit
inputs. The conclusion follows from their scalar inequalities and compactness.
-/

@[expose] public section

namespace JSPPenrose

open Set Filter
open scoped NNReal Topology

/-- The scalar contradiction for the transverse and axial contact traces. -/
theorem logarithmic_contact_impossible
    {c C J k delta q r chiPlus chiMinus value transversePlus transverseMinus
      axialPlus axialMinus : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hJ : 0 ≤ J) (hk : 0 < k)
    (hq : 1 ≤ q) (hr : r ≤ delta) (hdominance : J * delta + 4 * C < c * k)
    (hplus : c ≤ chiPlus * (1 + q))
    (hminus : c ≤ chiMinus * (1 + q))
    (hsource : -2 * C * (1 + q) ≤ value)
    (hequation : value = transversePlus - transverseMinus +
      chiPlus * axialPlus - chiMinus * axialMinus)
    (htransverse : transversePlus - transverseMinus ≤ J * q * r)
    (haxialPlus : axialPlus ≤ -k * q ^ 2)
    (haxialMinus : k * q ^ 2 ≤ axialMinus) : False := by
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hchipos : 0 ≤ chiPlus := by
    by_contra hnegative
    have := mul_nonpos_of_nonpos_of_nonneg
      (le_of_lt (lt_of_not_ge hnegative)) (by linarith : 0 ≤ 1 + q)
    linarith
  have hchiminus : 0 ≤ chiMinus := by
    by_contra hnegative
    have := mul_nonpos_of_nonpos_of_nonneg
      (le_of_lt (lt_of_not_ge hnegative)) (by linarith : 0 ≤ 1 + q)
    linarith
  have hsum : 0 ≤ chiPlus + chiMinus := add_nonneg hchipos hchiminus
  have hsumBound : 2 * c ≤ (chiPlus + chiMinus) * (1 + q) := by
    nlinarith [hplus, hminus]
  have hqSquare : (1 + q) * q ≤ 2 * q ^ 2 := by
    nlinarith [mul_nonneg hqpos.le (sub_nonneg.mpr hq)]
  have hsumMul := mul_le_mul_of_nonneg_right hsumBound hqpos.le
  have hqMul := mul_le_mul_of_nonneg_left hqSquare hsum
  have hradial : c * q ≤ (chiPlus + chiMinus) * q ^ 2 := by
    nlinarith [hsumMul, hqMul]
  have hupperPlus := mul_le_mul_of_nonneg_left haxialPlus hchipos
  have hlowerMinus := mul_le_mul_of_nonneg_left haxialMinus hchiminus
  have hradialMul := mul_le_mul_of_nonneg_left hradial hk.le
  have hgeometry := mul_le_mul_of_nonneg_left hr (mul_nonneg hJ hqpos.le)
  have hsourceSimple : -4 * C * q ≤ value := by
    nlinarith [mul_nonneg hC (sub_nonneg.mpr hq)]
  have hstrict := mul_pos (sub_pos.mpr hdominance) hqpos
  nlinarith [hupperPlus, hlowerMinus, hradialMul, hgeometry]

/-- The usual order of choices makes every comparison slope at least one. -/
theorem logarithmic_comparison_slope_ge_one
    {B k delta r : ℝ} (hB : 0 < B) (hk : 0 < k) (hdelta : 0 < delta)
    (hlarge : 1 ≤ B * delta) (hsmall : 2 * k * delta ≤ 1)
    (hr : 0 ≤ r) (hrdelta : r ≤ delta) : 1 ≤ B / (k * (1 + B * r)) := by
  have hkB : 2 * k ≤ B := (mul_le_mul_iff_left₀ hdelta).mp (by nlinarith)
  have hlargeMul := mul_le_mul_of_nonneg_right hsmall hB.le
  have hrMul := mul_le_mul_of_nonneg_left hrdelta (mul_nonneg hk.le hB.le)
  have hden : 0 < k * (1 + B * r) := by positivity
  apply (le_div_iff₀ hden).mpr
  nlinarith [hlargeMul, hrMul]

/-- Explicit contact comparisons at positive interior maxima give a global
Lipschitz bound on a compact metric domain. The boundary and height inputs
are the conclusions needed from the separate barrier construction. -/
theorem lipschitzOnWith_of_logarithmic_contacts
    {X : Type*} [MetricSpace X] {domain : Set X} {f : X → ℝ}
    (hcompact : IsCompact domain) (hf : ContinuousOn f domain)
    {B k delta c C J : ℝ}
    (hB : 0 < B) (hk : 0 < k) (hdelta : 0 < delta)
    (hc : 0 < c) (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (hlarge : 1 ≤ B * delta) (hsmall : 2 * k * delta ≤ 1)
    (hdominance : J * delta + 4 * C < c * k)
    (hheight : ∀ x ∈ domain, ∀ y ∈ domain,
      |f x - f y| ≤ Real.log (1 + B * delta) / k)
    (hboundary : ∀ x ∈ domain, ∀ y ∈ domain,
      x ∉ interior domain ∨ y ∉ interior domain →
      f x - f y ≤ Real.log (1 + B * dist x y) / k)
    (hcontact : ∀ x ∈ interior domain, ∀ y ∈ interior domain,
      0 < dist x y → dist x y < delta →
      IsLocalMax (fun pair : X × X => f pair.1 - f pair.2 -
        Real.log (1 + B * dist pair.1 pair.2) / k) (x, y) →
      0 < f x - f y - Real.log (1 + B * dist x y) / k →
      ∃ chiPlus chiMinus value transversePlus transverseMinus axialPlus axialMinus : ℝ,
        c ≤ chiPlus * (1 + B / (k * (1 + B * dist x y))) ∧
        c ≤ chiMinus * (1 + B / (k * (1 + B * dist x y))) ∧
        -2 * C * (1 + B / (k * (1 + B * dist x y))) ≤ value ∧
        value = transversePlus - transverseMinus +
          chiPlus * axialPlus - chiMinus * axialMinus ∧
        transversePlus - transverseMinus ≤ J *
          (B / (k * (1 + B * dist x y))) * dist x y ∧
        axialPlus ≤ -k * (B / (k * (1 + B * dist x y))) ^ 2 ∧
        k * (B / (k * (1 + B * dist x y))) ^ 2 ≤ axialMinus) :
    LipschitzOnWith (NNReal.mk (B / k) (div_nonneg hB.le hk.le)) f domain := by
  let psi : ℝ → ℝ := fun r => Real.log (1 + B * r) / k
  let defect : X × X → ℝ := fun pair => f pair.1 - f pair.2 - psi (dist pair.1 pair.2)
  have hargument : Continuous (fun pair : X × X => 1 + B * dist pair.1 pair.2) :=
    continuous_const.add (continuous_const.mul (continuous_fst.dist continuous_snd))
  have hlog : Continuous (fun pair : X × X => psi (dist pair.1 pair.2)) :=
    (hargument.log (fun pair => ne_of_gt (by positivity))).div_const k
  have hdefect : ContinuousOn defect (domain ×ˢ domain) :=
    ((hf.comp (continuous_fst.continuousOn : ContinuousOn (Prod.fst : X × X → X) (domain ×ˢ domain))
      (fun _ hp => hp.1)).sub
      (hf.comp (continuous_snd.continuousOn : ContinuousOn (Prod.snd : X × X → X) (domain ×ˢ domain))
        (fun _ hp => hp.2))).sub hlog.continuousOn
  have hmodulus : ∀ x ∈ domain, ∀ y ∈ domain, f x - f y ≤ psi (dist x y) := by
    intro x hx y hy
    by_contra hfailure
    have hpositive : 0 < defect (x, y) := sub_pos.mpr (lt_of_not_ge hfailure)
    obtain ⟨pair, hpair, hmaximum⟩ := (hcompact.prod hcompact).exists_isMaxOn
      ⟨(x, y), hx, hy⟩ hdefect
    have hpositiveMax : 0 < defect pair :=
      hpositive.trans_le (isMaxOn_iff.mp hmaximum (x, y) ⟨hx, hy⟩)
    have hfirst : pair.1 ∈ interior domain := by
      by_contra hnot
      have hbound := hboundary pair.1 hpair.1 pair.2 hpair.2 (Or.inl hnot)
      change f pair.1 - f pair.2 ≤ psi (dist pair.1 pair.2) at hbound
      change 0 < f pair.1 - f pair.2 - psi (dist pair.1 pair.2) at hpositiveMax
      linarith
    have hsecond : pair.2 ∈ interior domain := by
      by_contra hnot
      have hbound := hboundary pair.1 hpair.1 pair.2 hpair.2 (Or.inr hnot)
      change f pair.1 - f pair.2 ≤ psi (dist pair.1 pair.2) at hbound
      change 0 < f pair.1 - f pair.2 - psi (dist pair.1 pair.2) at hpositiveMax
      linarith
    have hne : pair.1 ≠ pair.2 := by
      intro hequal
      simp [defect, psi, hequal] at hpositiveMax
    have hdist : 0 < dist pair.1 pair.2 := dist_pos.mpr hne
    have hdistSmall : dist pair.1 pair.2 < delta := by
      by_contra hnot
      have hargumentMono : 1 + B * delta ≤ 1 + B * dist pair.1 pair.2 := by
        nlinarith [le_of_not_gt hnot]
      have hlogMono := Real.log_le_log
        (by positivity : 0 < 1 + B * delta) hargumentMono
      have hpsiMono : psi delta ≤ psi (dist pair.1 pair.2) :=
        div_le_div_of_nonneg_right hlogMono hk.le
      have hheightBound := (abs_le.mp (hheight pair.1 hpair.1 pair.2 hpair.2)).2
      change f pair.1 - f pair.2 ≤ psi delta at hheightBound
      change 0 < f pair.1 - f pair.2 - psi (dist pair.1 pair.2) at hpositiveMax
      linarith
    have hneighborhood : domain ×ˢ domain ∈ 𝓝 pair :=
      mem_of_superset ((isOpen_interior.prod isOpen_interior).mem_nhds
        (show pair ∈ interior domain ×ˢ interior domain from ⟨hfirst, hsecond⟩))
        (Set.prod_mono interior_subset interior_subset)
    obtain ⟨chiPlus, chiMinus, value, transversePlus, transverseMinus,
      axialPlus, axialMinus, hplus, hminus, hsource, hequation, htransverse,
      haxialPlus, haxialMinus⟩ := hcontact pair.1 hfirst pair.2 hsecond hdist hdistSmall
        (hmaximum.isLocalMax hneighborhood) hpositiveMax
    exact logarithmic_contact_impossible hc hC hJ hk
      (logarithmic_comparison_slope_ge_one hB hk hdelta hlarge hsmall
        hdist.le hdistSmall.le) hdistSmall.le hdominance hplus hminus hsource
      hequation htransverse haxialPlus haxialMinus
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hupper := hmodulus x hx y hy
  have hlower := hmodulus y hy x hx
  rw [dist_comm y x] at hlower
  have habs : |f x - f y| ≤ psi (dist x y) := abs_le.mpr ⟨by linarith, hupper⟩
  have hlogBound : Real.log (1 + B * dist x y) ≤ B * dist x y := by
    have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + B * dist x y)
    linarith
  have hlinear : psi (dist x y) ≤ (B / k) * dist x y := by
    calc
      psi (dist x y) ≤ (B * dist x y) / k := div_le_div_of_nonneg_right hlogBound hk.le
      _ = (B / k) * dist x y := by ring
  simpa only [Real.dist_eq, NNReal.coe_mk] using habs.trans hlinear

end JSPPenrose
