module

public import SecondForcingBudget
public import JSPPenrose.ConcentricSecondOrderCutoff

/-! Center-independent cutoff and source budgets for the localized gradient estimate. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.FixedProfileJet
open CompactFlatHessian Filter MeasureTheory Set Metric EllipticPdes.Sobolev
open scoped ContDiff Topology ENNReal

theorem uniform_second_gradient_cutoff (r : ℝ) (hr : 0 < r) :
    ∃ L ≥ (0:ℝ), ∃ D ≥ (0:ℝ), ∃ V ≥ (0:ℝ), ∀ center : SpatialPoint, ∃ η : SpatialPoint → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧ tsupport η ⊆ closedBall center r ∧
    (∀ y ∈ closedBall center (r/2), η =ᶠ[𝓝 y] (fun _ => (1:ℝ))) ∧ volume.real (tsupport η) ≤ V ∧
    (∀ j : SpatialIndex, (∫ x, (partialD j η x)^8) ≤ D) ∧ (∀ x, |η x| ≤ 1) ∧
    (∀ x i, |partialD i η x| ≤ L) ∧ (∀ x i j, |partialD i (partialD j η) x| ≤ L) := by
  obtain ⟨C,hC,hcut⟩ := exists_concentric_second_order_cutoff
  let L := max (C/(r-r/2)) (C/(r-r/2)^2)
  let V := volume.real (closedBall (0:SpatialPoint) r)
  have hL : 0 ≤ L := (div_nonneg (zero_le_one.trans hC) (by linarith)).trans (le_max_left _ _)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨L,hL,V*L^8,by positivity,V,hV,?_⟩
  intro center
  obtain ⟨η,hη,hcomp,hs,hone,hv,h₁,h₂⟩ := hcut center (show 0≤r/2 by positivity) (show r/2<r by linarith)
  let K := closedBall center r
  have hK : IsCompact K := isCompact_closedBall _ _
  have hvol : volume.real K = V := by
    change (volume (closedBall center r)).toReal = (volume (closedBall 0 r)).toReal
    rw [Measure.addHaar_closedBall_center volume center r]
  have hgrad (x i) : |partialD i η x| ≤ L := (h₁ x i).trans (le_max_left _ _)
  refine ⟨η,hη,hcomp,hs,hone,(measureReal_mono hs hK.measure_ne_top).trans_eq hvol,?_,hv,hgrad,
    fun x i j => (h₂ x i j).trans (le_max_right _ _)⟩
  intro j
  have hg : Continuous (partialD j η) := (hη.continuous_fderiv (by simp)).clm_apply continuous_const
  have hzero (x : SpatialPoint) (hx : x ∉ K) : (partialD j η x)^8 = 0 := by
    simp [partialD,fderiv_of_notMem_tsupport ℝ (fun h => hx (hs h))]
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=K) hzero]
  have hpoint (x : SpatialPoint) (_ : x ∈ K) : (partialD j η x)^8 ≤ L^8 := by
    simpa only [(show Even 8 by decide).pow_abs] using pow_le_pow_left₀ (abs_nonneg _) (hgrad x j) 8
  have hconst : IntegrableOn (fun _ : SpatialPoint => L^8) K := integrableOn_const hK.measure_ne_top
  apply (setIntegral_mono_on ((hg.pow 8).continuousOn.integrableOn_compact hK) hconst hK.measurableSet hpoint).trans
  rw [setIntegral_const,smul_eq_mul,hvol]

theorem nested_ball_second_forcing {E : Type*} [NormedAddCommGroup E] {f : SpatialPoint → E}
    (center : SpatialPoint) (r B C : ℝ) (S : Set SpatialPoint) (hS : S ⊆ closedBall center r)
    (hf : MemLp f 8 (volume.restrict (closedBall center r))) (hB : lpNorm f 8 (volume.restrict (closedBall center r)) ≤ B) :
    IntegrableOn (fun x => (C*(1+‖f x‖^2))^4) S ∧
      (∫ x in S, (C*(1+‖f x‖^2))^4) ≤ 8*C^4*(volume.real (closedBall (0:SpatialPoint) r)+B^8) := by
  have hfinite := (isCompact_closedBall center r).measure_ne_top (μ:=volume)
  have hfinS : volume S ≠ ⊤ := ne_top_of_le_ne_top hfinite (measure_mono hS)
  let : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hfinS
  obtain ⟨hi,hh⟩ := second_forcing_fourth_budget C (Measure.restrict_mono_set (μ:=volume) hS) hf hB
  refine ⟨hi,hh.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity))⟩
  rw [Measure.real,Measure.restrict_apply_univ]
  change volume.real S ≤ volume.real (closedBall 0 r)
  apply (measureReal_mono hS hfinite).trans_eq
  exact congrArg ENNReal.toReal (Measure.addHaar_closedBall_center volume center r)

end JSPPenrose.FixedProfileJet
