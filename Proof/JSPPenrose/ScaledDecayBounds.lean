module

public import JSPPenrose.DerivativeDecay
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
Affine rescaling of differentiated decay on exterior balls. The affine
change of variables is invertible, so its derivative formula applies to
the total iterated derivative without global smoothness assumptions.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Metric Set
open scoped Topology ContDiff BigOperators

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem iteratedFDeriv_affine_rescale (function : SpatialPoint → F)
    (center : SpatialPoint) (scale : ℝ) (hscale : 0 < scale)
    (order : ℕ) (point : SpatialPoint) :
    iteratedFDeriv ℝ order (fun other => function (center + scale • other)) point =
      scale ^ order • iteratedFDeriv ℝ order function (center + scale • point) := by
  let dilation : SpatialPoint ≃L[ℝ] SpatialPoint :=
    (LinearEquiv.smulOfNeZero ℝ SpatialPoint scale hscale.ne').toContinuousLinearEquiv
  have hcomposition := dilation.iteratedFDerivWithin_comp_right
    (fun other => function (center + other)) uniqueDiffOn_univ
    (mem_univ (dilation point)) order
  simp only [preimage_univ, iteratedFDerivWithin_univ] at hcomposition
  change iteratedFDeriv ℝ order (fun other => function (center + scale • other)) point =
    (iteratedFDeriv ℝ order (fun other => function (center + other)) (scale • point)).compContinuousLinearMap
      (fun _ => (scale • ContinuousLinearMap.id ℝ SpatialPoint)) at hcomposition
  rw [hcomposition, iteratedFDeriv_comp_add_left]
  ext directions
  change iteratedFDeriv ℝ order function (center + scale • point)
      (fun index => scale • directions index) =
    scale ^ order • iteratedFDeriv ℝ order function (center + scale • point) directions
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (iteratedFDeriv ℝ order function (center + scale • point)).map_smul_univ
      (fun _ => scale) directions

theorem norm_affine_rescale_bounds (center point : SpatialPoint) (scale : ℝ)
    (hscale : 0 ≤ scale) (hcenter : ‖center‖ = 4 * scale)
    (hpoint : point ∈ closedBall (0 : SpatialPoint) 2) :
    2 * scale ≤ ‖center + scale • point‖ ∧
      ‖center + scale • point‖ ≤ 6 * scale := by
  have hpointNorm : ‖point‖ ≤ 2 := by
    simpa only [mem_closedBall, dist_zero_right] using hpoint
  have hscaledNorm : ‖scale • point‖ ≤ 2 * scale := by
    rw [norm_smul, Real.norm_of_nonneg hscale]
    nlinarith
  constructor
  · have htriangle := norm_sub_le (center + scale • point) (scale • point)
    simp only [add_sub_cancel_right] at htriangle
    rw [hcenter] at htriangle
    linarith
  · exact (norm_add_le _ _).trans (by rw [hcenter]; linarith)

theorem DerivativeDecay.exists_rescaled_bounds
    {function : SpatialPoint → F} {order : ℕ} {rate : ℝ}
    (hdecay : DerivativeDecay order rate function) (hrate : 0 ≤ rate) :
    ∃ constant > (0 : ℝ), ∃ radius > (0 : ℝ),
      ∀ (scale : ℝ), radius < scale →
      ∀ (center : SpatialPoint), ‖center‖ = 4 * scale →
      ∀ (point : SpatialPoint), point ∈ closedBall (0 : SpatialPoint) 2 →
      ∀ derivativeOrder ≤ order,
        ‖iteratedFDeriv ℝ derivativeOrder
          (fun other => function (center + scale • other)) point‖ ≤
          constant * scale ^ (-rate) := by
  obtain ⟨constant, hconstant, radius, hradius, hbound⟩ := hdecay
  refine ⟨constant, hconstant, radius, hradius, ?_⟩
  intro scale hscale center hcenter point hpoint derivativeOrder horder
  have hscalePositive : 0 < scale := hradius.trans hscale
  have hpointLower := (norm_affine_rescale_bounds center point scale
    hscalePositive.le hcenter hpoint).1
  have hpointScale : scale ≤ ‖center + scale • point‖ := by linarith
  have hpointTail : radius < ‖center + scale • point‖ := hscale.trans_le hpointScale
  have hpower : ‖center + scale • point‖ ^ (-(rate + derivativeOrder)) ≤
      scale ^ (-(rate + derivativeOrder)) :=
    Real.rpow_le_rpow_of_nonpos hscalePositive hpointScale
      (neg_nonpos.mpr (add_nonneg hrate (Nat.cast_nonneg _)))
  rw [iteratedFDeriv_affine_rescale function center scale hscalePositive,
    norm_smul, Real.norm_of_nonneg (pow_nonneg hscalePositive.le _)]
  calc
    scale ^ derivativeOrder *
        ‖iteratedFDeriv ℝ derivativeOrder function (center + scale • point)‖ ≤
      scale ^ derivativeOrder *
        (constant * ‖center + scale • point‖ ^ (-(rate + derivativeOrder))) :=
      mul_le_mul_of_nonneg_left (hbound derivativeOrder horder _ hpointTail)
        (pow_nonneg hscalePositive.le _)
    _ ≤ scale ^ derivativeOrder * (constant * scale ^ (-(rate + derivativeOrder))) := by
      gcongr
    _ = constant * scale ^ (-rate) := by
      rw [← Real.rpow_natCast scale derivativeOrder]
      calc
        _ = constant * (scale ^ (derivativeOrder : ℝ) * scale ^ (-(rate + derivativeOrder))) := by ring
        _ = constant * scale ^ ((derivativeOrder : ℝ) + -(rate + derivativeOrder)) := by
          rw [← Real.rpow_add hscalePositive]
        _ = _ := by congr 2; ring

theorem DerivativeDecay.exists_uniform_weighted_rescaled_bounds
    {function : SpatialPoint → F} {order : ℕ} {rate weight : ℝ}
    (hdecay : DerivativeDecay order rate function) (hrate : 0 ≤ rate)
    (hweight : weight ≤ rate) (smoothRadius : ℝ)
    (hsmooth : ∀ point : SpatialPoint, smoothRadius < ‖point‖ →
      ContDiffAt ℝ order function point) :
    ∃ constant > (0 : ℝ), ∃ radius ≥ (1 : ℝ),
      ∀ (scale : ℝ), radius < scale →
      ∀ (center : SpatialPoint), ‖center‖ = 4 * scale →
      ∀ (point : SpatialPoint), point ∈ closedBall (0 : SpatialPoint) 2 →
      ∀ derivativeOrder ≤ order,
        ‖iteratedFDeriv ℝ derivativeOrder
          (fun other => scale ^ weight • function (center + scale • other)) point‖ ≤ constant := by
  obtain ⟨constant, hconstant, decayRadius, _hdecayRadius, hbound⟩ :=
    hdecay.exists_rescaled_bounds hrate
  let radius := max 1 (max decayRadius smoothRadius)
  have hdecayLe : decayRadius ≤ radius := (le_max_left _ _).trans (le_max_right _ _)
  have hsmoothLe : smoothRadius ≤ radius := (le_max_right _ _).trans (le_max_right _ _)
  have hone : 1 ≤ radius := le_max_left _ _
  refine ⟨constant, hconstant, radius, hone, ?_⟩
  intro scale hscale center hcenter point hpoint derivativeOrder horder
  have hscaleOne : 1 ≤ scale := hone.trans hscale.le
  have hscalePositive : 0 < scale := zero_lt_one.trans_le hscaleOne
  have hpointLower := (norm_affine_rescale_bounds center point scale
    hscalePositive.le hcenter hpoint).1
  have hpointTail : smoothRadius < ‖center + scale • point‖ := by
    have hscaleSmooth := hsmoothLe.trans_lt hscale
    linarith
  have haffine : ContDiffAt ℝ derivativeOrder
      (fun other : SpatialPoint => center + scale • other) point :=
    contDiffAt_const.add ((scale • ContinuousLinearMap.id ℝ SpatialPoint).contDiff.contDiffAt)
  have hcomposition : ContDiffAt ℝ derivativeOrder
      (fun other => function (center + scale • other)) point :=
    ((hsmooth _ hpointTail).of_le (by exact_mod_cast horder)).comp point haffine
  rw [iteratedFDeriv_const_smul_apply' hcomposition, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg hscalePositive.le _)]
  calc
    scale ^ weight * ‖iteratedFDeriv ℝ derivativeOrder
        (fun other => function (center + scale • other)) point‖ ≤
      scale ^ weight * (constant * scale ^ (-rate)) :=
      mul_le_mul_of_nonneg_left
        (hbound scale (hdecayLe.trans_lt hscale) center hcenter point hpoint derivativeOrder horder)
        (Real.rpow_nonneg hscalePositive.le _)
    _ = constant * (scale ^ weight * scale ^ (-rate)) := by ring
    _ = constant * scale ^ (weight - rate) := by
      rw [← Real.rpow_add hscalePositive, sub_eq_add_neg]
    _ ≤ constant * 1 := by
      apply mul_le_mul_of_nonneg_left _ hconstant.le
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow_of_nonpos zero_lt_one hscaleOne (sub_nonpos.mpr hweight)
    _ = constant := mul_one _

end

end JSPPenrose
