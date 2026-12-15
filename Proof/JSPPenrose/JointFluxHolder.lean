module

public import JSPPenrose.JointFluxLinearization
public import JSPPenrose.FiniteJetHolder
public import JSPPenrose.FiniteJetCalculus
public import JSPPenrose.CoordinateWeakHessian
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! Smooth joint coefficients inherit the actual scalar's first-jet Holder modulus. -/

@[expose] public section

namespace JSPPenrose.VectorWeakChain

noncomputable section

open Filter Metric Set TopologicalSpace
open scoped ContDiff Topology NNReal
open FiniteJetCalculus

def firstJetGradient (jet : Jet 1) : SpatialPoint :=
  WithLp.toLp 2 (fun direction => jet.2 (fun _ => direction))

theorem firstJetGradient_contDiff : ContDiff ℝ ∞ firstJetGradient := by
  apply (contDiff_piLp 2).mpr
  intro direction
  exact (contDiff_apply ℝ (fun _ : Word 1 => ℝ) (fun _ => direction)).comp contDiff_snd

@[simp] theorem firstJetGradient_jetOf (scalar : SpatialPoint → ℝ) (point : SpatialPoint) :
    firstJetGradient (jetOf 1 scalar point) = gradient scalar point := by
  ext direction
  change wordPartial 1 (fun _ => direction) scalar point = gradient scalar point direction
  rw [wordPartial_one]
  simpa only [EllipticPdes.Sobolev.partialD, partialDerivative, spatialDirection] using
    (gradient_coordinate_apply scalar point direction).symm

private def jointCoefficientFormula
    (flux : SpatialPoint × SpatialPoint → SpatialPoint)
    (source : SpatialPoint × (ℝ × SpatialPoint) → ℝ) (jet : Jet 1) :
    (SpatialPoint →L[ℝ] SpatialPoint) × (SpatialIndex → SpatialPoint) :=
  let point := jet.1.1
  let slope := firstJetGradient jet
  let derivative := fderiv ℝ flux (point, slope)
  (derivative.comp (ContinuousLinearMap.inr ℝ SpatialPoint SpatialPoint),
    fun direction => -(derivative (spatialDirection direction, 0) +
      source (point, (jet.1.2, slope)) • spatialDirection direction))

private theorem jointCoefficientFormula_smooth
    (region : Opens SpatialPoint)
    (flux : SpatialPoint × SpatialPoint → SpatialPoint)
    (source : SpatialPoint × (ℝ × SpatialPoint) → ℝ)
    (hflux : ContDiffOn ℝ ∞ flux (region ×ˢ (univ : Set SpatialPoint)))
    (hsource : ContDiffOn ℝ ∞ source (region ×ˢ (univ : Set (ℝ × SpatialPoint)))) :
    ContDiffOn ℝ ∞ (jointCoefficientFormula flux source) (jetDomain 1 region) := by
  intro jet hjet
  have hpoint : jet.1.1 ∈ region := hjet
  have hposition : ContDiffAt ℝ ∞ (fun value : Jet 1 => value.1.1) jet :=
    contDiffAt_fst.fst
  have hvalue : ContDiffAt ℝ ∞ (fun value : Jet 1 => value.1.2) jet :=
    contDiffAt_fst.snd
  have hpair := hposition.prodMk firstJetGradient_contDiff.contDiffAt
  have hfluxAt := hflux.contDiffAt (x := (jet.1.1, firstJetGradient jet))
    ((region.isOpen.prod isOpen_univ).mem_nhds ⟨hpoint, mem_univ _⟩)
  have hderivative := (hfluxAt.fderiv_right (m := ∞) (by simp)).comp jet hpair
  have hsourceAt := (hsource.contDiffAt (x := (jet.1.1, (jet.1.2, firstJetGradient jet)))
    ((region.isOpen.prod isOpen_univ).mem_nhds ⟨hpoint, mem_univ _⟩)).comp jet
      (hposition.prodMk (hvalue.prodMk firstJetGradient_contDiff.contDiffAt))
  have hprincipal := hderivative.clm_comp (contDiffAt_const
    (c := ContinuousLinearMap.inr ℝ SpatialPoint SpatialPoint))
  have hforcing : ∀ direction : SpatialIndex, ContDiffAt ℝ ∞
      (fun value : Jet 1 => -((fderiv ℝ flux (value.1.1, firstJetGradient value))
        (spatialDirection direction, 0) +
          source (value.1.1, (value.1.2, firstJetGradient value)) • spatialDirection direction)) jet :=
    fun direction => ((hderivative.clm_apply contDiffAt_const).add
      (hsourceAt.smul_const (spatialDirection direction))).neg
  exact (hprincipal.prodMk (contDiffAt_pi.mpr hforcing)).contDiffWithinAt

theorem exists_joint_flux_holder
    (center : SpatialPoint) (outerRadius : ℝ) (houter : 0 < outerRadius)
    (region : Opens SpatialPoint) (hcenter : center ∈ region)
    (scalar : SpatialPoint → ℝ) (hscalar : ContDiffOn ℝ 1 scalar region)
    (gradientConstant exponent : ℝ≥0) (hexponent : 0 < exponent) (hexponentOne : exponent ≤ 1)
    (hgradient : HolderOnWith gradientConstant exponent (gradient scalar) region)
    (flux : SpatialPoint × SpatialPoint → SpatialPoint)
    (source : SpatialPoint × (ℝ × SpatialPoint) → ℝ)
    (hflux : ContDiffOn ℝ ∞ flux (region ×ˢ (univ : Set SpatialPoint)))
    (hsource : ContDiffOn ℝ ∞ source (region ×ˢ (univ : Set (ℝ × SpatialPoint)))) :
    ∃ radius > (0 : ℝ), radius < outerRadius ∧ closedBall center radius ⊆ region ∧
      ∃ constant : ℝ≥0,
        HolderOnWith constant exponent (jointFluxPrincipal flux scalar) (closedBall center radius) ∧
        ∀ direction : SpatialIndex, HolderOnWith constant exponent
          (fun point => -(jointFluxSpatial flux scalar direction point +
            source (point, (scalar point, gradient scalar point)) • spatialDirection direction))
          (closedBall center radius) := by
  obtain ⟨radius, hradius, hsmall, hinside, constant, hholder⟩ :=
    exists_smooth_jet_composition_holder_closedBall 0 scalar center outerRadius houter
      region region.isOpen hcenter hscalar (fun _ => gradientConstant) exponent hexponent hexponentOne
      (fun word => by simpa only [wordPartial_zero] using hgradient)
      (jointCoefficientFormula flux source) (jointCoefficientFormula_smooth region flux source hflux hsource)
  refine ⟨radius, hradius, hsmall, hinside, constant, ?_, fun direction => ?_⟩
  · rw [← Real.toNNReal_coe (r := constant)]
    apply CompactFlatHessian.holderOnWith_of_real_distance_bound (constant : ℝ) constant.coe_nonneg exponent
    intro first hfirst second hsecond
    have hbound := hholder.dist_le hfirst hsecond
    dsimp only [Function.comp_apply] at hbound
    have hprojection :
        dist (jointCoefficientFormula flux source (jetOf 1 scalar first)).1
            (jointCoefficientFormula flux source (jetOf 1 scalar second)).1 ≤
          dist (jointCoefficientFormula flux source (jetOf 1 scalar first))
            (jointCoefficientFormula flux source (jetOf 1 scalar second)) := by
      rw [Prod.dist_eq]
      exact le_max_left _ _
    have hactual (point : SpatialPoint) :
        (jointCoefficientFormula flux source (jetOf 1 scalar point)).1 =
          jointFluxPrincipal flux scalar point := by
      change (fderiv ℝ flux (point, firstJetGradient (jetOf 1 scalar point))).comp
        (ContinuousLinearMap.inr ℝ SpatialPoint SpatialPoint) =
          (fderiv ℝ flux (point, gradient scalar point)).comp
            (ContinuousLinearMap.inr ℝ SpatialPoint SpatialPoint)
      rw [firstJetGradient_jetOf]
    rw [hactual first, hactual second] at hprojection
    exact hprojection.trans hbound
  · rw [← Real.toNNReal_coe (r := constant)]
    apply CompactFlatHessian.holderOnWith_of_real_distance_bound (constant : ℝ) constant.coe_nonneg exponent
    intro first hfirst second hsecond
    have hbound := hholder.dist_le hfirst hsecond
    dsimp only [Function.comp_apply] at hbound
    have hprojection := (dist_le_pi_dist
      (jointCoefficientFormula flux source (jetOf 1 scalar first)).2
      (jointCoefficientFormula flux source (jetOf 1 scalar second)).2 direction).trans
        (show dist (jointCoefficientFormula flux source (jetOf 1 scalar first)).2
            (jointCoefficientFormula flux source (jetOf 1 scalar second)).2 ≤
          dist (jointCoefficientFormula flux source (jetOf 1 scalar first))
            (jointCoefficientFormula flux source (jetOf 1 scalar second)) by
          rw [Prod.dist_eq]
          exact le_max_right _ _)
    have hactual (point : SpatialPoint) :
        (jointCoefficientFormula flux source (jetOf 1 scalar point)).2 direction =
          -(jointFluxSpatial flux scalar direction point +
            source (point, (scalar point, gradient scalar point)) • spatialDirection direction) := by
      change -((fderiv ℝ flux (point, firstJetGradient (jetOf 1 scalar point)))
        (spatialDirection direction, 0) +
          source (point, (scalar point, firstJetGradient (jetOf 1 scalar point))) •
            spatialDirection direction) =
        -((fderiv ℝ flux (point, gradient scalar point)) (spatialDirection direction, 0) +
          source (point, (scalar point, gradient scalar point)) • spatialDirection direction)
      rw [firstJetGradient_jetOf]
    rw [hactual first, hactual second] at hprojection
    exact hprojection.trans hbound

end

end JSPPenrose.VectorWeakChain
