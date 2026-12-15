module

public import JSPPenrose.CoupledSpatialFluxSmooth
public import JSPPenrose.JointFluxLinearization
public import JSPPenrose.JointFluxHolder
public import Mathlib.Analysis.Normed.Operator.Prod

/-! The actual metric profile flux is C1 for C1 prescribed data. -/

@[expose] public section

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter Metric Set TopologicalSpace
open scoped ContDiff Topology RealInnerProductSpace Matrix.Norms.Elementwise
open FiniteJetCalculus VectorWeakChain

abbrev ProfileFluxState := SpatialPoint × (ℝ × SpatialPoint)

def profileUniversalFlux (scale : ℝ) (hscale : 0 < scale)
    (matrix : SpatialPoint → CovariantTensor) (density : SpatialPoint → ℝ)
    (state : ProfileFluxState) : SpatialPoint :=
  (density state.1 * rawCoordinateFluxWeight scale hscale (matrix state.1) state.2.1 state.2.2) •
    Elliptic.matrixCLM (matrix state.1) state.2.2

theorem profileUniversalFlux_contDiffOn (scale : ℝ) (hscale : 0 < scale)
    (matrix : SpatialPoint → CovariantTensor) (density : SpatialPoint → ℝ)
    (region : Set SpatialPoint) (hregion : IsOpen region)
    (hmatrix : ContDiffOn ℝ ∞ matrix region) (hdensity : ContDiffOn ℝ ∞ density region)
    (hpositive : ∀ point ∈ region, (matrix point).PosDef) :
    ContDiffOn ℝ ∞ (profileUniversalFlux scale hscale matrix density) (region ×ˢ univ) := by
  intro state hstate
  have hposition : ContDiffAt ℝ ∞ (Prod.fst : ProfileFluxState → SpatialPoint) state := contDiffAt_fst
  have hmatrixAt := ((hmatrix state.1 hstate.1).contDiffAt (hregion.mem_nhds hstate.1)).comp state hposition
  have hdensityAt := ((hdensity state.1 hstate.1).contDiffAt (hregion.mem_nhds hstate.1)).comp state hposition
  have hvalue : ContDiffAt ℝ ∞ (fun state : ProfileFluxState => state.2.1) state := contDiffAt_snd.fst
  have hslope : ContDiffAt ℝ ∞ (fun state : ProfileFluxState => state.2.2) state := contDiffAt_snd.snd
  have hnear : ∀ᶠ other : ProfileFluxState in 𝓝 state, other.1 ∈ region :=
    continuous_fst.continuousAt.preimage_mem_nhds (hregion.mem_nhds hstate.1)
  have hnonnegative : ∀ᶠ other : ProfileFluxState in 𝓝 state,
      0 ≤ inner ℝ other.2.2 (Elliptic.matrixCLM (matrix other.1) other.2.2) := by
    filter_upwards [hnear] with other hother
    rw [← positiveMatrixFrame_norm_sq (matrix other.1) (hpositive other.1 hother).posSemidef]
    positivity
  have hweight := rawCoordinateFluxWeight_contDiffAt scale hscale (fun state : ProfileFluxState => matrix state.1)
    (fun state => state.2.1) (fun state => state.2.2) hmatrixAt hvalue hslope hnonnegative
  let matrixMap : CovariantTensor →L[ℝ] SpatialPoint →L[ℝ] SpatialPoint :=
    (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.toContinuousLinearMap
  have haction : ContDiffAt ℝ ∞
      (fun state : ProfileFluxState => Elliptic.matrixCLM (matrix state.1) state.2.2) state :=
    (matrixMap.contDiff.contDiffAt.comp state hmatrixAt).clm_apply hslope
  exact ((hdensityAt.mul hweight).smul haction).contDiffWithinAt

def profilePrescribedLift (prescribed : SpatialPoint → ℝ) (pair : SpatialPoint × SpatialPoint) :
    ProfileFluxState := (pair.1, (prescribed pair.1, pair.2))

def profileFirstJetLift (jet : Jet 1) : (SpatialPoint × SpatialPoint) →L[ℝ] ProfileFluxState :=
  (ContinuousLinearMap.fst ℝ SpatialPoint SpatialPoint).prod
    (((InnerProductSpace.toDual ℝ SpatialPoint (firstJetGradient jet)).comp
      (ContinuousLinearMap.fst ℝ SpatialPoint SpatialPoint)).prod
        (ContinuousLinearMap.snd ℝ SpatialPoint SpatialPoint))

theorem profileFirstJetLift_contDiff : ContDiff ℝ ∞ profileFirstJetLift := by
  have hdual : ContDiff ℝ ∞ (fun jet : Jet 1 =>
      InnerProductSpace.toDual ℝ SpatialPoint (firstJetGradient jet)) :=
    (InnerProductSpace.toDual ℝ SpatialPoint).toContinuousLinearEquiv.contDiff.comp firstJetGradient_contDiff
  have hinner : ContDiff ℝ ∞ (fun jet : Jet 1 =>
      ((InnerProductSpace.toDual ℝ SpatialPoint (firstJetGradient jet)).comp
        (ContinuousLinearMap.fst ℝ SpatialPoint SpatialPoint)).prod
          (ContinuousLinearMap.snd ℝ SpatialPoint SpatialPoint)) :=
    (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := SpatialPoint × SpatialPoint)
      (F := ℝ) (G := SpatialPoint) ℝ).toContinuousLinearEquiv.contDiff.comp
        ((hdual.clm_comp contDiff_const).prodMk contDiff_const)
  exact (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := SpatialPoint × SpatialPoint)
    (F := SpatialPoint) (G := ℝ × SpatialPoint) ℝ).toContinuousLinearEquiv.contDiff.comp
      (contDiff_const.prodMk hinner)

theorem profilePrescribedLift_hasFDerivAt (prescribed : SpatialPoint → ℝ)
    {pair : SpatialPoint × SpatialPoint} (hprescribed : DifferentiableAt ℝ prescribed pair.1) :
    HasFDerivAt (profilePrescribedLift prescribed)
      (profileFirstJetLift (jetOf 1 prescribed pair.1)) pair := by
  have hdual : InnerProductSpace.toDual ℝ SpatialPoint (gradient prescribed pair.1) =
      fderiv ℝ prescribed pair.1 := by
    ext vector
    exact inner_gradient_left (f := prescribed) (x := pair.1) (y := vector)
  change HasFDerivAt (fun x : SpatialPoint × SpatialPoint => (x.1,(prescribed x.1,x.2))) _ pair
  simpa only [Function.comp_apply, profileFirstJetLift, firstJetGradient_jetOf, hdual] using
    (hasFDerivAt_fst (𝕜 := ℝ) (p := pair)).prodMk
      ((hprescribed.hasFDerivAt.comp pair (hasFDerivAt_fst (𝕜 := ℝ) (p := pair))).prodMk
        (hasFDerivAt_snd (𝕜 := ℝ) (p := pair)))

theorem metricProfileFlux_eq_profileUniversalFlux (scale : ℝ) (hscale : 0 < scale)
    (matrix : SpatialPoint → CovariantTensor) (density prescribed : SpatialPoint → ℝ)
    {pair : SpatialPoint × SpatialPoint} (hpositive : (matrix pair.1).PosDef) :
    metricProfileFlux scale hscale (fun point => positiveMatrixFrame (matrix point))
      density prescribed pair.1 pair.2 =
        profileUniversalFlux scale hscale matrix density (profilePrescribedLift prescribed pair) := by
  exact frame_raw_flux scale hscale (matrix pair.1) hpositive (density pair.1) (prescribed pair.1) pair.2

theorem metricProfileFlux_contDiffOn_one (scale : ℝ) (hscale : 0 < scale)
    (matrix : SpatialPoint → CovariantTensor) (density prescribed : SpatialPoint → ℝ)
    (region : Set SpatialPoint) (hregion : IsOpen region)
    (hmatrix : ContDiffOn ℝ ∞ matrix region) (hdensity : ContDiffOn ℝ ∞ density region)
    (hprescribed : ContDiffOn ℝ 1 prescribed region)
    (hpositive : ∀ point ∈ region, (matrix point).PosDef) :
    ContDiffOn ℝ 1 (fun pair : SpatialPoint × SpatialPoint =>
      metricProfileFlux scale hscale (fun point => positiveMatrixFrame (matrix point))
        density prescribed pair.1 pair.2) (region ×ˢ univ) := by
  have huniversal := profileUniversalFlux_contDiffOn scale hscale matrix density region hregion hmatrix hdensity hpositive
  have hlift : ContDiffOn ℝ 1 (profilePrescribedLift prescribed) (region ×ˢ (univ : Set SpatialPoint)) :=
    contDiffOn_fst.prodMk ((hprescribed.comp contDiffOn_fst
      (show MapsTo Prod.fst (region ×ˢ (univ : Set SpatialPoint)) region from fun _ h => h.1)).prodMk contDiffOn_snd)
  exact ((huniversal.of_le (by simp)).comp hlift (fun pair hpair => ⟨hpair.1, mem_univ _⟩)).congr
    (fun pair hpair => metricProfileFlux_eq_profileUniversalFlux scale hscale matrix density prescribed
      (hpositive pair.1 hpair.1))

theorem fderiv_metricProfileFlux (scale : ℝ) (hscale : 0 < scale)
    (matrix : SpatialPoint → CovariantTensor) (density prescribed : SpatialPoint → ℝ)
    (region : Set SpatialPoint) (hregion : IsOpen region)
    (hmatrix : ContDiffOn ℝ ∞ matrix region) (hdensity : ContDiffOn ℝ ∞ density region)
    (hprescribed : ContDiffOn ℝ 1 prescribed region)
    (hpositive : ∀ point ∈ region, (matrix point).PosDef)
    {pair : SpatialPoint × SpatialPoint} (hpair : pair.1 ∈ region) :
    fderiv ℝ (fun pair : SpatialPoint × SpatialPoint =>
      metricProfileFlux scale hscale (fun point => positiveMatrixFrame (matrix point))
        density prescribed pair.1 pair.2) pair =
      (fderiv ℝ (profileUniversalFlux scale hscale matrix density) (profilePrescribedLift prescribed pair)).comp
        (profileFirstJetLift (jetOf 1 prescribed pair.1)) := by
  have hnear : ∀ᶠ other : SpatialPoint × SpatialPoint in 𝓝 pair, other.1 ∈ region :=
    continuous_fst.continuousAt.preimage_mem_nhds (hregion.mem_nhds hpair)
  have hequal : (fun pair : SpatialPoint × SpatialPoint =>
      metricProfileFlux scale hscale (fun point => positiveMatrixFrame (matrix point)) density prescribed pair.1 pair.2)
      =ᶠ[𝓝 pair] profileUniversalFlux scale hscale matrix density ∘ profilePrescribedLift prescribed := by
    filter_upwards [hnear] with other hother
    exact metricProfileFlux_eq_profileUniversalFlux scale hscale matrix density prescribed (hpositive other.1 hother)
  rw [hequal.fderiv_eq]
  have huniversal : DifferentiableAt ℝ (profileUniversalFlux scale hscale matrix density)
      (profilePrescribedLift prescribed pair) :=
    ((profileUniversalFlux_contDiffOn scale hscale matrix density region hregion hmatrix hdensity
      hpositive).contDiffAt ((hregion.prod isOpen_univ).mem_nhds ⟨hpair, mem_univ _⟩)).differentiableAt (by simp)
  have hlift := profilePrescribedLift_hasFDerivAt prescribed
    ((hprescribed.contDiffAt (hregion.mem_nhds hpair)).differentiableAt one_ne_zero)
  exact (huniversal.hasFDerivAt.comp pair hlift).fderiv

end

end JSPPenrose.CoupledWarp
