import JSPPenrose.NormalizeProfiles
import JSPPenrose.EndJetPhysicalLimit
import JSPPenrose.EndDualEnergy
import JSPPenrose.EndDensityRate
import JSPPenrose.EndCoordinateFlux
import JSPPenrose.ConeFormInverse

/-! Conversion from the Euclidean profile to the inverse physical metric times its volume density. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Normalization
open SmoothFlow Develop ContinuousLinearMap Twist Mean RestCorrection
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 150000

local notation "E" => SpatialPoint
local notation "P" => ℝ × SpatialPoint
local notation "D" => fderiv ℝ
local notation "𝓕" => cocompact SpatialPoint
variable {x y z p v : E} {L t r c : ℝ}


open AsymptoticEnd EndJet SmoothInitialData Asymptotics
variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {e : AsymptoticEnd X}
  {R : Potentials d}
local notation "𝐶" => e.toSmoothCoordinateChart
local notation "𝑢" => R.u ∘ e.chart.symm
local notation "𝑌" => e.toSmoothCoordinateChart.vectorInCoordinates R.Y
local notation "ρ" => e.toSmoothCoordinateChart.volumeDensity d
local notation "𝑔" => form e.toSmoothCoordinateChart d
local notation "𝑘" => tensorForm e.toSmoothCoordinateChart d


def raiseDensity (e : AsymptoticEnd X) (d : SmoothInitialData X) (z : E) : Develop.Lin E :=
  e.toSmoothCoordinateChart.volumeDensity d z • ((form e.toSmoothCoordinateChart d z).inverse.comp (euclidean E))

lemma raised (hd : e.HasRequiredDecay d) :
    Tendsto (raiseDensity e d) 𝓕 (𝓝 (ContinuousLinearMap.id ℝ E)) := by
  have hi : Tendsto (fun z => (𝑔 z).inverse) 𝓕 (𝓝 (euclidean E).inverse) :=
    (inverse_euclidean.contDiffAt_map_inverse (n := ∞)).continuousAt.tendsto.comp
      (form_regular hd).1
  have he : (euclidean E).inverse.comp (euclidean E) = ContinuousLinearMap.id ℝ E := by
    ext1 v
    exact (show (euclidean E).IsInvertible from inverse_euclidean).inverse_apply_eq.mpr rfl
  have hc : Continuous (fun a : Develop.Dual E →L[ℝ] E => a.comp (euclidean E)) :=
    continuous_id.clm_comp continuous_const
  have hh := (density_rates hd).limit.smul ((hc.tendsto _).comp hi)
  simp only [Function.comp_def] at hh
  rw [he,one_smul] at hh
  exact hh

lemma raise_regular (hy : z ∈ e.chart.target) : ContDiffAt ℝ ∞ (raiseDensity e d) z := by
  have hi := ((form_inverse 𝐶 d hy).contDiffAt_map_inverse (n := ∞)).comp z (form_smooth 𝐶 d hy)
  exact (𝐶.volumeDensity_contDiffAt d hy).smul (hi.clm_comp contDiffAt_const)

def momentum (e : AsymptoticEnd X) (R : Potentials d) (p z : E) :=
  raiseDensity e d z (momentumField p (e.toSmoothCoordinateChart.vectorInCoordinates R.Y) z)

lemma stress_continuous (p : E) {V : E → E} (hv : ContinuousAt V z) :
    ContinuousAt (momentumField p V) z := by
  have hb := (Mean.force_smooth 1).continuous.continuousAt (x := z)
  have hp : ContinuousAt (fun _ : E => p) z := continuousAt_const
  have hvp : ContinuousAt (fun y => ⟪p,V y⟫) z := hp.inner hv
  have hbp : ContinuousAt (fun y => ⟪Mean.force 1 y,p⟫) z := hb.inner hp
  have hbv : ContinuousAt (fun y => ⟪Mean.force 1 y,V y⟫) z := hb.inner hv
  exact ((hvp.smul hb).add (hbv.smul hp)).sub (hbp.smul hv)

theorem momentum_flux (hd : e.HasRequiredDecay d) (h : Falloff 𝑌 v) (p : E) :
    Tendsto (flux (momentum e R p)) atTop (𝓝 (4 * Real.pi * ⟪p,v⟫)) := by
  apply (momentum_profile p h.limit).flux (raised hd)
  · exact (far_target e).mono fun _ hz => (raise_regular hz).continuousAt
  exact (far_target e).mono fun _ hz => stress_continuous p (pair_smooth R hz).snd.continuousAt

end Robinson.Normalization

end JSPPenrose.FixedProfileJet.ExhaustionData
