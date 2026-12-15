import JSPPenrose.NormalizeConformal

/-! Exact identification of the conformal pairing with the cutoff energy flux. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Normalization
open SmoothFlow Develop ContinuousLinearMap Twist Mean RestCorrection
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 2100000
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


open Twist.FlatTest
variable [T2Space X]
attribute [local instance] normalMeasurable normalBorel

variable {V : SpatialVectorField X} {x₀ : X}
local notation "δ" => mvfderiv (I := 𝓡∂ 3)

variable {f g : X → ℝ} {a : E → ℝ}
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

omit [T2Space X] in
lemma density_from_pairing (hz : z ∈ e.chart.target)
    (h : ∀ w, d.metric.inner (𝐶.chart.symm z) (V (𝐶.chart.symm z))
      (𝐶.inverseDifferential z w) = ⟪v,w⟫) :
    density e d V z = raiseDensity e d z v := by
  have he : (𝑔 z).inverse (euclidean E v) = 𝐶.vectorInCoordinates V z := by
    apply (form_inverse 𝐶 d hz).inverse_apply_eq.mpr
    ext w
    rw [form_at,𝐶.inverseDifferential_vectorInCoordinates _ hz,h]
    rfl
  rw [density,raiseDensity,smul_apply,comp_apply,he]

omit [T2Space X] in
lemma coulomb_force (hz : 3 < ‖z‖) :
    D coulomb z = - euclidean E (Mean.force 1 z) := by
  have h := Mean.model_gradient 1 hz
  rw [show Mean.model 1 = fun z => 1 - 1 * coulomb z from rfl,
    (((coulomb_diff hz).const_mul 1).const_sub 1).fderiv,one_smul] at h
  rw [(coulomb_diff hz).fderiv,← h,neg_neg]

omit [T2Space X] in
lemma conformal_density (R : Potentials d) (h : Scalar e f coulomb) :
    density e d (conformal R f) =ᶠ[𝓕] energy e R := by
  filter_upwards [far_target e,h.infinity,h.derivative,
    tendsto_norm_cocompact_atTop.eventually_gt_atTop (3:ℝ)] with z hz hv hg hl
  have he : 𝐶.vectorInCoordinates (conformal R f) z =
      coulomb z • 𝐶.vectorInCoordinates (electric R) z -
      R.u (e.chart.symm z) • 𝐶.vectorInCoordinates (d.gradient f) z := by
    apply 𝐶.inverseDifferential_injective hz
    rw [map_sub,map_smul,map_smul,𝐶.inverseDifferential_vectorInCoordinates _ hz,
      𝐶.inverseDifferential_vectorInCoordinates _ hz,𝐶.inverseDifferential_vectorInCoordinates _ hz]
    change f (e.chart.symm z) • electric R (e.chart.symm z) - R.u (e.chart.symm z) • d.gradient f (e.chart.symm z) = _
    rw [show f (e.chart.symm z) = _ from hv]
    rfl
  have hh : (𝑔 z).inverse (euclidean E (Mean.force 1 z)) =
      - 𝐶.vectorInCoordinates (d.gradient f) z := by
    apply (form_inverse 𝐶 d hz).inverse_apply_eq.mpr
    ext w
    rw [map_neg,neg_apply,form_at,𝐶.inverseDifferential_vectorInCoordinates _ hz,
      d.gradient_pairing,hg,coulomb_force hl,neg_apply,neg_neg]
  rw [density,he,energy,energyField,raiseDensity,rawFlux,smul_apply,comp_apply,
    map_smul,map_smul,hh,smul_neg,smul_neg,smul_sub,smul_comm _ (coulomb z),
    sub_eq_add_neg,add_comm]
  rfl

variable [ConnectedSpace X]
theorem conformal_limit (B : Twist.End e d) (H : Equations R)
    (h : Scalar e f coulomb) (hi : Integrable (conformalPair R f) d.volume) :
    Tendsto (flux (energy e R)) atTop (𝓝 (∫ x, conformalPair R f x ∂d.volume)) := by
  rw [← div_conformal H h.smooth] at hi ⊢
  exact divergence_limit B (conformal_regular R h.smooth) (conformal_zero h R) hi
    (conformal_density R h)

end Robinson.Normalization

end JSPPenrose.FixedProfileJet.ExhaustionData
