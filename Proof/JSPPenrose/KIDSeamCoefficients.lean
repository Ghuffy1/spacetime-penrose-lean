import JSPPenrose.KIDSeamEquation

/-! The curvature and lapse coefficients along a smooth extension of the normal. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.KIDSeam
open SmoothFlow Twist Moments RestCorrection EmbeddedSurface SmoothInitialData FiberBundle
open scoped RealInnerProductSpace
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 120000

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {surface : EmbeddedSurface M S} {data : SmoothInitialData M} {x : M} {f : M → ℝ}
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

open SchwarzschildGraph ContinuousLinearMap
variable {Y : EmbeddedSurface M S} {d : SmoothInitialData M} {ν : Y.UnitNormalField d}
  {p : S} {R : Potentials d} {σ : S → Bool} {m : ℝ}
  (H : Equations R) (L : Patch.SignedSurface Y R ν.value σ m)
local notation "𝑦" => Y.map p
local notation "𝑛" => ν.value p
local notation "𝑠" => Patch.sign (σ p)
local notation "𝑔" => d.metric.inner (Y.map p)
local notation "𝑘" => d.secondFundamentalForm (Y.map p)
local notation "𝑫" => d.connection R.Y (Y.map p)
local notation "𝑢" => R.u (Y.map p)
local notation "𝑉" => ν.mixedTensorVector p
local notation "𝑣" => Y.differential p (ν.mixedTensorVector p)
local notation "𝒟" => mvfderiv (I := 𝓡 2)
local notation "𝑈" => R.u ∘ Y.map
local notation "S∞" => ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞

variable {N : SpatialVectorField M}

lemma curvature_smooth (d : SmoothInitialData M) (Y : EmbeddedSurface M S) (hN : Regular N) :
    S∞ (Y.meanCurvature d N) := by
  have ha : C∞ (d.vectorDivergence N) := fun x => d.vectorDivergence_smoothAt (hN x)
  have hb : Regular (fun x => d.connection N x (N x)) :=
    fun x => d.connection_apply_smooth (hN x) (hN x)
  rw [show Y.meanCurvature d N = (d.vectorDivergence N - pair d N (fun x => d.connection N x (N x))) ∘
    Y.map from funext fun p => Y.meanCurvature_eq d N p]
  exact (ha.sub (pair_reg d hN hb)).comp Y.smoothEmbedding.contMDiff

omit [T2Space M] in
lemma normal_regular_part (d : SmoothInitialData M) (hN : Regular N)
    {b : M → ℝ} (hb : C∞ b) :
    C∞ (fun x => normal_part d x (N x) (b x)) := by
  have hj : C∞ (fun x => d.momentumCovector x (N x)) :=
    fun x => d.momentumCovector_smoothAt (hN x)
  have hd : C∞ (fun x => d.secondFundamentalDerivative x (N x) (N x) (N x)) :=
    fun x => d.secondFundamentalDerivative_smoothAt (hN x) (hN x) (hN x)
  have hk := reg_tensor d hN hN
  exact (((((MetricTest.regular_ricci d hN hN).add ((tau_reg d).mul hk)).add
    (contMDiff_const.mul (reg_tensor d hN (raised_regular d hN)))).sub
    (contMDiff_const.mul (hk.pow 2))).add (hb.mul hj)).sub (hb.mul hd)

lemma potential_reg (d : SmoothInitialData M) (Y : EmbeddedSurface M S) (hN : Regular N)
    (b : ℝ) :
    S∞ (fun p => potential d (Y.map p) (N (Y.map p)) b (Y.meanCurvature d N p)) := by
  have hn : C∞ (d.intrinsicTensorNormSq d.secondFundamentalForm) :=
    fun _ => d.intrinsicTensorNormSq_smoothAt d.tensor_smooth.contMDiffAt
  have hg : Regular (d.gradient (tau d)) := fun x => d.gradient_smooth (tau_reg d x)
  have ht : C∞ (fun x => δ (tau d) x (N x)) := by
    simp_rw [← d.gradient_pairing]
    exact pair_reg d hg hN
  have hh := (d.intrinsicEnergyDensity_smooth.add hn).sub
    ((contMDiff_const (c:=b)).mul ht)
  have hv := normal_regular_part d hN (contMDiff_const (c:=b))
  exact ((hh.sub hv).comp Y.smoothEmbedding.contMDiff).add
    (((curvature_smooth d Y hN).mul contMDiff_const).mul
      ((reg_tensor d hN hN).comp Y.smoothEmbedding.contMDiff))

end Robinson.KIDSeam
end JSPPenrose.FixedProfileJet.ExhaustionData
