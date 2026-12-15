import JSPPenrose.BrayExampleStrip
import JSPPenrose.IntrinsicVolume

/-! In a longitude-height strip the area density of a coordinate sphere
is constant, equal to the square of its Schwarzschild areal radius. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.FixedProfileJet.ExhaustionData.SchwarzExample
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal RealInnerProductSpace
local notation "V" => SpatialPoint
local notation "W" => EuclideanSpace ℝ (Fin 2)
local notation "I₃" => 𝓡∂ 3
local notation "δ" => mvfderiv (I:=𝓡∂ 3)


open Archimedes
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
    [IsManifold (𝓡∂ 3) ∞ X] [T2Space X]

namespace Base
variable (B : Base X) {r : ℝ}

theorem round_density (hr : 1 < |r|) {t : W} (ht : t ∈ strip) :
    B.d.parametricAreaDensity (B.roundPatch r) t = (1+|r|⁻¹)^4 * r^2 := by
  let E := EuclideanSpace.basisFun (Fin 2) ℝ
  let L := (fderiv ℝ Archimedes.chart t).toLinearMap
  let a := (1+|r|⁻¹)^4 * r^2
  have hg : B.d.parametricMetricGram (B.roundPatch r) t =
      a • Matrix.gram ℝ (fun j => L (E j)) := by
    ext i j
    rw [Matrix.smul_apply,Matrix.gram_apply]
    exact B.round_inner hr ht (E i) (E j)
  have hL : L.normDet = 1 := chart_jacobian ht
  rw [SmoothInitialData.parametricAreaDensity,hg,Matrix.det_smul,Fintype.card_fin,
    ← L.normDet_sq_eq_det_gram E,hL,one_pow,RCLike.ofReal_one,mul_one,Real.sqrt_sq]
  exact show 0 ≤ a from by unfold a; positivity

theorem round_patch_area (hr : 1 < |r|) {T : Set W} (hm : MeasurableSet T) (ht : T ⊆ strip) :
    B.d.surfaceAreaMeasure (B.roundPatch r '' T) =
      ENNReal.ofReal ((1+|r|⁻¹)^4 * r^2) * volume T := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let : SecondCountableTopology X := B.e.secondCountableTopology
  let : PolishSpace strip := strip_open.polishSpace
  have hs : ContMDiffOn 𝓘(ℝ,W) I₃ 1 (B.roundPatch r) strip :=
    fun _ h => (B.round_patch_smooth hr h).contMDiffWithinAt
  have hc : Continuous (fun p : strip => B.roundPatch r p.val) :=
    continuousOn_iff_continuous_domRestrict.mp hs.continuousOn
  have he := hc.measurableEmbedding (B.round_patch_injective hr).injective
  rw [B.d.parametric_surface_area _ strip strip_open hs
    (fun _ h => B.round_immersion hr h) he hm ht, ← setLIntegral_const]
  apply setLIntegral_congr_fun hm
  intro t h
  exact congrArg ENNReal.ofReal (B.round_density hr (ht h))

end Base

end JSPPenrose.FixedProfileJet.ExhaustionData.SchwarzExample
