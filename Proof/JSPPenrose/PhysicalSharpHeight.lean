import JSPPenrose.ExteriorHeightSharp
import JSPPenrose.PhysicalSecondMetric

/-! Exact differentiated inverse-radius decay of the second field and physical logarithmic height on each limiting end. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison
variable [T2Space M]
variable (P : ExhaustionData data)

open CompactFlatHessian IntrinsicFixedProfileSecondMap PreparedHolderProblem


open Bornology Exterior

variable {P} {e : SmoothCoordinateChart M} {u : ℕ → P.Solution} {x : ℕ → SpatialPoint}


theorem LocalLimit.end_sharp_height (G : P.LocalLimit)
    (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty) (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M)))
    (hrate : 1/2 < P.rate) {s : ℝ} (hs : 1/2 < s)
    (hg : TensorDecay 3 s (fun x => e.metricInCoordinates data x - 1)) :
    DerivativeDecay 2 1 (G.Z ∘ e.chart.symm) ∧
      DerivativeDecay 2 1 (P.hChart e G.F G.Z) := by
  let z := G.Z ∘ e.chart.symm
  let t := P.hChart e G.F G.Z
  let U := P.endFields e G.F G.Z
  have hdom := (P.end_conditions e he).1
  have hz : ∀ᶠ y in cocompact SpatialPoint, ContDiffAt ℝ 2 z y :=
    hdom.mono fun y hy => (G.smooth_chart hp e hy).2.of_le (by simp)
  have ht : ∀ᶠ y in cocompact SpatialPoint, ContDiffAt ℝ 2 t y :=
    hdom.mono fun y hy => (G.smooth_height_chart hp e hy).of_le (by simp)
  have heq : t =ᶠ[cocompact SpatialPoint] (Exterior.ht P.n P.positive ∘ U.state) :=
    hdom.mono fun _ hy => P.height_identification e G.F G.Z hy
      ((G.regular.1 _).mdifferentiableAt one_ne_zero)
  have h₁ := G.regular_end hp he hrate (by norm_num : (0:ℝ)<1/2) (by norm_num) hrate
  have h₂ := (G.state_second hp he hrate hs hg (by norm_num : (0:ℝ)<1/2) (by norm_num) hrate).2
  obtain ⟨hd₁,hd₂⟩ := h₁.height_correction h₂ heq
  obtain ⟨A,hA,r,_,ha⟩ := G.inverse_decay hp he hrate
  obtain ⟨T,hT,u,_,ht'⟩ := G.height_inverse hp he hrate
  obtain ⟨B,hB,hb⟩ := G.systemVector_rate hp he hrate
  obtain ⟨C,hC,hc⟩ := G.end_third_rate hp he hrate hs hg
  have hv : ∀ᶠ y in cocompact SpatialPoint, ∀ i, |partialD i z y| ≤ B/‖y‖^2 :=
    hb.mono fun _ h i => h (i,none)
  have hw := hc.mono fun _ h => h.1
  exact ⟨scalar_second hA hB hC (hz.and (((tendsto_norm_cocompact_atTop.eventually_gt_atTop r).mono
    fun y hy => ha y hy).and (hv.and hw))),
    second_transfer hT hB hC ht hz ((tendsto_norm_cocompact_atTop.eventually_gt_atTop u).mono
      fun y hy => ht' y hy) hv hw hd₁ hd₂⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
