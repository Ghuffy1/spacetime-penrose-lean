import JSPPenrose.SupportBarrier

/-! Maximum principle on closed sets satisfying the signed support inequality, and preservation under unions. -/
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


open CompactFlatHessian IntrinsicFixedProfileSecondMap


open Exterior
variable {c : SmoothCoordinateChart M} {f : M → ℝ} {y : SpatialPoint}
  {s k : ℝ} {Ω D : Set M} {p : M}

variable {E K : Set M} {φ : SpatialPoint → ℝ}

variable {b a : ℝ}

theorem ExpansionBarrier.avoids (B : ExpansionBarrier data s b) (he : IsClosed E)
    (h : ExpansionBound data s b E)
    (hs : ∀ z ∈ sphere B.x B.r, B.c.chart.symm z ∈ E → B.φ z ≤ a)
    {w : SpatialPoint} (hw : w ∈ closedBall B.x B.r) (hE : B.c.chart.symm w ∈ E) :
    B.φ w ≤ a := by
  by_contra! hw'
  let S := closedBall B.x B.r ∩ B.c.chart.symm ⁻¹' E
  have hc : IsCompact S := (isCompact_closedBall _ _).of_isClosed_subset
    ((B.c.chart.continuousOn_symm.mono B.inside).preimage_isClosed_of_isClosed
      isClosed_closedBall he) inter_subset_left
  have hφ : ContinuousOn B.φ S :=
    fun z hz => (B.smooth z hz.1).continuousAt.continuousWithinAt
  obtain ⟨z,hz,hm⟩ := hc.exists_isMaxOn ⟨w,hw,hE⟩ hφ
  have hball : z ∈ ball B.x B.r := by
    have hno : z ∉ sphere B.x B.r := fun h =>
      hw'.not_ge ((hm (show w ∈ S from ⟨hw,hE⟩)).trans (hs z h hz.2))
    exact mem_ball.mpr ((mem_closedBall.mp hz.1).lt_of_ne (mt mem_sphere.mpr hno))
  have htest := h B.c z (B.inside hz.1) hz.2 (fun y => B.φ y - B.φ z)
    ((B.smooth z hz.1).sub contDiffAt_const)
    (by
      have heq : grad (fun y => B.φ y - B.φ z) z = grad B.φ z := by
        funext i
        unfold grad partialD
        rw [fderiv_sub_const]
      exact heq.trans_ne (B.regular z hz.1))
    (sub_self _) (by
      filter_upwards [isOpen_ball.mem_nhds hball] with p hp hE'
      exact sub_nonpos.mpr (hm (show p ∈ S from ⟨ball_subset_closedBall hp,hE'⟩)))
  rw [chartExpansion_shift] at htest
  exact (B.lower z hz.1).not_ge htest

theorem ExpansionBound.mono_level (h : ExpansionBound data s k D) (hle : k ≤ b) :
    ExpansionBound data s b D :=
  fun c _ hy hp _ hf hv hz hsup => (h c _ hy hp _ hf hv hz hsup).trans hle

theorem ExpansionBound.union (h : ExpansionBound data s k D) (h' : ExpansionBound data s k E) :
    ExpansionBound data s k (D ∪ E) := by
  intro c y hy hp φ hφ hv hz hsup
  rcases hp with hp | hp
  · exact h c y hy hp φ hφ hv hz (hsup.mono fun _ hu ha => hu (.inl ha))
  · exact h' c y hy hp φ hφ hv hz (hsup.mono fun _ hu ha => hu (.inr ha))

end JSPPenrose.FixedProfileJet.ExhaustionData
