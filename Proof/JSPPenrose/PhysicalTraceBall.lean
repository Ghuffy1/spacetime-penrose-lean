import JSPPenrose.TraceBallContacts
import JSPPenrose.PhysicalTraceContact

/-! Pairing convergent contact points with their trace values inside a fixed coordinate ball. -/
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

open CompactFlatHessian IntrinsicFixedProfileSecondMap


open Bornology Exterior

variable {P} {e : SmoothCoordinateChart M} {x : ℕ → SpatialPoint}

variable (T : TraceFamily data) {s k : ℝ} {Ω : Set M}
  {c : SmoothCoordinateChart M} {φ : SpatialPoint → ℝ} {y : SpatialPoint}


theorem TraceFamily.ball_bound (hs : |s| = 1) (hΩ : IsOpen Ω)
    (hzero : ∀ i, ∀ p ∈ frontier Ω, T.u s i p = 0)
    (h : c.chart.symm y ∈ relaxedLevel (T.u s) Ω k)
    {r : ℝ} (hr : 0 < r) (hc : closedBall y r ⊆ c.chart.target)
    (hφ : ∀ z ∈ closedBall y r, ContDiffAt ℝ 2 φ z)
    (hv : ∀ z ∈ closedBall y r, grad φ z ≠ 0) (hz : φ y = 0)
    (hsmall : ∀ z ∈ closedBall y r, φ z ≤ 1/2)
    (hsep : ∀ z ∈ sphere y r, c.chart.symm z ∈ relaxedLevel (T.u s) Ω k → φ z < 0)
    {b : ℝ} (hkb : k < b) (hb : b < 0) :
    ∃ z ∈ closedBall y r, chartExpansion data c s φ z ≤ b := by
  obtain ⟨m,j,x,hj,H⟩ := ball_contacts hΩ (T.continuous s) hzero h hr hc
    (fun z h => (hφ z h).continuousAt.continuousWithinAt) hz hsmall hsep hkb hb
  obtain ⟨C,hC,hB⟩ := T.bounded hs
  let v := fun i => T.u s (j i) (c.chart.symm (x i))
  have he (i : ℕ) : (x i,v i) ∈ closedBall y r ×ˢ Icc (-C) b :=
    ⟨(H i).1,(abs_le.mp (hB _ _)).1,(H i).2.1.le⟩
  obtain ⟨⟨z,u⟩,⟨hZ,_,hb'⟩,a,ha,hl⟩ := ((isCompact_closedBall y r).prod isCompact_Icc).tendsto_subseq he
  have hZ' (i : ℕ) := (H (a i)).1
  refine ⟨z,hZ,le_trans ?_ hb'⟩
  exact T.contact_bound (j:=j ∘ a) (x:=x ∘ a) hs (hc hZ) (fun i => hc (hZ' i))
    (hφ z hZ) (hv z hZ) (fun i => hφ _ (hZ' i)) (fun i => hv _ (hZ' i))
    (ramp_smooth k m) (ramp_mono k m) (fun i => (H (a i)).2.2)
    (hj.comp ha.tendsto_atTop) hl.fst_nhds hl.snd_nhds

end JSPPenrose.FixedProfileJet.ExhaustionData
