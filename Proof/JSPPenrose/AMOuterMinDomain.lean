import JSPPenrose.AMOuterMinGradient
import JSPPenrose.AMOuterMinDamping

/-! A single normalized coordinate neighborhood for every minimizing cut. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

namespace Minimum
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    {D : SmoothInitialData M} {c : SmoothCoordinateChart M} {E T S K : Set M} {p : M}
    {u v f g F a b η ψ : M → ℝ} {α β ν m δ ε L C B : ℝ}
attribute [local instance] minMeasurable minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
open JSPPenrose.AMOuter SmoothInitialData

open Chart

structure Domain (D : SmoothInitialData M) (K : Set M) (c : SmoothCoordinateChart M)
    (x : SpatialPoint) (r : ℝ) : Prop where
  compact : IsCompact K
  inside : K ⊆ (𝓡∂ 3).interior M
  pos : 0 < r
  norm : c.metricInCoordinates D x = 1
  chart : closedBall x r ⊆ c.chart.target
  core : ∀ y ∈ closedBall x r, c.chart.symm y ∈ interior K
  diag : ∀ y ∈ closedBall x r, ∀ i : SpatialIndex, c.metricInCoordinates D y i i ≤ 2

structure Sample (D : SmoothInitialData M) (K : Set M) (c : SmoothCoordinateChart M)
    (x : SpatialPoint) (r A : ℝ) (E : Set M) (ε : ℝ) (n : ℕ) where
  a : M → ℝ
  u : M → ℝ
  δ : ℝ
  ν : ℝ
  m : ℝ
  z : ℝ
  α : ℝ
  approx : Approximation D E K a u δ ν m z α (n:ℝ) ε n
  bounded : BoundedOn D (c.chart.symm '' closedBall x r) A u m
  damped : Damped c (coreData D approx.unit δ) (closedBall x r) n ε

def Samples (D : SmoothInitialData M) (K : Set M) (c : SmoothCoordinateChart M)
    (x : SpatialPoint) (r A e : ℝ) : Prop :=
  ∀ E, Optimal D E → ∀ ε : ℝ, 0 < ε → ε ≤ e → ∀ n : ℕ,
    Nonempty (Sample D K c x r A E ε n)

variable [SigmaCompactSpace M] {x : SpatialPoint} {r : ℝ}

theorem Domain.samples (h : Domain D K c x r) (hw : Window D S K ψ C) :
    ∃ A > (0:ℝ), ∃ e > (0:ℝ), Samples D K c x r A e := by
  have ht := (isCompact_closedBall x r).image_of_continuousOn
    (c.chart.continuousOn_symm.mono h.chart)
  obtain ⟨A,hA,e,he,H⟩ := hw.gradient ht (image_subset_iff.mpr h.core)
  refine ⟨A,hA,e,he,?_⟩
  intro E hE ε hε hε' n
  obtain ⟨a,ha,herr⟩ := hE.approx hw.compact (show 0 < ε/8 by positivity)
  obtain ⟨d,hd,hg⟩ := H a ha
  obtain ⟨b,hb,hj⟩ := coordinate_damping (baseData D ha) (isCompact_closedBall x r)
    h.chart hε n
  let δ := min ε (min b d)
  have hδ : 0 < δ := by unfold δ; positivity
  have hm : δ ≤ ε ∧ δ ≤ b ∧ δ ≤ d := by simp only [← le_min_iff]; exact le_rfl
  obtain ⟨u,ν,m,z,α,hap⟩ := hw.approximation hE hε (n:ℝ) n ha herr hδ hm.1
  exact ⟨⟨a,u,δ,ν,m,z,α,hap,hg _ _ _ _ _ _ _ _ _ _ hε' hm.2.2 hap,hj δ ⟨hδ.le,hm.2.1⟩⟩⟩

theorem domain_at (D : SmoothInitialData M) (hp : (𝓡∂ 3).IsInteriorPoint p) :
    ∃ (K : Set M) (c : SmoothCoordinateChart M) (x : SpatialPoint) (r : ℝ),
      c.chart.symm x = p ∧ Domain D K c x r ∧ ∃ A > (0:ℝ), ∃ e > (0:ℝ),
        Samples D K c x r A e := by
  obtain ⟨S,K,ψ,C,hw,hpK⟩ := exists_window D hp
  obtain ⟨c,x,hx,he,hn⟩ := chart_at_point D hp
  have hh : ∀ᶠ y in 𝓝 x, y ∈ c.chart.target ∧ c.chart.symm y ∈ interior K ∧
      ∀ i : SpatialIndex, c.metricInCoordinates D y i i ≤ 2 := by
    filter_upwards [c.chart.open_target.mem_nhds hx,(c.chart.continuousAt_symm hx).eventually
      (isOpen_interior.mem_nhds (show c.chart.symm x ∈ interior K by rwa [he])),
      diagonal hx hn] with y hy ha hb using ⟨hy,ha,hb⟩
  obtain ⟨r,hr,hhr⟩ := nhds_basis_closedBall.mem_iff.mp hh
  have hd : Domain D K c x r :=
    ⟨hw.compactCore,hw.inside,hr,hn,fun _ h => (hhr h).1,fun _ h => (hhr h).2.1,
      fun _ h => (hhr h).2.2⟩
  exact ⟨K,c,x,r,he,hd,hd.samples hw⟩

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
