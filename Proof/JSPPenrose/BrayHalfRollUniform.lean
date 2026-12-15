import JSPPenrose.BrayHalfRollPoint

/-! One scale applies to all points of the compact seam, all times in the
transition, and all test functions. -/
noncomputable section
namespace JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold TopologicalSpace
open scoped ContDiff Manifold Matrix.Norms.Elementwise
open OuterAtlas SheetDouble
open JSPPenrose.BrayHalf JSPPenrose.BrayHalf.Diffuse JSPPenrose.BrayHalf.Diffuse.Capacity
open JSPPenrose.BrayHalf.Transport

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {data : SmoothInitialData M} {U V W O K L : Set M} {p : M}
  {s t : Bool} {f g : M → ℝ}

local instance BrayHalfRollUniformMeas : MeasurableSpace M := borel M
local instance BrayHalfRollUniformBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)

namespace Smoothing
open _root_.JSPPenrose.FixedProfileJet.ExhaustionData.AMOuter
open _root_.JSPPenrose.FixedProfileJet.ExhaustionData.AMOuter.FoldBox
open JSPPenrose.BrayHalf.Rounding NormalCollarChart
open FixedProfileJet.Exterior

variable [T2Space M]
  {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {J : OpenPartialHomeomorph (ℝ × S) M} {D D₁ D₂ : SmoothInitialData M}
  {r a δ ε B E R q : ℝ} {φ : M → ℝ} {c : SmoothCoordinateChart M}
  {x y : SpatialPoint} {b z : S}

variable {s₀ τ : ℝ} {H : FoldBox D₁ g r J}

def Uniform (D : SmoothInitialData M) (H : FoldBox D₁ g r J) (φ : M → ℝ)
    (δ s : ℝ) : Prop :=
  ∀ u ∈ Icc (0:ℝ) 2 ×ˢ (univ : Set S), ∃ b : S, ∀ᶠ w in 𝓝 ((s,u) : Params S),
    location J w ∈ (H.localChart b).chart.source ∧ RegionCost D H φ δ b w

theorem uniform [CompactSpace S] (H : FoldBox D₁ g r J)
    (hD : ∀ p, 0 < D.scalarCurvature p)
    (hg : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ g) (hφ : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ φ)
    (hp : ∀ p, 0 < φ p) (hm : ∀ p, g p = 0 → D₁.levelMeanCurvature g p < 0)
    (hδ : 0 < δ) : ∀ᶠ s in 𝓝 (0:ℝ), Uniform D H φ δ s := by
  unfold Uniform
  apply IsCompact.eventually_forall_of_forall_eventually (isCompact_Icc.prod isCompact_univ)
  rintro ⟨τ,z⟩ hu
  have hc := point_cost H hD hg hφ hp hm hδ (show 0 ≤ τ from hu.1.1) z
  have hh := (location_limit H τ z).mono fun _ hy => hy.1
  exact ((hh.and hc).eventually_nhds).mono fun _ h => ⟨z,h⟩

def scaleBack (J : OpenPartialHomeomorph (ℝ × S) M) (g : M → ℝ) (s : ℝ)
    (q : M) : Params S := (s,g q / s,(J.symm q).2)

theorem scaleBack_apply (H : FoldBox D₁ g r J) (hs : 0 < s₀) (hp : p ∈ J.target) :
    location J (scaleBack J g s₀ p) = p := by
  change J (s₀ * (g p / s₀),(J.symm p).2) = p
  rw [mul_div_cancel₀ _ hs.ne',H.time_eq hp,Prod.mk.eta,J.right_inv hp]

theorem Uniform.inside (hu : Uniform D H φ δ s₀)
    (hg : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ g) (hs : 0 < s₀) (hr : 2*s₀ < r)
    (h : Retimed H D₂ s₀) (hp : p ∈ J.target) (h₁ : 0 ≤ g p) (h₂ : g p ≤ 2*s₀) :
    ∃ c : SmoothCoordinateChart M, p ∈ c.chart.source ∧
      ∀ᶠ q in 𝓝 p, q ∈ outside g → LocalCost D D₁ D₂ φ δ c q := by
  have hx : (g p/s₀,(J.symm p).2) ∈ Icc (0:ℝ) 2 ×ˢ (univ : Set S) :=
    ⟨⟨div_nonneg h₁ hs.le,(div_le_iff₀ hs).mpr h₂⟩,mem_univ _⟩
  obtain ⟨b,hb⟩ := hu _ hx
  have hc : ContinuousAt (scaleBack J g s₀) p :=
    continuousAt_const.prodMk ((hg.continuous.continuousAt.div_const s₀).prodMk
      (J.symm.continuousAt hp).snd)
  refine ⟨H.localChart b,?_,?_⟩
  · rw [← scaleBack_apply H hs hp]
    exact hb.self_of_nhds.1
  filter_upwards [hc.eventually hb,J.open_target.mem_nhds hp] with q hq hy
  intro hq'
  have hq₀ : 0 < g q := hq'
  have he := hq.2 hs (div_nonneg hq₀.le hs.le) hr D₂ h
  rw [scaleBack_apply H hs hy] at he
  exact he

end Smoothing
end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
