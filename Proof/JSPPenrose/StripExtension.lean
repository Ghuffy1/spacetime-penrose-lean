import JSPPenrose.LabeledSheetStrip

/-! Local transfer from either part of a disjoint union of strip charts. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior RestCorrection
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S]
    {p : M} {x : ℝ × S}
local notation "𝓟₃" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (𝓡 2)

variable {U F V K O U' V' F' : Set M} {C κ d : ℝ}
    {altered : SmoothInitialData M} {r : ℝ} {e : OpenPartialHomeomorph M (ℝ × S)}

variable (L : SheetStrip data altered U F V C κ S)

variable {Y X : Type*} [TopologicalSpace Y] [ChartedSpace SurfacePoint Y]
    [TopologicalSpace X] [ChartedSpace SurfacePoint X]

variable {D D' : Set S}
    {P : StripPiece data altered U F V C κ S D}
    {Q : StripPiece data altered U' F' V' C κ S D'}
    {E : OpenPartialHomeomorph M (ℝ × S)}

theorem FlipAgreement.germ {f g : M → M} (h : FlipAgreement data f p)
    (he : g =ᶠ[𝓝 p] f) : FlipAgreement data g p := by
  refine ⟨h.1,fun v w => ?_⟩
  have hr := he.mfderiv_eq (I:=𝓡∂ 3) (I':=𝓡∂ 3)
  have hv := congrArg (fun d => (d v : SpatialPoint)) hr
  have hw := congrArg (fun d => (d w : SpatialPoint)) hr
  let B : M → SpatialPoint → SpatialPoint → ℝ := fun z a b => data.metric.inner z a b
  exact (congr (congr (congrArg B he.self_of_nhds) hv) hw).trans (h.2 v w)

structure StripExtension (P : StripPiece data altered U F V C κ S D)
    (E : OpenPartialHomeomorph M (ℝ × S)) : Prop where
  forward : EqOn E P.e P.e.source
  backward : EqOn E.symm P.e.symm P.e.target

namespace StripExtension
variable (h : StripExtension P E)
include h

theorem direct (hp : p ∈ P.e.source) : (E : M → ℝ × S) =ᶠ[𝓝 p] P.e :=
  h.forward.eventuallyEq_of_mem (P.e.open_source.mem_nhds hp)

theorem inverse (hx : x ∈ P.e.target) : (E.symm : ℝ × S → M) =ᶠ[𝓝 x] P.e.symm :=
  h.backward.eventuallyEq_of_mem (P.e.open_target.mem_nhds hx)

theorem smooth (hp : p ∈ P.e.source) : ContMDiffAt (𝓡∂ 3) 𝓟₃ ∞ E p :=
  (P.forward.contMDiffAt (P.e.open_source.mem_nhds hp)).congr_of_eventuallyEq (h.direct hp)

theorem smooth_back (hx : x ∈ P.e.target) : ContMDiffAt 𝓟₃ (𝓡∂ 3) ∞ E.symm x :=
  (P.backward.contMDiffAt (P.e.open_target.mem_nhds hx)).congr_of_eventuallyEq (h.inverse hx)

theorem agreement (hp : p ∈ P.e.source) (ht : (E p).1 = -1) :
    ∀ᶠ q in 𝓝 p, FlipAgreement altered (stripTurn E) q := by
  rw [h.forward hp] at ht
  have hx : turn (P.e p) ∈ P.e.target := by rw [turn_fixed ht]; exact P.e.map_source hp
  have ht' : ContinuousAt (turn ∘ P.e) p :=
    turn_continuous.continuousAt.comp (f:=P.e) (P.e.continuousAt hp)
  have hg : stripTurn E =ᶠ[𝓝 p] stripTurn P.e := by
    filter_upwards [h.direct hp,ht'.eventually (h.inverse hx)] with q hu hv
    rw [stripTurn,hu]
    exact hv
  filter_upwards [P.agreement _ hp ht,eventually_eventually_nhds.mpr hg] with q hq he
  exact hq.germ he

theorem attached (hz : x.2 ∈ D) (hx : x.1 ∈ Icc (-1:ℝ) 0) (v : ℝ × SurfacePoint) :
    P.γ x.2 v.2 ≤ C ^ 2 * stripNorm altered E.symm x v ^ 2 := by
  rw [stripNorm_local (h.inverse (P.attached_box hz hx))]
  exact P.attached _ hz hx v

theorem original (hz : x.2 ∈ D) (hx : x.1 ∈ Ioc (0:ℝ) P.d) (v : ℝ × SurfacePoint) :
    stripNorm data E.symm x v ^ 2 ≤ κ^2 * v.1^2 + P.γ x.2 v.2 ∧
    κ^2 * v.1^2 + P.γ x.2 v.2 ≤ C ^ 2 * stripNorm altered E.symm x v ^ 2 := by
  simp only [stripNorm_local (h.inverse (P.outer_box hz hx))]
  exact P.original _ hz hx v

end StripExtension

end JSPPenrose.FixedProfileJet.ExhaustionData
