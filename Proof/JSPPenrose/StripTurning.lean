import JSPPenrose.TubeUniformStrip

/-! Reflection about time minus one and its differential on a collar chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior RestCorrection
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
variable {M : Type*} [TopologicalSpace M] 
    {S : Type*} [TopologicalSpace S] 
    {p : M} {x : ℝ × S}
local notation "𝓟₃" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (𝓡 2)

def turn (x : ℝ × S) : ℝ × S := (-2 - x.1,x.2)

theorem turn_continuous : Continuous (turn : ℝ × S → ℝ × S) :=
  (continuous_const.sub continuous_fst).prodMk continuous_snd

theorem turn_smooth [ChartedSpace SurfacePoint S] : ContMDiff 𝓟₃ 𝓟₃ ∞ (turn : ℝ × S → ℝ × S) :=
  (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd

omit [TopologicalSpace S] in
theorem turn_turn (x : ℝ × S) : turn (turn x) = x := by
  simp [turn]

omit [TopologicalSpace S] in
theorem turn_fixed (hx : x.1 = -1) : turn x = x := by
  refine Prod.ext ?_ rfl
  simp only [turn,hx]
  norm_num

variable (e : OpenPartialHomeomorph M (ℝ × S))
def stripTurn (p : M) := e.symm (turn (e p))

theorem stripTurn_fixed (hp : p ∈ e.source) (ht : (e p).1 = -1) :
    stripTurn e p = p := by
  rw [stripTurn,turn_fixed ht,e.left_inv hp]

theorem stripTurn_time (ht : turn (e p) ∈ e.target) :
    e (stripTurn e p) = turn (e p) := e.right_inv ht

theorem stripTurn_twice (hp : p ∈ e.source) (ht : turn (e p) ∈ e.target) :
    stripTurn e (stripTurn e p) = p := by
  rw [stripTurn,stripTurn_time e ht,turn_turn,e.left_inv hp]

theorem stripTurn_continuous (hp : p ∈ e.source) (ht : turn (e p) ∈ e.target) :
    ContinuousAt (stripTurn e) p :=
  (e.continuousAt_symm ht).comp (f:=turn ∘ e)
    (turn_continuous.continuousAt.comp (f:=e) (e.continuousAt hp))

variable [ChartedSpace (EuclideanHalfSpace 3) M] [ChartedSpace SurfacePoint S]

theorem stripTurn_smooth [IsManifold (𝓡 2) ∞ S]
    (he : ContMDiffOn (𝓡∂ 3) 𝓟₃ ∞ e e.source)
    (hi : ContMDiffOn 𝓟₃ (𝓡∂ 3) ∞ e.symm e.target)
    (hp : p ∈ e.source) (ht : turn (e p) ∈ e.target) :
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ (stripTurn e) p :=
  (hi.contMDiffAt (e.open_target.mem_nhds ht)).comp p
    (turn_smooth.contMDiffAt.comp p (he.contMDiffAt (e.open_source.mem_nhds hp)))

variable [IsManifold (𝓡∂ 3) ∞ M]

def FlipAgreement (data : SmoothInitialData M) (f : M → M) (p : M) : Prop :=
  data.secondFundamentalForm p = 0 ∧
    ∀ v w : SpatialTangent p, data.metric.inner (f p)
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) f p v) (mfderiv (𝓡∂ 3) (𝓡∂ 3) f p w) =
        data.metric.inner p v w

end JSPPenrose.FixedProfileJet.ExhaustionData
