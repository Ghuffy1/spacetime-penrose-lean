import JSPPenrose.BrayHalfChopScalar
import JSPPenrose.BrayHalfCoreIntegral

/-! Uniform smallness for annuli beyond a fixed compact set. -/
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

local instance BrayHalfSmallTailMeas : MeasurableSpace M := borel M
local instance BrayHalfSmallTailBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}
open FixedProfileJet.Exterior
local notation "E₃" => 𝓘(ℝ, SpatialPoint)
variable {x y z : SpatialPoint} {i j k : Fin 3}

open JSPPenrose.BrayHalf.Shell
variable {F G : SpatialPoint → ℝ} {m C ε t ρ E q u l : ℝ} {D : SmoothInitialData M}


variable [T2Space M]

structure SmallTail (D : SmoothInitialData M) (c : SmoothCoordinateChart M) (a ε : ℝ) : Prop where
  positive : 0 < a
  comparison : ∀ x : SpatialPoint, a < ‖x‖ → ∀ D' : SmoothInitialData M,
    ‖c.metricInCoordinates D' x-1‖ ≤ ‖c.metricInCoordinates D x-1‖ → ComparableAt D' c x
  curvature_bound : ∀ x : SpatialPoint, a < ‖x‖ →
    curvature (c.metricInCoordinates D) x ≤ 1/‖x‖^2
  mass : (∫ p in chartOuterTail c a, D.scalarCurvature p ∂D.volume) ≤ ε

theorem scalar_tail_limit (hi : Integrable D.scalarCurvature D.volume)
    (c : SmoothCoordinateChart M) :
    Tendsto (fun a => ∫ p in chartOuterTail c a, D.scalarCurvature p ∂D.volume) atTop (𝓝 0) := by
  let F := fun a => (chartOuterTail c a).indicator D.scalarCurvature
  have hm : ∀ᶠ a in atTop, AEStronglyMeasurable (F a) D.volume :=
    Eventually.of_forall fun a => hi.1.indicator (tail_open c a).measurableSet
  have hb : ∀ᶠ a in atTop, ∀ᵐ p ∂D.volume, ‖F a p‖ ≤ ‖D.scalarCurvature p‖ :=
    Eventually.of_forall fun a => Eventually.of_forall fun p => by
      by_cases hp : p ∈ chartOuterTail c a <;> simp [F,hp]
  have hl : ∀ᵐ p ∂D.volume, Tendsto (fun a => F a p) atTop (𝓝 ((fun _ : M => (0:ℝ)) p)) := by
    refine Eventually.of_forall fun p => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ‖c.chart p‖] with a ha
    have hn : p ∉ chartOuterTail c a := fun h => ha.not_ge (le_of_lt h.2)
    exact (indicator_of_notMem hn _).symm
  have h := tendsto_integral_filter_of_dominated_convergence _ hm hb hi.norm hl
  simp only [F,integral_indicator (tail_open c _).measurableSet,integral_zero] at h
  exact h

theorem eventually_smallTail (h : EndField (c.metricInCoordinates D) q E)
    (hi : Integrable D.scalarCurvature D.volume) (he : 0 < ε) :
    ∀ᶠ a : ℝ in atTop, SmallTail D c a ε := by
  obtain ⟨δ,hδ,hd⟩ := comparable_threshold (M:=M)
  obtain ⟨l,hl⟩ := eventually_atTop.1 (h.near_flat zero_lt_one le_rfl hδ)
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop l,
    (scalar_tail_limit hi c).eventually (gt_mem_nhds he)] with a ha hla hh
  have hk (x : SpatialPoint) (hx : a < ‖x‖) := hl ‖x‖ (hla.trans hx.le) x (by simp)
  exact ⟨ha,fun x hx D' ht => hd D' c x (ht.trans (hk x hx).1),
    fun x hx => (le_abs_self _).trans (hk x hx).2,hh.le⟩

theorem SmallTail.base (h : SmallTail D c a ε) (hx : a < ‖x‖) :
    ComparableAt D c x := h.comparison _ hx D le_rfl

theorem SmallTail.cost (h : SmallTail D c a ε) (hr : a < r*4)
    (hx : x ∈ side r) : curvature (c.metricInCoordinates D) x ≤ 1/r^2 := by
  have hl : 0 < r := by linarith only [h.positive,hr]
  have hx' := hx.1
  exact (h.curvature_bound _ (hr.trans hx.1)).trans
    (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ hl.le (by linarith : r ≤ ‖x‖) _))

theorem SmallTail.mass_le (h : SmallTail D c a ε) (hp : ∀ p, 0 < D.scalarCurvature p)
    (hi : Integrable D.scalarCurvature D.volume) (hu : U ⊆ chartOuterTail c a) :
    (∫ p in U, D.scalarCurvature p ∂D.volume) ≤ ε :=
  (setIntegral_mono_set hi.integrableOn (Eventually.of_forall fun x => (hp x).le)
    (Eventually.of_forall hu)).trans h.mass

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
