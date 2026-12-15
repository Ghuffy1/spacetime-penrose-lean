import JSPPenrose.BrayHalfSeamEstimate
import JSPPenrose.BrayHalfUniformTrace
import JSPPenrose.SmoothRegionBoundary

/-! The positive exterior hypotheses in the coordinate and paired forms used by interpolation. -/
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

local instance BrayHalfCutExteriorMeas : MeasurableSpace M := borel M
local instance BrayHalfCutExteriorBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}
open FixedProfileJet.Exterior
local notation "E₃" => 𝓘(ℝ, SpatialPoint)
variable {x y z : SpatialPoint} {i j k : Fin 3}

open JSPPenrose.BrayHalf.Shell
variable {F G : SpatialPoint → ℝ} {m C ε t ρ E q u l : ℝ} {D : SmoothInitialData M}

variable {Ω H : Set M} {B k₀ : ℝ}

theorem Tail.avoids (h : Tail U c a) (hK : IsCompact K) :
    ∀ᶠ R in atTop, Disjoint K (chartOuterTail c R) := by
  let S := fun t => _root_.interior (chartOuterTail c t)ᶜ
  have hc : K ⊆ ⋃ t : ℝ, S t := by
    intro p _
    let r := max a ‖c.chart p‖
    have hp : p ∉ chartOuterTail c r := fun hx =>
      (not_lt_of_ge (le_max_right a ‖c.chart p‖)) hx.2
    exact mem_iUnion.mpr ⟨r+1,mem_interior_iff_mem_nhds.mpr
      (h.guard (le_max_left _ _) (by linarith : r < r+1) hp)⟩
  have hm : Monotone S :=
    fun _ _ hxy => interior_mono (compl_subset_compl.mpr (tail_mono c hxy))
  obtain ⟨r,hr⟩ := hK.elim_directed_cover S (fun _ => isOpen_interior) hc hm.directed_le
  filter_upwards [eventually_ge_atTop r] with R hR
  exact disjoint_left.mpr fun _ hp hx => (interior_subset (hr hp)) (tail_mono c hR hx)

theorem tail_exists (h : EndOfHalf Ω c) : ∃ a, Tail Ω c a := by
  obtain ⟨a,ha⟩ := h.tail
  obtain ⟨b,hb⟩ := h.proper
  obtain ⟨d,hd⟩ := h.target
  let R := max 1 (max a (max b d))
  have hp : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have h₁ : a ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : b ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₃ : d ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  exact ⟨R,hp,(tail_mono c h₁).trans ha,fun p hx =>
    (hb p hx).mono fun _ hy hz => hy (tail_mono c h₂ hz),
    fun _ hx => hd _ (h₃.trans_lt hx),h.compact⟩

theorem Tail.nonempty (h : Tail U c a) : U.Nonempty := by
  obtain ⟨x,hx⟩ := exists_norm_eq SpatialPoint (show 0 ≤ a+1 by linarith only [h.positive])
  exact ⟨_,h.inside (h.map_target (by linarith : a < ‖x‖))⟩

variable [T2Space M]

theorem exterior_field (h : PositiveExterior D Ω H c q E) :
    EndField (c.metricInCoordinates D) q E := by
  obtain ⟨a,ha⟩ := h.exterior.target
  exact ⟨h.rate,h.decay,⟨a,fun _ hx => c.metricInCoordinates_contDiffAt D (ha _ hx)⟩,
    c.metricInCoordinates_symmetric D,h.energy⟩

theorem outer_tail (h : PositiveExterior D Ω H c q E) (hg : OuterCut D Ω H k₀ g) :
    ∃ a, Tail (outside g) c a := by
  obtain ⟨r,he⟩ := tail_exists h.exterior
  obtain ⟨a,ha,hd⟩ := ((eventually_ge_atTop r).and (he.avoids h.window.1)).exists
  have h₀ := he.mono ha
  have ho : outside g ⊆ Ω := fun p hx => (hg.inside (show 0 ≤ g p from le_of_lt hx)).1
  refine ⟨a,h₀.positive,fun p hp => hg.far ⟨subset_closure (h₀.inside hp),?_⟩,
    h₀.proper,h₀.target,fun t => ?_⟩
  · exact fun hh => disjoint_left.mp hd hh hp
  exact (h₀.compact t).of_isClosed_subset (isClosed_closure.sdiff (tail_open c t))
    (sdiff_subset_sdiff (closure_mono ho) Subset.rfl)

theorem cut_frontier (hi : ∀ p : M, (I₃).IsInteriorPoint p) (hg : OuterCut D Ω H k₀ g) :
    frontier (outside g) = {x | g x = 0} := by
  ext p
  constructor
  · intro hp
    have hw : closure (outside g) ⊆ {x | 0 ≤ g x} :=
      closure_minimal (fun p hx => (show 0 ≤ g p from le_of_lt hx)) (isClosed_le continuous_const hg.smooth.continuous)
    exact le_antisymm (le_of_not_gt (fun hx => hp.2 ((outside_open hg.smooth).interior_eq.ge hx)))
      (hw hp.1)
  · intro hp
    rw [← frontier_compl]
    exact (local_sublevel_mem_closure_interior_and_frontier D (hi p) hp (hg.regular _ hp)
      (Eventually.of_forall fun y => ⟨hg.smooth y,by simp [outside]⟩)).2

theorem outer_lower (h : PositiveExterior D Ω H c q E) (hg : OuterCut D Ω H k₀ g)
    (hb : ∀ w, Datum Ω w → Disjoint (tsupport w) (obstacle D) → B ≤ scalarEnergy D w) :
    LowerCost D (outside g) B := by
  intro u v m hu hv hz
  rw [cut_frontier h.interior hg] at hz
  exact hg.pair_bound h.window.1 h.positive h.integrable hb hu hv hz

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
