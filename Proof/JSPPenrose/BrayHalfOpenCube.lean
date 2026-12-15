import JSPPenrose.BrayHalfAxisStrip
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

local instance BrayHalfOpenCubeMeas : MeasurableSpace M := borel M
local instance BrayHalfOpenCubeBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}
open FixedProfileJet.Exterior
local notation "E₃" => 𝓘(ℝ, SpatialPoint)
variable {x y z : SpatialPoint} {i j k : Fin 3}


def cube (c : SmoothCoordinateChart M) (T : ℝ) :=
  {p | p ∈ c.chart.source → ∀ i : Fin 3, |c.chart p i| < T}

def ballSide (c : SmoothCoordinateChart M) (T : ℝ) :=
  {p | p ∈ c.chart.source → ‖c.chart p‖ < T}

def slab (c : SmoothCoordinateChart M) (T : ℝ) (i : Fin 3) :=
  {p | p ∈ c.chart.source → |c.chart p i| < T}

theorem cube_eq (c : SmoothCoordinateChart M) (T : ℝ) :
    cube c T = slab c T 1 ∩ (slab c T 0 ∩ slab c T 2) := by
  ext p
  constructor
  · intro hp
    exact ⟨fun h => hp h 1,fun h => hp h 0,fun h => hp h 2⟩
  rintro ⟨h₁,h₀,h₂⟩ hp i
  fin_cases i
  · exact h₀ hp
  · exact h₁ hp
  exact h₂ hp

theorem slab_open (c : SmoothCoordinateChart M) (T : ℝ) (i : Fin 3)
    (ht : 6*r < T) (h : Axis.Flat data c r) (P : Portal c r) :
    IsOpen (slab c T i) := by
  rw [slab,← Axis.side P h ht]
  exact Wall.open_side _

theorem slab_bound (hp : p ∈ c.chart.source) (hh : p ∈ closure (slab c T i)) :
    |c.chart p i| ≤ T := by
  by_contra! h
  have hc : ContinuousAt (fun x => c.chart x i) p :=
    (Axis.normal i).continuous.continuousAt.comp (c.chart.continuousAt hp)
  obtain ⟨x,⟨hx,hh'⟩,ht⟩ := mem_closure_iff_nhds.mp hh _ (inter_mem
    (c.chart.open_source.mem_nhds hp) (hc.abs.eventually_const_lt h))
  exact (ht hx).not_ge (le_of_lt hh')

theorem cube_bound (ht : 0 < T) (h : ∀ i : Fin 3, |x i| ≤ T) : ‖x‖ ≤ 3*T := by
  have hs (i : Fin 3) : ‖x i‖^2 ≤ T^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact h i) 2
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  nlinarith only [hs 0,hs 1,hs 2,sq_nonneg T]

theorem compact_cube (ht : 0 < T)
    (hc : IsCompact (chartOuterTail c (3*T) ∪ chartOuterTail d R)ᶜ) :
    IsCompact (closure (slab c T 1 ∩ ballSide d R) ∩
      (closure (slab c T 0) ∩ closure (slab c T 2))) := by
  apply hc.of_isClosed_subset (isClosed_closure.inter (isClosed_closure.inter isClosed_closure))
  rintro p ⟨hp,hq,hr⟩ (h|h)
  · apply (show 3*T < ‖c.chart p‖ from h.2).not_ge
    apply cube_bound ht
    intro i
    fin_cases i
    · exact slab_bound h.1 hq
    · exact slab_bound h.1 (closure_mono inter_subset_left hp)
    exact slab_bound h.1 hr
  have hh : p ∈ closure (ballSide d R) := closure_mono inter_subset_right hp
  obtain ⟨x,hx,hx'⟩ := mem_closure_iff_nhds.mp hh _ ((tail_open d R).mem_nhds h)
  exact (show R < ‖d.chart x‖ from hx.2).not_ge (hx' hx.1).le

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
