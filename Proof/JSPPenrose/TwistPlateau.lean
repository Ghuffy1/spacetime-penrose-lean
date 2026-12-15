import JSPPenrose.TwistBand

/-! Large radial cutoff ranges cover arbitrary compact subsets and stay away from the null region. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

variable [T2Space X]
local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩

open scoped Develop.Instances
open AsymptoticEnd
variable {e : AsymptoticEnd X} {L : ℝ} {y : SpatialPoint} {p : X}

def insideRadius (e : AsymptoticEnd X) (L : ℝ) : Set X :=
  {x | x ∈ e.chart.source → ‖e.chart x‖ < L}

structure Plateau (e : AsymptoticEnd X) (R : Potentials d) (L : ℝ) : Prop where
  far : e.radius < L
  core : ∀ x ∉ e.chart.source, insideRadius e L ∈ 𝓝 x
  low : ∀ x, R.N x ≤ 1/2 → x ∈ insideRadius e L

theorem within_large (e : AsymptoticEnd X) (hd : e.HasRequiredDecay d)
    {K : Set X} (hc : IsCompact K) : ∀ᶠ L in atTop, K ⊆ insideRadius e L := by
  obtain ⟨r,_,h⟩ := e.coordinate_radius_bounded_on_compact d hd hc
  filter_upwards [eventually_gt_atTop r] with L hL
  exact fun y hy hs => (h y ⟨hy,hs⟩).trans_lt hL

theorem plateau_large (e : AsymptoticEnd X) (hd : e.HasRequiredDecay d)
    (hn : Tendsto R.N (cocompact X) (𝓝 1)) : ∀ᶠ L in atTop, Plateau e R L := by
  let : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨K,hK,h⟩ := mem_cocompact.mp (hn.eventually_const_lt (show (1:ℝ)/2 < 1 by norm_num))
  obtain ⟨B,hB,hi,_⟩ := exists_compact_between e.compactSet_isCompact isOpen_univ (subset_univ _)
  filter_upwards [eventually_gt_atTop e.radius,within_large e hd hB,within_large e hd hK]
    with L hL hb hk
  refine ⟨hL,?_,?_⟩
  · intro x hx
    rw [e.chart_source,notMem_compl_iff] at hx
    exact mem_of_superset (mem_interior_iff_mem_nhds.mp (hi hx)) hb
  intro x hx
  exact hk (Classical.byContradiction fun h' => (show 1/2 < R.N x from h h').not_ge hx)

namespace Plateau
variable (A : Plateau e R L)
include A

omit [T2Space X] in
lemma inc {r : ℝ} (hr : L ≤ r) : Plateau e R r := by
  have hs : insideRadius e L ⊆ insideRadius e r := fun y hy hh => (hy hh).trans_le hr
  exact ⟨A.far.trans_le hr,fun x hx => mem_of_superset (A.core x hx) hs,
    fun x hx => hs (A.low _ hx)⟩

omit [T2Space X] in
lemma positive : 0 < L := e.radius_pos.trans A.far

omit [T2Space X] in
lemma near (hx : x ∈ insideRadius e L) : insideRadius e L ∈ 𝓝 x := by
  by_cases hs : x ∈ e.chart.source
  · have hc := (e.chart.continuousAt hs).norm
    filter_upwards [hc.eventually (gt_mem_nhds (hx hs))] with y hy
    exact fun _ => hy
  exact A.core _ hs

end Plateau
end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
