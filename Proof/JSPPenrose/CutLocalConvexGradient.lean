import JSPPenrose.CompactLocalFamilyLipschitz
import JSPPenrose.CapillaryChartPrescriptionBound
import JSPPenrose.PreparedCutC1Extension

/-! Uniform control of chart increments from the physical gradient on the
cut itself. The chord in the original comparison chart need not stay in
the cut. Near each face we use small convex subsets of its own end chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace JSPPenrose.ChartComparison
open Set Filter Manifold Metric FixedProfileJet OuterAtlas
open scoped ContDiff Manifold Topology NNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

def LocallyConvexInCharts (D : Set M) : Prop :=
  ∀ (e : SmoothCoordinateChart M) (p : M), p ∈ e.chart.source → p ∈ D →
    ∃ a : SmoothCoordinateChart M, p ∈ a.chart.source ∧ ∃ C : Set SpatialPoint,
      IsClosed C ∧ Convex ℝ C ∧ ∀ᶠ y in 𝓝 p, y ∈ D ↔ a.chart y ∈ C

theorem prepared_cut_locally_convex (c b : SmoothCoordinateChart M) (R T : ℝ)
    (disj : Disjoint c.chart.source b.chart.source)
    (core : (c.chart.source ∪ b.chart.source)ᶜ ⊆ interior (twoEndTruncation c b R T)) :
    LocallyConvexInCharts (twoEndTruncation c b R T) := by
  intro e p he hp
  by_cases hc : p ∈ c.chart.source
  · refine ⟨c,hc,closedBall 0 R,isClosed_closedBall,convex_closedBall _ _,?_⟩
    filter_upwards [c.chart.open_source.mem_nhds hc] with y hy
    have no := Set.disjoint_left.mp disj hy
    change ¬((y ∈ c.chart.source ∧ R < ‖c.chart y‖) ∨ (y ∈ b.chart.source ∧ T < ‖b.chart y‖)) ↔ _
    simp [hy,no,mem_closedBall]
  by_cases hb : p ∈ b.chart.source
  · refine ⟨b,hb,closedBall 0 T,isClosed_closedBall,convex_closedBall _ _,?_⟩
    filter_upwards [b.chart.open_source.mem_nhds hb] with y hy
    have no := Set.disjoint_left.mp disj.symm hy
    change ¬((y ∈ c.chart.source ∧ R < ‖c.chart y‖) ∨ (y ∈ b.chart.source ∧ T < ‖b.chart y‖)) ↔ _
    simp [hy,no,mem_closedBall]
  have inside := core (show p ∈ (c.chart.source ∪ b.chart.source)ᶜ from fun h => h.elim hc hb)
  refine ⟨e,he,univ,isClosed_univ,convex_univ,?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp inside] with y hy
  exact iff_of_true hy (mem_univ _)

theorem cut_chart_family_lipschitz (data : SmoothInitialData M) (D : Set M)
    (loc : LocallyConvexInCharts D) (e : SmoothCoordinateChart M)
    (K : Set SpatialPoint) (compact : IsCompact K) (target : K ⊆ e.chart.target)
    (inside : MapsTo e.chart.symm K D) (V G : ℝ) (hG : 0 ≤ G) :
    ∃ B ≥ (0:ℝ), ∀ Z : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z →
      (∀ p ∈ D, |Z p| ≤ V) → (∀ p ∈ D, data.tangentNorm p (data.gradient Z p) ≤ G) →
      ∀ x ∈ K, ∀ y ∈ K, |Z (e.chart.symm x)-Z (e.chart.symm y)| ≤ B * dist x y := by
  let P (Z : M → ℝ) := ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z ∧ (∀ p ∈ D, |Z p| ≤ V) ∧
    (∀ p ∈ D, data.tangentNorm p (data.gradient Z p) ≤ G)
  suffices ∃ B ≥ (0:ℝ), ∀ Z : M → ℝ, P Z → ∀ x ∈ K, ∀ y ∈ K,
      |Z (e.chart.symm x)-Z (e.chart.symm y)| ≤ B * dist x y by
    obtain ⟨B,hB,bounded⟩ := this
    exact ⟨B,hB,fun Z hZ val grad => bounded Z ⟨hZ,val,grad⟩⟩
  refine compact_family_lipschitz_of_local K compact P (fun Z => Z ∘ e.chart.symm)
    V (fun Z hZ x hx => hZ.2.1 _ (inside hx)) ?_
  intro x hx
  let p := e.chart.symm x
  obtain ⟨a,ha,C,closed,convex,side⟩ := loc e p (e.chart.map_target (target hx)) (inside hx)
  let z := a.chart p
  have tz : z ∈ a.chart.target := a.chart.map_source ha
  have back : a.chart.symm z = p := a.chart.left_inv ha
  have ca : ContinuousAt a.chart.symm z :=
    a.chart.continuousOn_symm.continuousAt (a.chart.open_target.mem_nhds tz)
  have localSide : ∀ᶠ u in 𝓝 z, u ∈ a.chart.target ∧ (a.chart.symm u ∈ D ↔ u ∈ C) := by
    have via : Tendsto a.chart.symm (𝓝 z) (𝓝 p) := by rw [← back]; exact ca
    filter_upwards [a.chart.open_target.mem_nhds tz,via.eventually side] with u hu h
    exact ⟨hu,by rwa [a.chart.right_inv hu] at h⟩
  obtain ⟨r,hr,small⟩ := Metric.nhds_basis_closedBall.mem_iff.mp localSide
  let J := closedBall z r ∩ C
  have compactJ : IsCompact J := (isCompact_closedBall z r).inter_right closed
  have mem : z ∈ J := ⟨mem_closedBall_self hr.le,side.self_of_nhds.mp (inside hx)⟩
  have maps : MapsTo a.chart.symm J D := fun _ hu => (small hu.1).2.mpr hu.2
  obtain ⟨L,hL,inc⟩ := compact_chart_prescription_increment_bound data a J compactJ
    ((convex_closedBall z r).inter convex) ⟨z,mem⟩ (fun _ hu => (small hu.1).1) G hG
  let g := a.chart ∘ e.chart.symm
  have inv := e.inverse_smooth.contMDiffAt (e.chart.open_target.mem_nhds (target hx))
  have fwd := a.chart_smooth.contMDiffAt (a.chart.open_source.mem_nhds ha)
  have smooth : ContDiffAt ℝ 1 g x := (fwd.comp x inv).contDiffAt.of_le (by simp)
  obtain ⟨k,U,hU,lip⟩ := smooth.exists_lipschitzOnWith
  have close : ∀ᶠ u in 𝓝 x, u ∈ U ∧ e.chart.symm u ∈ a.chart.source ∧ g u ∈ closedBall z r := by
    have cg : Tendsto g (𝓝 x) (𝓝 z) := smooth.continuousAt
    filter_upwards [hU,inv.continuousAt.preimage_mem_nhds (a.chart.open_source.mem_nhds ha),
      cg (closedBall_mem_nhds z hr)] with u h hu hv
    exact ⟨h,hu,hv⟩
  let W := {u | u ∈ U ∧ e.chart.symm u ∈ a.chart.source ∧ g u ∈ closedBall z r}
  have eq {u : SpatialPoint} (h : u ∈ W) : a.chart.symm (g u) = e.chart.symm u :=
    a.chart.left_inv h.2.1
  have good {u : SpatialPoint} (hu : u ∈ K) (h : u ∈ W) : g u ∈ J :=
    ⟨h.2.2,(small h.2.2).2.mp (by change a.chart.symm (g u) ∈ D; rw [eq h]; exact inside hu)⟩
  refine ⟨W,close,L*k,mul_nonneg hL k.coe_nonneg,?_⟩
  intro Z hZ u hu h v hv j
  have bound := inc Z hZ.1 (fun _ hs => hZ.2.2 _ (maps hs)) _ (good hu h) _ (good hv j)
  rw [eq h,eq j] at bound
  rw [mul_assoc]
  exact bound.trans (mul_le_mul_of_nonneg_left (lip.dist_le_mul _ h.1 _ j.1) hL)

end JSPPenrose.ChartComparison
