import JSPPenrose.GapChartRoom

/-! Uniform clearance on the manifold follows from local test transfers on coordinate balls. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace SupportGap

variable {A V K : Set SpatialPoint} {w : SpatialPoint → ℝ}
    {x y a u : SpatialPoint} {t d R r s k l : ℝ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {c : SmoothCoordinateChart M} {D E Z : Set M} {p : M}


def HasTransfers (data : SmoothInitialData M) : Prop :=
  ∀ (c : SmoothCoordinateChart M) (s l k : ℝ) (a : SpatialPoint) (R : ℝ),
    l < k → 0 < R → closedBall a (2*R) ⊆ c.chart.target → Transfers data c s l k a R

theorem clearance [T2Space M] (h : HasTransfers data) : SupportClearance data := by
  intro s l k D Z hl hd hb hi hz
  let U := {q | ∀ E, IsClosed E → D ⊆ interior E → LowerFaceTest data s k E Z → q ∈ interior E}
  refine ⟨interior U,isOpen_interior,?_,fun E he hu hf p hp => (interior_subset hp : p ∈ U) E he hu hf⟩
  intro p hp
  apply mem_interior_iff_mem_nhds.mpr
  by_cases hn : p ∈ interior D
  · exact mem_of_superset (isOpen_interior.mem_nhds hn)
      (fun _ ha _ _ hu _ => hu (interior_subset ha))
  let c := interiorSmoothCoordinateChart p
  have hc : p ∈ c.chart.source :=
    mem_interiorSmoothCoordinateChart_source (hi (show p ∈ frontier D from ⟨subset_closure hp,hn⟩))
  have he : c.chart p ∈ onChart c (interior Z) :=
    ⟨c.chart.map_source hc,show c.chart.symm (c.chart p) ∈ interior Z by
      rw [c.chart.left_inv hc]; exact hz hp⟩
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((onChart_open _ isOpen_interior).mem_nhds he)
  let R := r/2
  have hR : 0 < R := half_pos hr
  have ha : closedBall (c.chart p) (2*R) ⊆ onChart c Z := by
    rw [show 2*R=r by unfold R; ring]
    exact fun _ hw => ⟨(hr' hw).1,interior_subset (s:=Z) (hr' hw).2⟩
  obtain ⟨d,hpos,hw⟩ := room (h c s l k _ R hl hR (ha.trans inter_subset_left))
    hR ha hd.isClosed hb
  have hm : c.chart p ∈ core c (c.chart p) R D :=
    ⟨mem_closedBall_self hR.le,show c.chart.symm (c.chart p) ∈ D by
      rw [c.chart.left_inv hc]; exact hp⟩
  have hwr : 0 < weight (c.chart p) R (c.chart p) := by
    simp only [weight,sub_self,norm_zero]
    norm_num
    positivity
  filter_upwards [c.chart.open_source.mem_nhds hc,
    (c.chart.continuousAt hc).preimage_mem_nhds
      (closedBall_mem_nhds (c.chart p) (mul_pos hpos hwr))] with q hq hq' E hE hu hf
  have hq'' : c.chart.symm (c.chart q) ∈ interior E := (hw E hE hu hf _ hm hq').2
  rwa [c.chart.left_inv hq] at hq''

end SupportGap

end JSPPenrose.FixedProfileJet.ExhaustionData
