import JSPPenrose.AMOuterMinObstacle
import JSPPenrose.BoundaryChartVolume
import JSPPenrose.IntrinsicCoordinateEnergy

/-! Compact boundary half-balls, their interior charts and supported phases. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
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

namespace Wall
open Robinson.Cuts
local notation "V" => SpatialPoint
local notation "dV" => (volume : Measure SpatialPoint)
variable {z : BoundaryPoint M} {x y : SpatialPoint} {R r t s : ℝ} {U W : Set SpatialPoint}
    {A : ℝ} {χ : SpatialPoint → ℝ} {G : ℕ → M → ℝ} {κ : ℕ → ℝ}

abbrev ext (z : BoundaryPoint M) := extChartAt (𝓡∂ 3) z.val
abbrev ch (z : BoundaryPoint M) := interiorSmoothCoordinateChart z.val
def base (z : BoundaryPoint M) := ext z z.val
def cap (z : BoundaryPoint M) (R : ℝ) := closedBall (base z) R ∩ {x : V | 0 ≤ x 0}
def disk (z : BoundaryPoint M) (R : ℝ) := ball (base z) R ∩ {x : V | 0 < x 0}
def region (z : BoundaryPoint M) (R : ℝ) := (ext z).symm '' cap z R
def view (z : BoundaryPoint M) (R : ℝ) (E : Set M) := disk z R ∩ (ext z).symm ⁻¹' E

structure Patch (z : BoundaryPoint M) (R : ℝ) : Prop where
  pos : 0 < R
  target : cap z R ⊆ (ext z).target

theorem base_zero (z : BoundaryPoint M) : base z 0 = 0 :=
  BoundaryPoint.height_on_boundary z z (mem_chart_source _ _)

theorem patch_near (z : BoundaryPoint M) (hS : S ∈ 𝓝 z.val) :
    ∃ R, Patch z R ∧ region z R ⊆ S := by
  have h : (ext z).target ∩ (ext z).symm ⁻¹' S ∈ 𝓝[Set.range (𝓡∂ 3)] (base z) := by
    rw [base,← map_extChartAt_nhds (I:=𝓡∂ 3)]
    change (ext z) ⁻¹' ((ext z).target ∩ (ext z).symm ⁻¹' S) ∈ 𝓝 z.val
    filter_upwards [extChartAt_source_mem_nhds (I:=𝓡∂ 3) z.val,hS] with y hy hy'
    exact ⟨(ext z).map_source hy,show (ext z).symm (ext z y) ∈ S by rw [(ext z).left_inv hy]; exact hy'⟩
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhdsWithin_iff.mp h
  rw [range_modelWithCornersEuclideanHalfSpace] at hsub
  have hc : cap z (r/2) ⊆ (ext z).target ∩ (ext z).symm ⁻¹' S :=
    (inter_subset_inter (closedBall_subset_ball (half_lt_self hr)) Subset.rfl).trans hsub
  exact ⟨r/2,⟨half_pos hr,hc.trans inter_subset_left⟩,image_subset_iff.mpr (hc.trans inter_subset_right)⟩

theorem compact_cap (z : BoundaryPoint M) (R : ℝ) : IsCompact (cap z R) :=
  (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (0:SpatialIndex)).continuous)

theorem open_disk (z : BoundaryPoint M) (R : ℝ) : IsOpen (disk z R) :=
  isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj (0:SpatialIndex)).continuous)

theorem convex_disk (z : BoundaryPoint M) (R : ℝ) : Convex ℝ (disk z R) :=
  (convex_ball _ _).inter
    (convex_halfSpace_gt (EuclideanSpace.proj (𝕜:=ℝ) (0:SpatialIndex)).toLinearMap.isLinear 0)

theorem disk_subset : disk z R ⊆ cap z R :=
  fun x h => ⟨ball_subset_closedBall h.1,(show 0 < x 0 from h.2).le⟩

theorem disk_mono (h : r ≤ R) : disk z r ⊆ disk z R :=
  inter_subset_inter (ball_subset_ball h) Subset.rfl

theorem view_meas (h : Patch z R) (he : MeasurableSet E) : MeasurableSet (view z R E) := by
  have hc := (continuousOn_extChartAt_symm (I:=𝓡∂ 3) z.val).mono (disk_subset.trans h.target)
  have ht := (MeasurableEmbedding.subtype_coe (open_disk z R).measurableSet).measurableSet_image'
    (hc.restrict.measurable he)
  convert ht using 1
  ext x
  exact ⟨fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩,by rintro ⟨⟨y,hy⟩,he,rfl⟩; exact ⟨hy,he⟩⟩

theorem Patch.source (h : Patch z R) : region z R ⊆ (ext z).source :=
  image_subset_iff.mpr fun _ hx => (ext z).map_target (h.target hx)

theorem Patch.compact (h : Patch z R) : IsCompact (region z R) :=
  (compact_cap z R).image_of_continuousOn ((continuousOn_extChartAt_symm z.val).mono h.target)

theorem Patch.center (h : Patch z R) : base z ∈ cap z R :=
  ⟨mem_closedBall_self h.pos.le,(base_zero z).ge⟩

theorem Patch.interior (h : Patch z R) : disk z R ⊆ (ch z).chart.target := by
  intro x hx
  apply BoundaryPoint.mem_interior_target z (h.target (disk_subset hx))
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  exact hx.2

theorem Patch.pull (h : Patch z R) : MapsTo (ext z).symm (disk z R) (region z R) :=
  fun _ hx => mem_image_of_mem _ (disk_subset hx)

theorem Patch.back (h : Patch z R) {p : M} (hp : p ∈ region z R) : ext z p ∈ cap z R := by
  obtain ⟨x,hx,rfl⟩ := hp
  rwa [(ext z).right_inv (h.target hx)]

theorem Patch.near (h : Patch z R) {p : M} (hp : p ∈ (ext z).source)
    (hh : ext z p ∈ ball (base z) R) : region z R ∈ 𝓝 p := by
  have hc : ContinuousAt (ext z) p :=
    (continuousOn_extChartAt z.val).continuousAt (extChartAt_source_mem_nhds' hp)
  filter_upwards [extChartAt_source_mem_nhds' hp,hc.eventually (isOpen_ball.mem_nhds hh)] with y hy he
  exact ⟨ext z y,⟨ball_subset_closedBall he,(chartAt (EuclideanHalfSpace 3) z.val y).property⟩,(ext z).left_inv hy⟩

theorem Patch.nhds (h : Patch z R) : region z R ∈ 𝓝 z.val :=
  h.near (mem_extChartAt_source _) (mem_ball_self h.pos)

end Wall

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
