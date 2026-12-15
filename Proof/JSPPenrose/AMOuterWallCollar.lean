import JSPPenrose.AMOuterWallCount
import JSPPenrose.AMOuterWallThin
import JSPPenrose.AMOuterObstacleOpen
import JSPPenrose.CampanatoBallGeometry

/-! Uniform densities at wall points control translated sections of a thin strip. -/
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

def collar (z : BoundaryPoint M) (r t : ℝ) := disk z r ∩ {x : V | x 0 ≤ t}

theorem collar_meas (z : BoundaryPoint M) (r t : ℝ) : MeasurableSet (collar z r t) :=
  (open_disk _ _).measurableSet.inter
    (isClosed_le (EuclideanSpace.proj (0:SpatialIndex)).continuous continuous_const).measurableSet

theorem collar_finite (z : BoundaryPoint M) (r t : ℝ) : dV (collar z r t) ≠ ⊤ :=
  ((measure_mono (show collar z r t ⊆ ball (base z) r from
    inter_subset_left.trans inter_subset_left)).trans_lt measure_ball_lt_top).ne

theorem strip_collar (hR : 0 < R) :
    view z R E ∩ strip z R 0 t ⊆ collar z R t := fun _ hx => ⟨hx.1.1,hx.2.2⟩

theorem collar_strip (hR : 0 < R) (ht : s ≤ t) : collar z (R/2) s ⊆ strip z R 0 t := by
  intro x hx
  exact ⟨⟨ball_subset_closedBall (ball_subset_ball (by linarith : R/2 ≤ 3*R/4) hx.1.1),
    (show 0 < x 0 from hx.1.2).le⟩,le_trans hx.2 ht⟩

theorem coord_bound (x y : V) : |x 0 - y 0| ≤ dist x y := by
  simpa only [PiLp.sub_apply,Real.norm_eq_abs,dist_eq_norm] using PiLp.norm_apply_le (x-y) 0

theorem project_ball (ht : 0 < t) (hr : t < R/8) (hx : x ∈ collar z (R/2) t) :
    ∃ y ∈ ball (base z) R, y 0 = 0 ∧ closedBall y t ⊆ ball (base z) R ∧
      closedBall y t ∩ disk z R ⊆ closedBall x (2*t) ∩ strip z R 0 t := by
  let y := BoundaryModel.inclusion (BoundaryModel.projection x)
  have hy : y 0 = 0 := BoundaryModel.inclusion_zero _
  have hd : dist x y ≤ t := (Hopf.dist_project x (show 0 < x 0 from hx.1.2).le).le.trans hx.2
  have hy' : dist y (base z) ≤ t + R/2 :=
    (dist_triangle _ x _).trans (add_le_add ((dist_comm y x).le.trans hd)
      (show dist x (base z) < R/2 from hx.1.1).le)
  have ha : closedBall y t ⊆ closedBall (base z) (3*R/4) := fun a ha =>
    (dist_triangle a y _).trans ((add_le_add (show dist a y ≤ t from ha) hy').trans (by linarith))
  have hh := ha.trans (closedBall_subset_ball (by linarith : 3*R/4 < R))
  refine ⟨y,hh (mem_closedBall_self ht.le),hy,hh,?_⟩
  intro a h
  have h₀ := (abs_le.mp ((coord_bound a y).trans h.1)).2
  rw [hy,sub_zero] at h₀
  exact ⟨(dist_triangle a y x).trans ((add_le_add (show dist a y ≤ t from h.1)
    ((dist_comm y x).le.trans hd)).trans (by linarith)),
    ⟨ha h.1,(show 0 < a 0 from h.2.2).le⟩,h₀⟩

def Covered (D : SmoothInitialData M) (z : BoundaryPoint M) (R : ℝ) (E : Set M) : Prop :=
  ∀ p ∈ region z R, p ∈ (𝓡∂ 3).boundary M → p ∈ phase D E

theorem Covered.face (h : Covered D z R E) (hp : Patch z R)
    (hx : x ∈ ball (base z) R) (he : x 0 = 0) : (ext z).symm x ∈ phase D E := by
  have hm : x ∈ cap z R := ⟨ball_subset_closedBall hx,he.ge⟩
  have ht := hp.target hm
  apply h _ (mem_image_of_mem _ hm)
  apply (BoundaryPoint.height_eq_zero_iff z (by
    simpa only [ext,extChartAt_source] using (ext z).map_target ht)).mp
  rw [BoundaryPoint.height,(ext z).right_inv ht,he]

theorem translate_real (x : V) (hu : MeasurableSet U) :
    (dV).real ((fun y => x+y) ⁻¹' U) = (dV).real U := by
  rw [Measure.real,Measure.real,(measurePreserving_add_left dV x).measure_preimage hu.nullMeasurableSet]

theorem wall_sections (h : Bounds D z R A) (e : AsymptoticEnd M) (ha : Trials D E S G κ)
    (hs : region z R ⊆ S) (hc : Covered D z R E) :
    ∃ c > (0:ℝ), ∀ t > (0:ℝ), t < R/8 → ∀ x ∈ collar z (R/2) t,
      c*t^3 ≤ (dV).real (closedBall (0:V) (2*t) ∩
        {v : V | x+v ∈ view z R E ∩ strip z R 0 t}) := by
  obtain ⟨c,hc',hd⟩ := h.density e ha hs
  refine ⟨c,hc',?_⟩
  intro t ht ht' x hx
  obtain ⟨y,hy,hy',hb,hb'⟩ := project_ball ht ht' hx
  apply (hd y hy hy'.ge (hc.face h.patch hy hy') t ht hb).trans
  rw [mass,← translate_real x ((view_meas h.patch ha.meas).inter measurableSet_closedBall)]
  apply measureReal_mono _ ((measure_mono inter_subset_left).trans_lt measure_closedBall_lt_top).ne
  intro v hv
  change x+v ∈ view z R E ∩ closedBall y t at hv
  obtain ⟨ha,hb⟩ := hb' ⟨hv.2,hv.1.1⟩
  exact ⟨by simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_zero] using ha,hv.1,hb⟩

end Wall

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
