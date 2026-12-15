import JSPPenrose.MirrorDouble

/-! Every point is an interior point of the double and reflection is smooth. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior RestCorrection
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {U F V K : Set M} {p q : M}

open SheetDouble
namespace MirrorCollar
variable (D : MirrorCollar data U) {s t : Bool} {z : D.Double} {x : closure U}

local notation "I₃" => (𝓡∂ 3)

theorem port_cover (z : D.Double) : ∃ s, z ∈ (D.port s).source := D.cover z

theorem all_inside (z : D.Double) : (𝓡∂ 3).IsInteriorPoint z := by
  have hz := (D.smoothCover.cover z).choose_spec
  exact D.inside ((D.port _).map_source hz)

theorem no_boundary : (𝓡∂ 3).boundary D.Double = ∅ := by
  apply eq_empty_of_forall_notMem
  intro z
  exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint z).mp (D.all_inside z)

theorem reflect_twice (z : D.Double) : D.reflect (D.reflect z) = z := flip_twice z

theorem port_at_reflect (z : D.Double) (s : Bool) :
    D.port (!s) (D.reflect z) = D.port s z := D.flip_chart z s

theorem reflect_mem (z : D.Double) (s : Bool) :
    D.reflect z ∈ (D.port (!s)).source ↔ z ∈ (D.port s).source := D.flip_source z s

theorem port_at (hz : z ∈ (D.port s).source) : ContMDiffAt I₃ I₃ ∞ (D.port s) z :=
  (D.port_smooth s).contMDiffAt ((D.port s).open_source.mem_nhds hz)

theorem port_back_at (hp : p ∈ (D.port s).target) :
    ContMDiffAt I₃ I₃ ∞ (D.port s).symm p :=
  (D.port_back s).contMDiffAt ((D.port s).open_target.mem_nhds hp)

theorem reflect_smooth : ContMDiff I₃ I₃ ∞ D.reflect := by
  intro z
  obtain ⟨s,hz⟩ := D.port_cover z
  have ht : D.port s z ∈ (D.port (!s)).target := (D.port s).map_source hz
  apply ((D.port_back_at ht).comp z (D.port_at hz)).congr_of_eventuallyEq
  filter_upwards [(D.port s).open_source.eventually_mem hz] with w hw
  rw [Function.comp_apply,← D.port_at_reflect w s,
    (D.port (!s)).left_inv ((D.reflect_mem _ _).mpr hw)]

theorem port_derivative (s : Bool) (z : D.Double) (hz : z ∈ (D.port s).source)
    (v : SpatialTangent z) :
    (mfderiv I₃ I₃ (D.port (!s)) (D.reflect z) (mfderiv I₃ I₃ D.reflect z v) : SpatialPoint) =
      mfderiv I₃ I₃ (D.port s) z v := by
  have he : D.port (!s) ∘ D.reflect = D.port s := funext fun y => D.port_at_reflect y s
  have h := mfderiv_comp z ((D.port_at ((D.reflect_mem _ _).mpr hz)).mdifferentiableAt (by simp))
    (D.reflect_smooth.mdifferentiableAt (by simp))
  rw [he] at h
  exact DFunLike.congr_fun h.symm v

end MirrorCollar

end JSPPenrose.FixedProfileJet.ExhaustionData
