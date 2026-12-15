import JSPPenrose.AMOuterHopfSupport

/-! A failure of relative openness provides a closest point and a strict smooth supporting quadratic test in boundary coordinates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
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

namespace Hopf

def tangentTest (a b x : SpatialPoint) : ℝ := ‖a-b‖^2 - ‖x-b‖^2 - ‖x-a‖^2

theorem tangent_smooth (a b : SpatialPoint) : ContDiff ℝ ∞ (tangentTest a b) :=
  (contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq (𝕜:=ℝ))).sub
    ((contDiff_id.sub contDiff_const).norm_sq (𝕜:=ℝ))

theorem tangent_zero (a b : SpatialPoint) : tangentTest a b a = 0 := by simp [tangentTest]

theorem tangent_strict {a b x : SpatialPoint} (h : dist a b ≤ dist x b) (hx : x ≠ a) :
    tangentTest a b x < 0 := by
  rw [dist_eq_norm,dist_eq_norm] at h
  exact sub_neg.mpr ((sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) h 2)).trans_lt
    (sq_pos_of_pos (norm_sub_pos_iff.mpr hx)))

theorem tangent_derivative {a b : SpatialPoint} (h : a ≠ b) :
    fderiv ℝ (tangentTest a b) a (a-b) ≠ 0 := by
  have hs (c : SpatialPoint) : HasFDerivAt (fun x : SpatialPoint => ‖x-c‖ ^ 2)
      (fderiv ℝ (fun y : SpatialPoint => ‖y‖^2) (a-c)) a := by
    have hd := (show DifferentiableAt ℝ (fun y : SpatialPoint => ‖y‖^2) (a-c) from
      (contDiff_id.norm_sq (𝕜:=ℝ) (n:=∞)).differentiable (by simp) _).hasFDerivAt
    simpa only [Function.comp_def,ContinuousLinearMap.comp_id,id_eq] using!
      hd.comp a ((hasFDerivAt_id (𝕜:=ℝ) a).sub_const c)
  have hm := ((hasFDerivAt_const (𝕜:=ℝ) (‖a-b‖^2) a).sub (hs b)).sub (hs a)
  change fderiv ℝ (((fun _ : SpatialPoint => ‖a-b‖^2) - (fun x => ‖x-b‖^2)) - (fun x => ‖x-a‖^2)) a (a-b) ≠ 0
  rw [hm.fderiv]
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.zero_apply,fderiv_norm_sq_apply,
    sub_self,smul_apply,innerSL_apply_apply,inner_zero_left,zero_sub,sub_zero,real_inner_self_eq_norm_sq,smul_eq_mul,nsmul_eq_mul,mul_zero,neg_ne_zero]
  have hn := norm_sub_pos_iff.mpr h
  norm_num [smul_apply,innerSL_apply_apply,real_inner_self_eq_norm_sq,hn.ne',h]
  rw [← inner_sub_left,real_inner_self_eq_norm_sq]
  exact (sq_pos_of_pos hn).ne'

structure Nearest (S U : Set M) (z q : BoundaryPoint M) (v : SpatialPoint) : Prop where
  mem : q.val ∈ S
  inside : q.val ∈ U
  source : q.val ∈ (chartAt (EuclideanHalfSpace 3) z.val).source
  distinct : extChartAt (𝓡∂ 3) z.val q.val ≠ v
  tangent : v 0 = 0
  property : ∀ᶠ x in 𝓝 q.val, x ∈ S → x ∈ (𝓡∂ 3).boundary M →
    dist (extChartAt (𝓡∂ 3) z.val q.val) v ≤ dist (extChartAt (𝓡∂ 3) z.val x) v

theorem nearest (hc : IsClosed S) (hu : T ∈ 𝓝 p) (hp : p ∈ S)
    (hb : p ∈ (𝓡∂ 3).boundary M) (hn : ¬ ∀ᶠ y in 𝓝 p, y ∈ (𝓡∂ 3).boundary M → y ∈ S) :
    ∃ z q : BoundaryPoint M, ∃ v, Nearest S T z q v := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  let c := extChartAt (𝓡∂ 3) p
  have hcp : p ∈ c.source := mem_extChartAt_source _
  obtain ⟨K,hK,hk,hs⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr (inter_mem hu (extChartAt_source_mem_nhds (I:=𝓡∂ 3) p)))
  have hk' : K ⊆ T ∩ c.source := hs.trans interior_subset
  have ht : (interior K) ∩ c.source ∈ 𝓝 p :=
    inter_mem (isOpen_interior.mem_nhds hk) (extChartAt_source_mem_nhds _)
  have hl : c '' ((interior K) ∩ c.source) ∈ 𝓝[Set.range (𝓡∂ 3)] (c p) := by
    rw [← show map c (𝓝 p) = 𝓝[Set.range (𝓡∂ 3)] (c p) from map_extChartAt_nhds _]
    exact image_mem_map ht
  obtain ⟨r,hr,hsmall⟩ := Metric.mem_nhdsWithin_iff.mp hl
  have he : ∀ᶠ y in 𝓝 p, y ∈ c.source ∧ dist (c y) (c p) < r/2 := by
    have ht := (continuousOn_extChartAt (I:=𝓡∂ 3) p).continuousAt (extChartAt_source_mem_nhds p)
    exact (eventually_mem_set.mpr (extChartAt_source_mem_nhds p)).and
      (ht.eventually (eventually_mem_set.mpr (ball_mem_nhds _ (half_pos hr))))
  obtain ⟨y,⟨hy,hd⟩,hyb,hy'⟩ : ∃ y, (y ∈ c.source ∧ dist (c y) (c p) < r/2) ∧
      y ∈ (𝓡∂ 3).boundary M ∧ y ∉ S := by
    by_contra! h
    exact hn (he.mono fun x hx => h x hx)
  let B := K ∩ S ∩ (𝓡∂ 3).boundary M
  have hB : IsCompact B := (hK.inter_right hc).inter_right
    ((𝓡∂ 3).isClosed_boundary (n:=∞) (by simp))
  have hp' : p ∈ B := ⟨⟨interior_subset hk,hp⟩,hb⟩
  have hcont : ContinuousOn (fun x => dist (c x) (c y)) B :=
    by
      simp only [dist_eq_norm]
      exact (((continuousOn_extChartAt (I:=𝓡∂ 3) p).mono
        (fun _ (h : _ ∈ B) => (hk' h.1.1).2)).sub continuousOn_const).norm
  obtain ⟨q,hq,hm⟩ := hB.exists_isMinOn ⟨p,hp'⟩ hcont
  have hq' := hk' hq.1.1
  have hd' : dist (c q) (c p) < r := by
    have hh : dist (c q) (c y) ≤ dist (c p) (c y) := hm hp'
    rw [dist_comm (c p)] at hh
    exact (dist_triangle _ (c y) _).trans_lt (by linarith)
  have hqi : q ∈ interior K := by
    obtain ⟨x,hx,he⟩ := hsmall (show c q ∈ ball (c p) r ∩ Set.range (𝓡∂ 3) from
      ⟨hd',extChartAt_target_subset_range p (c.map_source hq'.2)⟩)
    exact c.injOn hx.2 hq'.2 he ▸ hx.1
  refine ⟨⟨p,hb⟩,⟨q,hq.2⟩,c y,hq.1.2,hq'.1,?_,?_,?_,?_⟩
  · simpa only [c,extChartAt_source] using hq'.2
  · intro he
    exact hy' ((c.injOn hq'.2 hy he) ▸ hq.1.2)
  · exact (boundary_iff_chart_zero p y (by simpa only [c,extChartAt_source] using hy)).mp hyb
  filter_upwards [mem_interior_iff_mem_nhds.mp hqi] with z hz he hb using hm ⟨⟨hz,he⟩,hb⟩

end Hopf

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
