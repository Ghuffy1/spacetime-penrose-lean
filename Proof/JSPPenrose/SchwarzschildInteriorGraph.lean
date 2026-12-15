import JSPPenrose.KillingClosed
import JSPPenrose.SchwarzschildFrame

/-! Primitive of the shift, and the original stationary tensors as the induced data of a smooth spacelike graph. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

open SmoothInitialData SmoothFlow
open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 110000

set_option maxHeartbeats 2100000
variable {P : Static M} {m : ℝ}


namespace Static.Isotropic
open SchwarzschildGraph
variable (C : P.Isotropic m) {y : SpatialPoint} {p : M}

variable (S : Slice P)

structure Realization (S : Slice P) (C : P.Isotropic m) where
  H : SpatialPoint → ℝ
  smooth : ∀ y ∈ exterior m, ContDiffAt ℝ ∞ H y
  time : ∀ y ∈ exterior m, HasFDerivAt H (-S.normalized C.chart y) y
  embedding : Topology.IsEmbedding (fun y : exterior m => SchwarzschildGraph.graph H y.val)
  spacelike : ∀ y ∈ exterior m, 0 < SchwarzschildGraph.cone m H y
  induced : ∀ y ∈ exterior m, ∀ v w, S.metric C.chart y v w =
    SchwarzschildGraph.metric m y (fderiv ℝ (SchwarzschildGraph.graph H) y v) (fderiv ℝ (SchwarzschildGraph.graph H) y w)
  extrinsic : ∀ y ∈ exterior m, ∀ v w, S.curvature C.chart y v w =
    -SchwarzschildGraph.metric m y (unitNormal m H y) (graphAcceleration m H y v w)

theorem realize (hm : 0 < m) (ht : S.twistFree) : Nonempty (Realization S C) := by
  have ho : IsOpen (exterior m) := isOpen_lt continuous_const continuous_norm
  have hb (y : SpatialPoint) (hy : y ∈ exterior m) (v w : SpatialPoint) :
      spatialFactor m y * inner ℝ v w = S.metric C.chart y v w +
        S.metric C.chart y (S.shift C.chart y) v * S.metric C.chart y (S.shift C.chart y) w /
          lapseSq m y := by
    rw [← C.metric_eq hy,← C.norm_eq hy]
    exact S.base_metric _ (C.valid hy) v w
  have hd (y : SpatialPoint) (hy : y ∈ exterior m) (v w : SpatialPoint) :
      fderiv ℝ (staticShiftForm m (S.metric C.chart) (S.shift C.chart)) y v w =
        fderiv ℝ (staticShiftForm m (S.metric C.chart) (S.shift C.chart)) y w v := by
    have he : S.normalized C.chart =ᶠ[𝓝 y]
        staticShiftForm m (S.metric C.chart) (S.shift C.chart) :=
      (ho.eventually_mem hy).mono fun _ h => C.shift_eq S h
    rw [← he.fderiv_eq]
    exact S.twist_in_chart C.chart ht (C.valid hy) v w
  obtain ⟨H,_,hH,hemb,hg⟩ := recover_original_tensors_of_closed_shift hm
    (S.metric C.chart) (S.curvature C.chart) (S.lapseC C.chart) (S.shift C.chart)
    (fun _ h => (form_smooth _ _ (C.valid h)).of_le (by simp))
    (fun _ h => (coord_smooth _ S.regular (C.valid h)).of_le (by simp))
    (fun y _ => form_symm _ _ y)
    (fun _ _ => S.positive _) (fun _ h _ hv => form_positive _ _ (C.valid h) hv)
    hb (fun _ h => (C.norm_eq h).symm.trans (S.base_lapse _ (C.valid h)))
    (fun _ h => S.stationary_chart _ (C.valid h)) hd
  refine ⟨⟨H,?_,?_,hemb,fun _ h => (hg _ h).1,
    fun _ h v w => ((hg _ h).2 v w).1, fun _ h v w => ((hg _ h).2 v w).2⟩⟩
  · intro y hy
    have h : ContDiffOn ℝ ((∞ : ℕ∞ω) + 1) H (exterior m) := by
      rw [contDiffOn_succ_iff_fderiv_of_isOpen ho]
      refine ⟨fun z hz => (hH z hz).differentiableAt.differentiableWithinAt, by simp,?_⟩
      apply ContDiffOn.congr (f := fun z => -staticShiftForm m (S.metric C.chart) (S.shift C.chart) z)
      · exact fun z hz => (C.shift_smooth S hz).neg.contDiffWithinAt
      · exact fun z hz => (hH z hz).fderiv
    simpa using h.contDiffAt (ho.mem_nhds hy)
  · intro y hy
    rw [C.shift_eq S hy]
    exact hH y hy

end Static.Isotropic
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
