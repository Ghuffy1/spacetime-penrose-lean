import JSPPenrose.SchwarzschildEmbedding

/-! Open-exterior rigidity from the static, asymptotic and intrinsic stationary hypotheses. -/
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

namespace Realization
variable {S : Slice P} {C : P.Isotropic m} (F : Realization S C)

theorem time_differential (x : M) (v : SpatialTangent x) :
    mvfderiv (I := 𝓡∂ 3) F.H₀ x v =
      -(P.s x)⁻¹ * S.g.metric.inner x (S.X x) v := by
  have he := mfderiv_comp x ((F.smooth _ (C.map_ext x)).contMDiffAt.mdifferentiableAt (by simp))
    (C.chart.chart_differentiable.mdifferentiableAt (C.mem x))
  rw [mfderiv_eq_fderiv,(F.time _ (C.map_ext x)).fderiv] at he
  have hd : mvfderiv (I := 𝓡∂ 3) F.H₀ x v =
      (-S.normalized C.chart (C.chart.chart x)) (push C.chart x v) := DFunLike.congr_fun he v
  rw [hd,neg_apply,Slice.normalized,smul_apply,smul_eq_mul,C.chart.chart.left_inv (C.mem x)]
  rw [dual,show C.chart.vectorInCoordinates S.X (C.chart.chart x) = push C.chart x (S.X x)
    by unfold SmoothCoordinateChart.vectorInCoordinates; rw [C.chart.chart.left_inv (C.mem x)]; rfl]
  rw [push_metric C.chart S.g (C.mem x),neg_mul]

end Realization
end Static.Isotropic

namespace Ambient
variable {X : Type*} [TopologicalSpace X] [NoncompactSpace X] [SigmaCompactSpace M]
    [Nonempty M] (B : Ambient P X ((1 / (4*m))^2))

theorem open_rigidity (hm : 0 < m) (J : (cone P (B.calibrate hm)).EuclideanEnd)
    (S : Slice P) (ht : S.twistFree) :
    Set.range B.j = B.I ∧ ∃ C : P.Isotropic m, Nonempty (Static.Isotropic.Realization S C) := by
  obtain ⟨he,⟨C⟩⟩ := B.static_exterior hm J
  exact ⟨he,C,C.realize S hm ht⟩

end Ambient
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
