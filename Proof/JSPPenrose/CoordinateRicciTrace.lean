module

public import JSPPenrose.HessianMomentumCommutation

/-!
The coordinate Ricci tensor is the trace of the same actual Riemann
components used by covariant Hessian commutation.
-/

@[expose] public section

set_option maxHeartbeats 2800000

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open scoped BigOperators ContDiff

private theorem lower_connection_swap (metric : TensorField) (point : SpatialPoint)
    (hsymmetric : ∀ first second, (fun other => metric other first second) =
      (fun other => metric other second first)) (output first second : SpatialIndex) :
    coordinateChristoffel metric point output first second =
      coordinateChristoffel metric point output second first := by
  unfold coordinateChristoffel
  congr 1
  apply Finset.sum_congr rfl
  intro contracted _
  rw [hsymmetric contracted second, hsymmetric first contracted, hsymmetric first second]
  ring


theorem coordinateRicci_eq_riemann_trace
    (metric : TensorField) (point : SpatialPoint)
    (hsymmetric : ∀ first second, (fun other => metric other first second) =
      (fun other => metric other second first)) (first second : SpatialIndex) :
    coordinateRicci metric point first second =
      ∑ output, coordinateRiemannComponent metric point output output second first := by
  have hgamma (output first second : SpatialIndex) :
      (fun other => coordinateChristoffel metric other output first second) =
        (fun other => coordinateChristoffel metric other output second first) :=
    funext fun other => lower_connection_swap metric other hsymmetric output first second
  unfold coordinateRicci coordinateRiemannComponent
  simp_rw [hgamma _ second first]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro output _
    rw [hgamma output first output]
  · congr 1 <;> apply Finset.sum_congr rfl <;> intro output _ <;>
      apply Finset.sum_congr rfl <;> intro contracted _
    · rw [lower_connection_swap metric point hsymmetric contracted second first, mul_comm]
    · rw [lower_connection_swap metric point hsymmetric contracted output first, mul_comm]

end

end JSPPenrose
