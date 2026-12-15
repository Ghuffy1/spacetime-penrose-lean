import JSPPenrose.HorizonAdjoint

/-! The adjoint equation and nonnegative forcing force local vanishing near any zero of the boundary lapse. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.FaceTest
open EmbeddedSurface

variable {X T : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    [TopologicalSpace T] [T2Space T] [ChartedSpace SurfacePoint T]
    [IsManifold (𝓡 2) ∞ T] [CompactSpace T]

variable {Y : EmbeddedSurface X T} {d : SmoothInitialData X}
    {a b u : T → ℝ} {V : SurfaceVectorField T}


theorem Tests.dichotomy (h : Tests Y d u a V b) (p : T) :
    0 < u p ∨ ∀ᶠ z in 𝓝 p, u z = 0 := by
  rcases (h.nonnegative p).eq_or_lt with hp|hp
  · right
    have hv := h.field
    unfold Regular at hv
    let c := SurfaceEnergy.driftZerothCoefficient Y d a (-V)
    have hc : Continuous c :=
      SurfaceEnergy.driftZerothCoefficient_continuous Y d a h.potential.continuous _ hv.neg_section
    apply Y.eventually_zero_of_nonnegative_surface_supersolution d u h.lapse (-V) hv.neg_section
      (fun z => max (c z) 0) (hc.max continuous_const) (fun _ => le_max_right _ _)
      h.nonnegative _ p hp.symm
    intro z
    have he : 0 ≤ Y.surfaceDriftOperator d a (-V) u z := by rw [h.adjoint]; exact h.forcing _
    unfold surfaceDriftOperator at he
    rw [Y.inducedMetric_symmetric d z, Y.surfaceGradient_pairing d u] at he
    change 0 ≤ -Y.surfaceLaplacian d u z +
      2 * mvfderiv (I := 𝓡 2) u z ((-V) z) + c z * u z at he
    exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (le_max_left (c z) 0) (h.nonnegative z)))
  exact Or.inl hp

theorem Tests.connected [PreconnectedSpace T] (h : Tests Y d u a V b) :
    (∀ p, 0 < u p) ∨ (∀ p, u p = 0) := by
  have hC : IsClopen {p | u p = 0} := by
    constructor
    · exact isClosed_eq h.lapse.continuous continuous_const
    rw [isOpen_iff_mem_nhds]
    intro p hp
    exact (h.dichotomy p).resolve_left (fun hh => hh.ne' hp)
  rcases Set.eq_empty_or_nonempty {p | u p = 0} with he|hne
  · left
    intro p
    apply (h.nonnegative p).lt_of_ne
    intro hh
    have ht : p ∈ {p | u p = 0} := hh.symm
    rw [he] at ht
    exact ht.elim
  right
  have he := hC.eq_univ hne
  intro p
  change p ∈ {p | u p = 0}
  rw [he]
  exact mem_univ _

end Robinson.FaceTest

end JSPPenrose.FixedProfileJet.ExhaustionData
