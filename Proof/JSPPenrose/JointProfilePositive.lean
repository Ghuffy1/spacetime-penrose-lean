import JSPPenrose.ExhaustionHessianLimit

/-! Positive definiteness at each actual slope of the nonviscous first equation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open TopologicalSpace EllipticPdes EllipticPdes.Embedding WeakRegularizedSource
open CompactFlatHessian VectorWeakChain


open CoupledWarp

theorem profile_slope_positive (n : ℝ) (hn : 0 < n)
    (A : SpatialPoint → CovariantTensor) (d z : SpatialPoint → ℝ)
    (p v : SpatialPoint) (ha : (A p).PosDef) (hd : 0 < d p) :
    ∃ m > (0:ℝ), ∀ w : SpatialPoint, m * ‖w‖^2 ≤ inner ℝ
      (metricProfileSlopeDerivative n hn (fun x => positiveMatrixFrame (A x)) d z 0 p v w) w := by
  obtain ⟨m,hm,a⟩ := exists_metric_profile_bounded_slope_ellipticity
    (fun _ => A p) (fun _ => d p) (fun _ => z p) continuous_const continuous_const continuous_const
    (fun _ => ha.posSemidef) {p} isCompact_singleton (singleton_nonempty _)
    (fun _ _ => ha) (fun _ _ => hd) n hn ‖v‖ (norm_nonneg _)
  refine ⟨m,hm,?_⟩
  intro w
  have h := a 0 le_rfl p (mem_singleton _) v le_rfl w
  rw [(hasFDerivAt_metricViscousProfileFlux n hn (fun _ => positiveMatrixFrame (A p))
    (fun _ => d p) (fun _ => z p) 0 p v).fderiv,real_inner_comm] at h
  exact h

theorem joint_profile_coercive (n : ℝ) (hn : 0 < n)
    (A : SpatialPoint → CovariantTensor) (d z f : SpatialPoint → ℝ)
    {U : Set SpatialPoint} (ho : IsOpen U)
    (ca : ContDiffOn ℝ (⊤:ℕ∞) A U) (cd : ContDiffOn ℝ (⊤:ℕ∞) d U)
    (cz : ContDiffOn ℝ 1 z U) (ha : ∀ x ∈ U, (A x).PosDef)
    (hd : ∀ x ∈ U, 0 < d x) :
    let flux := fun q : SpatialPoint × SpatialPoint =>
      metricProfileFlux n hn (fun x => positiveMatrixFrame (A x)) d z q.1 q.2
    ContDiffOn ℝ 1 flux (U ×ˢ (univ : Set SpatialPoint)) ∧
    ∀ x ∈ U, (jointFluxPrincipal flux f x : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric ∧
      ∃ m > (0:ℝ), ∀ w : SpatialPoint, m * ‖w‖^2 ≤ inner ℝ (jointFluxPrincipal flux f x w) w := by
  intro flux
  let frame := fun x => positiveMatrixFrame (A x)
  have smooth := metricProfileFlux_contDiffOn_one n hn A d z U ho ca cd cz ha
  refine ⟨smooth,?_⟩
  intro x hx
  let v := _root_.gradient f x
  have eq : flux = Function.uncurry (metricViscousProfileFlux n hn frame d z 0) := by
    funext p
    change _ = metricViscousProfileFlux n hn frame d z 0 p.1 p.2
    simp [metricViscousProfileFlux_eq,flux,frame]
  have reg : DifferentiableAt ℝ flux (x,v) :=
    (smooth.contDiffAt ((ho.prod isOpen_univ).mem_nhds ⟨hx,mem_univ v⟩)).differentiableAt one_ne_zero
  rw [eq] at reg ⊢
  unfold jointFluxPrincipal
  erw [metricViscousProfileFlux_joint_slope_derivative n hn frame d z 0 x v reg]
  exact ⟨metricProfileSlopeDerivative_symmetric n hn frame d z 0 x v,
    profile_slope_positive n hn A d z x v (ha _ hx) (hd _ hx)⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
