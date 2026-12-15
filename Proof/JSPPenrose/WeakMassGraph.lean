import JSPPenrose.MorreySourceLinearC1
import JSPPenrose.SPDGeometricExcess
import JSPPenrose.LocalMassReflection

/-! Weak equations with a signed scalar source and their homogeneous divergence corrections. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
namespace JSPPenrose.CompactFlatHessian
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open EllipticPdes
open FixedProfileJet.PreparedHolderProblem

structure ChartMatrixBounds (V : Set SpatialPoint) (A : TensorField)
    (ell M : ℝ) (K α : ℝ≥0) : Prop where
  entries : ∀ x ∈ V, ∀ i j, |A x i j| ≤ M
  coercive : ∀ x ∈ V, ∀ v : SpatialPoint, ell * ‖v‖ ^ 2 ≤ inner ℝ (Elliptic.matrixCLM (A x) v) v
  norm : ∀ x ∈ V, ‖Elliptic.matrixCLM (A x)‖ ≤ M
  symmetric : ∀ x ∈ V, (Elliptic.matrixCLM (A x) : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric
  holder : HolderOnWith K α (fun x => Elliptic.matrixCLM (A x)) V

structure BoundedWeakGraph (V : Set SpatialPoint) (u : SpatialPoint → ℝ) (H : ℝ) where
  graph : H1amb V
  mem : graph ∈ W12 V
  cont : ContinuousOn u V
  value : (graph 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict V] u
  slope : ∀ᵐ x ∂volume.restrict V, ‖vectorOfClasses (fun k => graph k.succ) x‖ ≤ H

structure WeakMassGraph (V : Set SpatialPoint) (u : SpatialPoint → ℝ)
    (A : TensorField) (source : SpatialPoint → ℝ) (H : ℝ) extends BoundedWeakGraph V u H where
  flux : Lp SpatialPoint 2 (volume.restrict V)
  repr : flux =ᵐ[volume.restrict V] fun x =>
    Elliptic.matrixCLM (A x) (vectorOfClasses (fun i => graph i.succ) x)
  eqn : ∀ test : testFunctions V, (∫ x in V, inner ℝ (flux x) (gradient (test : SpatialPoint → ℝ) x)) =
    -(∫ x in V, source x * (test : SpatialPoint → ℝ) x)

structure CorrectedGraph (V : Set SpatialPoint) (u : SpatialPoint → ℝ)
    (A : TensorField) (H : ℝ) (K α : ℝ≥0) extends BoundedWeakGraph V u H where
  flux : Lp SpatialPoint 2 (volume.restrict V)
  forcing : Lp SpatialPoint 2 (volume.restrict V)
  field : SpatialPoint → SpatialPoint
  realizes : forcing =ᵐ[volume.restrict V] field
  holder : HolderOnWith K α field V
  repr : flux =ᵐ[volume.restrict V] fun x =>
    Elliptic.matrixCLM (A x) (vectorOfClasses (fun i => graph i.succ) x) - forcing x
  eqn : ∀ test : H01 V,
    inner ℝ flux (vectorOfClasses (fun k => (test : H1amb V) k.succ)) = 0

theorem BoundedWeakGraph.energy {H : ℝ} {u : SpatialPoint → ℝ} {V : Set SpatialPoint}
    [IsFiniteMeasure (volume.restrict V)] (g : BoundedWeakGraph V u H) :
    ‖vectorOfClasses (fun i => g.graph i.succ)‖ ^ 2 ≤ volume.real V * H^2 := by
  let G := vectorOfClasses (fun i => g.graph i.succ)
  have hnorm : (∫ x in V, ‖G x‖^2) = ‖G‖^2 := by
    calc
      _ = ∫ x in V, inner ℝ (G x) (G x) :=
        integral_congr_ae (Eventually.of_forall fun x => (real_inner_self_eq_norm_sq _).symm)
      _ = inner ℝ G G := (L2.inner_def _ _).symm
      _ = _ := real_inner_self_eq_norm_sq _
  rw [← hnorm]
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp G).aestronglyMeasurable).mp (Lp.memLp G)
  apply (integral_mono_ae hi (integrable_const (H^2))
    (g.slope.mono fun _ hx => pow_le_pow_left₀ (norm_nonneg _) hx 2)).trans_eq
  simp [smul_eq_mul]

end JSPPenrose.CompactFlatHessian
