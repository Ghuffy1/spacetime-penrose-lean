import JSPPenrose.UniformMassGraph
import JSPPenrose.MatrixGradientFlux
import JSPPenrose.DeGiorgiScaling

/-! Scale a weak linear problem before passing to uniform regularity. No estimate on the unscaled gradient is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.CompactFlatHessian
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open EllipticPdes

structure LinearChartEquation (V : Set SpatialPoint) (u : SpatialPoint → ℝ)
    (A : TensorField) (source : SpatialPoint → ℝ) where
  graph : H1amb V
  mem : graph ∈ W12 V
  value : (graph 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict V] u
  eqn : ∀ test : SpatialPoint → ℝ, IsTestFn V test →
    (∫ x in V, inner ℝ (Elliptic.matrixCLM (A x) (vectorOfClasses (fun i => graph i.succ) x))
      (gradient test x)) = -(∫ x in V, source x * test x)

theorem ChartMatrixBounds.symmetry {V : Set SpatialPoint} {A : TensorField}
    {ell M : ℝ} {K α : ℝ≥0} (mat : ChartMatrixBounds V A ell M K α)
    {x : SpatialPoint} (hx : x ∈ V) (i j : SpatialIndex) : A x i j = A x j i := by
  have symm : (A x).IsHermitian := Matrix.isSymmetric_toEuclideanLin_iff.mp (mat.symmetric x hx)
  simpa only [star_trivial] using symm.apply j i

namespace LinearChartEquation

variable {V : Set SpatialPoint} {A : TensorField} {u g : SpatialPoint → ℝ}

theorem scaled {ell M H : ℝ} {K α : ℝ≥0} (eq : LinearChartEquation V u A g)
    (hv : IsOpen V) (mat : ChartMatrixBounds V A ell M K α) (ha : 0 < α)
    (t : ℝ) (cont : ContinuousOn (fun x => t * u x) V)
    (slope : ∀ᵐ x ∂volume.restrict V, ‖t • vectorOfClasses (fun i => eq.graph i.succ) x‖ ≤ H) :
    Nonempty (WeakMassGraph V (fun x => t * u x) A (fun x => t * g x) H) := by
  let G := vectorOfClasses (fun i => eq.graph i.succ)
  let r := t • eq.graph
  have hr : r ∈ W12 V := (W12 V).smul_mem _ eq.mem
  have hg : vectorOfClasses (fun i => r i.succ) = t • G :=
    DeGiorgi.vectorOfClasses_smul t (fun i => eq.graph i.succ)
  have hv' : (r 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict V] fun x => t * u x := by
    filter_upwards [Lp.coeFn_smul t (eq.graph 0),eq.value] with x hs he
    exact hs.trans (congrArg (fun y => t * y) he)
  have he : vectorOfClasses (fun i => r i.succ) =ᵐ[volume.restrict V] (fun x => t • G x) := by
    rw [hg]; exact Lp.coeFn_smul t G
  have hb : ∀ᵐ x ∂volume.restrict V, ‖vectorOfClasses (fun i => r i.succ) x‖ ≤ H := by
    filter_upwards [slope,he] with x h h'
    rwa [h']
  obtain ⟨flux,hf⟩ := exists_matrix_gradient_flux V r A 0
    ((mat.holder.continuousOn ha).aestronglyMeasurable hv.measurableSet) M
    ((ae_restrict_mem hv.measurableSet).mono fun x hx => mat.norm x hx) MemLp.zero
  simp only [Pi.zero_apply,add_zero] at hf
  refine ⟨⟨⟨r,hr,cont,hv',hb⟩,flux,hf,?_⟩⟩
  intro test
  have same : (∫ x in V, inner ℝ (flux x) (gradient (test : SpatialPoint → ℝ) x)) =
      t * (∫ x in V, inner ℝ (Elliptic.matrixCLM (A x) (G x)) (gradient (test : SpatialPoint → ℝ) x)) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hf,he] with x h k
    rw [h,k,map_smul,real_inner_smul_left]
  rw [same]
  dsimp only [G]
  rw [eq.eqn test test.property]
  simp_rw [mul_assoc t (g _) _, integral_const_mul, mul_neg]

end LinearChartEquation

end JSPPenrose.CompactFlatHessian
