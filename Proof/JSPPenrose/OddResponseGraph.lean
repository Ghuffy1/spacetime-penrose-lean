import JSPPenrose.ReflectLinearL2
import JSPPenrose.OddResponseSlope

/-! A one-sided Dirichlet equation on a chart with an identified load yields a full-ball linear problem, with exact gradient parity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
namespace JSPPenrose.CompactFlatHessian
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open NeumannReflection ViscousJangReflection ManifoldMixedGraph.ArtificialDirichlet
open EllipticPdes.Embedding

structure UpperResponseGraph (n : SpatialIndex) (R r : ℝ) (u : SpatialPoint → ℝ)
    (A : TensorField) (g : SpatialPoint → ℝ) where
  graph : H1amb (openUpperHalfBall n 0 R)
  dirichlet : graph ∈ H01 (openUpperHalfBall n 0 R)
  value : (graph 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (openUpperHalfBall n 0 r)] u
  load : MemLp g 2 (volume.restrict (openUpperHalfBall n 0 r))
  equation : ∀ test : SpatialPoint → ℝ, IsTestFn (openUpperHalfBall n 0 r) test →
      (∫ x in openUpperHalfBall n 0 r,
        inner ℝ (Elliptic.matrixCLM (A x) (vectorOfClasses (fun i => graph i.succ) x))
          (gradient test x)) =
      -(∫ x in openUpperHalfBall n 0 r, g x * test x)

theorem UpperResponseGraph.reflect {n : SpatialIndex} {R r : ℝ} {u g : SpatialPoint → ℝ}
    {A : TensorField} (sol : UpperResponseGraph n R r u A g) (hr : r ≤ R)
    {ell M : ℝ} {K α : ℝ≥0} (ha : 0 < α)
    (mat : ChartMatrixBounds (openUpperHalfBall n 0 r) A ell M K α) :
    ∃ eq : LinearChartEquation (ball (0:SpatialPoint) r) (signedExtension n (-1) u)
      (reflectedMatrix n A) (signedExtension n (-1) g),
      ∃ D, vectorOfClasses (fun j => eq.graph j.succ) =ᵐ[volume.restrict (ball 0 r)] oddVector n D := by
  let V := openUpperHalfBall n (0:SpatialPoint) r
  let O := openUpperHalfBall n (0:SpatialPoint) R
  let F := ball (0:SpatialPoint) r
  have hv := (isOpen_openUpperHalfBall n (0:SpatialPoint) r).measurableSet
  have ho := (isOpen_openUpperHalfBall n (0:SpatialPoint) R).measurableSet
  have sub : V ⊆ O := inter_subset_inter_left _ (ball_subset_ball hr)
  let f := sol.load.neg.toLp (-g)
  have v : (f : SpatialPoint → ℝ) =ᵐ[volume.restrict V] -g := sol.load.neg.coeFn_toLp
  obtain ⟨w,hw,hw0,d,full⟩ := reflect_L2_linear_equation n 0 (by simp) R r hr
    (fun x => Elliptic.matrixCLM (A x))
    ((mat.holder.continuousOn ha).aestronglyMeasurable hv)
    M mat.norm sol.graph sol.dirichlet f (by
      intro test htest
      apply (sol.equation test htest).trans
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [v] with x hx
      rw [hx,Pi.neg_apply,neg_mul])
  have ev : (extendL2 ho (sol.graph 0) : SpatialPoint → ℝ) =ᵐ[volume.restrict V] u := by
    filter_upwards [ae_restrict_of_ae (coeFn_extendL2 ho (sol.graph 0)),
      ae_restrict_mem hv,sol.value] with x hx hxv h
    rw [hx, indicator_of_mem (sub hxv), h]
  have val : (w 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict F] signedExtension n (-1) u :=
    by
      filter_upwards [hw0,ae_restrict_of_ae (oddScalar_zeroExtension_signed_ae ho n
        (fun _ h => h.2) (sol.graph 0)),signed_eq_ae_ball (-1) ev] with x hw1 he1 he2
      exact hw1.trans (he1.trans he2)
  have ef : (extendL2 hv f : SpatialPoint → ℝ) =ᵐ[volume.restrict V] -g := by
    filter_upwards [ae_restrict_of_ae (coeFn_extendL2 hv f),
      ae_restrict_mem hv,v] with x hx hxv h
    rw [hx, indicator_of_mem hxv, h]
  have equation (test : SpatialPoint → ℝ) (htest : IsTestFn F test) :
      (∫ x in F, inner ℝ (Elliptic.matrixCLM (reflectedMatrix n A x)
        (vectorOfClasses (fun j => w j.succ) x)) (gradient test x)) =
      -(∫ x in F, signedExtension n (-1) g x * test x) := by
    have h := full test htest
    simp_rw [reflectedCoefficient_eq_matrix] at h
    apply h.trans
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [signed_eq_ae_ball (-1) ef] with x hx
    change signedExtension n (-1) (extendL2 hv f) x * _ = _
    rw [hx]
    simp only [signedExtension,Pi.neg_apply]
    split <;> ring
  exact ⟨⟨w,hw,val,equation⟩,odd_gradient_vector_ae (g := sol.graph) ho d⟩

end JSPPenrose.CompactFlatHessian
