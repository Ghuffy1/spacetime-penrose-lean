module

public import JSPPenrose.ReflectedForcingC1
public import JSPPenrose.ArtificialDirichletWeakReflection

/-! A retained L2 tangent row and its divergence equation yield C1 for that row. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Topology NNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open ManifoldMixedGraph.ArtificialDirichlet

theorem vector_flux_H01_of_tests
    {region : Set SpatialPoint} (flux : Lp SpatialPoint 2 (volume.restrict region))
    (hweak : ∀ test : SpatialPoint → ℝ, IsTestFn region test →
      (∫ point in region, inner ℝ (flux point) (gradient test point)) = 0) :
    ∀ test : H01 region,
      inner ℝ flux (vectorOfClasses (fun index => (test : H1amb region) index.succ)) = 0 := by
  let components := fun row => ((Lp.memLp flux).eval_piLp row).toLp (fun point => flux point row)
  have hcomponents (row : SpatialIndex) : (components row : SpatialPoint → ℝ)
      =ᵐ[volume.restrict region] fun point => flux point row :=
    ((Lp.memLp flux).eval_piLp row).coeFn_toLp
  have hvector : vectorOfClasses components = flux := by
    apply Lp.ext
    filter_upwards [vectorOfClasses_ae components, ae_all_iff.mpr hcomponents]
      with point hvector hvalues
    rw [hvector]
    ext row
    exact hvalues row
  have htests (test : SpatialPoint → ℝ) (htest : IsTestFn region test) :
      (∑ row, ∫ point in region, components row point * partialD row test point) =
        ∫ point in region, (0 : L2D region) point * test point := by
    have hterm (row : SpatialIndex) : IntegrableOn
        (fun point => components row point * partialD row test point) region volume :=
      (Lp.memLp (components row)).integrable_mul (htest.memLp_partialD row)
    calc
      _ = ∫ point in region, ∑ row, components row point * partialD row test point :=
        (integral_finsetSum _ (fun row _ => hterm row)).symm
      _ = ∫ point in region, inner ℝ (flux point) (gradient test point) := by
        apply integral_congr_ae
        filter_upwards [ae_all_iff.mpr hcomponents] with point hpoint
        simp only [hpoint, PiLp.inner_apply, Real.inner_apply, gradient_coordinate_apply]
        rfl
      _ = 0 := hweak test htest
      _ = _ := by
        symm
        apply integral_eq_zero_of_ae
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict region)] with point hzero
        rw [hzero, Pi.zero_apply, zero_mul]
  intro test
  have h := flux_identity_on_H01_of_tests components (0 : L2D region) htests test.property
  rw [← vectorOfClasses_inner, hvector, inner_zero_left] at h
  exact h

theorem continuous_weak_tangent_C1_of_reflected_equation
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0) (radius : ℝ)
    (scalar : SpatialPoint → ℝ) (hscalar : ContinuousOn scalar (ball base radius))
    (hscalarL2 : MemLp scalar 2 (volume.restrict (ball base radius)))
    (derivatives : SpatialIndex → L2D (ball base radius))
    (hderivatives : HasWeakGradOn (ball base radius) scalar (fun i => derivatives i))
    (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (source : SpatialPoint → SpatialPoint)
    (hfluxL2 : MemLp (fun point => coefficient point (vectorOfClasses derivatives point) +
      CompactFlatHessian.dirichletReflectedVector normal source point) 2
      (volume.restrict (ball base radius)))
    (hsourceL2 : MemLp (CompactFlatHessian.dirichletReflectedVector normal source) 2
      (volume.restrict (ball base radius)))
    (hweak : ∀ test : SpatialPoint → ℝ, IsTestFn (ball base radius) test →
      (∫ point in ball base radius, inner ℝ
        (coefficient point (vectorOfClasses derivatives point) +
          CompactFlatHessian.dirichletReflectedVector normal source point) (gradient test point)) = 0)
    (hsymmetric : ∀ point ∈ ball base radius,
      (coefficient point : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric)
    (hcoercive : ∀ point ∈ ball base radius, ∃ ellipticity > (0 : ℝ),
      ∀ vector : SpatialPoint,
        ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient point vector) vector)
    (coefficientConstant sourceConstant exponent : ℝ≥0) (hexponent : 0 < exponent)
    (hcoefficientHolder : HolderOnWith coefficientConstant exponent coefficient (ball base radius))
    (hsourceHolder : HolderOnWith sourceConstant exponent source
      (ball base radius ∩ {point : SpatialPoint | 0 ≤ point normal})) :
    ContDiffOn ℝ 1 scalar (ball base radius) := by
  let graph : H1amb (ball base radius) := WithLp.toLp 2
    (Fin.cons (hscalarL2.toLp scalar) fun row => (Lp.memLp (derivatives row)).toLp (derivatives row))
  have hgraph : graph ∈ W12 (ball base radius) :=
    EllipticPdes.Extension.mem_W12_of_hasWeakGradOn hscalarL2
      (fun row => Lp.memLp (derivatives row)) hderivatives
  have hvalue : (graph 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base radius)] scalar :=
    hscalarL2.coeFn_toLp
  have hderivativeEqual (row : SpatialIndex) :
      (graph row.succ : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base radius)] derivatives row :=
    (Lp.memLp (derivatives row)).coeFn_toLp
  have hgradientEqual : vectorOfClasses (fun row => graph row.succ) = vectorOfClasses derivatives := by
    apply Lp.ext
    filter_upwards [vectorOfClasses_ae (fun row => graph row.succ), vectorOfClasses_ae derivatives,
      ae_all_iff.mpr hderivativeEqual] with point hnew hold hrows
    rw [hnew, hold]
    ext row
    exact hrows row
  let flux := hfluxL2.toLp (fun point => coefficient point (vectorOfClasses derivatives point) +
    CompactFlatHessian.dirichletReflectedVector normal source point)
  let forcing := hsourceL2.neg.toLp (fun point => -CompactFlatHessian.dirichletReflectedVector normal source point)
  have hnegativeSource : CompactFlatHessian.dirichletReflectedVector normal (fun point => -source point) =
      fun point => -CompactFlatHessian.dirichletReflectedVector normal source point := by
    funext point
    ext row
    by_cases hpoint : 0 ≤ point normal
    · simp only [CompactFlatHessian.dirichletReflectedVector, PiLp.toLp_apply, PiLp.neg_apply,
        NeumannReflection.signedExtension_of_nonneg normal _ _ hpoint]
    · simp only [CompactFlatHessian.dirichletReflectedVector, PiLp.toLp_apply, PiLp.neg_apply,
        NeumannReflection.signedExtension_of_neg normal _ _ (lt_of_not_ge hpoint), mul_neg]
  have hforcing : forcing =ᵐ[volume.restrict (ball base radius)]
      CompactFlatHessian.dirichletReflectedVector normal (fun point => -source point) := by
    rw [hnegativeSource]
    exact hsourceL2.neg.coeFn_toLp
  have hflux : flux =ᵐ[volume.restrict (ball base radius)] fun point =>
      coefficient point (vectorOfClasses (fun row => graph row.succ) point) - forcing point := by
    filter_upwards [hfluxL2.coeFn_toLp, hsourceL2.neg.coeFn_toLp] with point hfluxPoint hforcingPoint
    change forcing point = -CompactFlatHessian.dirichletReflectedVector normal source point at hforcingPoint
    rw [hgradientEqual, hfluxPoint, hforcingPoint, sub_neg_eq_add]
  have htests (test : SpatialPoint → ℝ) (htest : IsTestFn (ball base radius) test) :
      (∫ point in ball base radius, inner ℝ (flux point) (gradient test point)) = 0 := by
    calc
      _ = ∫ point in ball base radius, inner ℝ
          (coefficient point (vectorOfClasses derivatives point) +
            CompactFlatHessian.dirichletReflectedVector normal source point) (gradient test point) :=
        integral_congr_ae (hfluxL2.coeFn_toLp.mono fun point hpoint => by rw [hpoint])
      _ = 0 := hweak test htest
  have hnegativeHolder : HolderOnWith sourceConstant exponent (fun point => -source point)
      (ball base radius ∩ {point : SpatialPoint | 0 ≤ point normal}) := by
    intro first hfirst second hsecond
    simpa only [edist_neg_neg] using hsourceHolder first hfirst second hsecond
  exact contDiffOn_one_of_dirichlet_reflected_forcing normal base hbase radius scalar hscalar
    graph hgraph hvalue coefficient (fun point => -source point) flux forcing hforcing hflux
    (vector_flux_H01_of_tests flux htests) hsymmetric hcoercive
    coefficientConstant sourceConstant exponent hexponent hcoefficientHolder hnegativeHolder

end

end JSPPenrose.NonlinearEvans
