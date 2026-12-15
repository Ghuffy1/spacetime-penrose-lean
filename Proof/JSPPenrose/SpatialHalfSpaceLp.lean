module
public import JSPPenrose.HalfSpaceLpEstimate
public import Mathlib.Analysis.InnerProductSpace.PiL2
import all JSPPenrose.LocalAxialRotation

@[expose] public section
noncomputable section
namespace JSPPenrose.CompactFlatHessian
open Set Filter MeasureTheory TopologicalSpace TauCeti InnerProductSpace Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff Matrix
open EllipticPdes.Sobolev EllipticPdes.Regularity
set_option backward.isDefEq.respectTransparency false
abbrev BoundaryTangent := EuclideanSpace ℝ (Fin 2)
abbrev SplitSpace := WithLp 2 (ℝ × BoundaryTangent)

/-- Orthogonally split the normal coordinate of the original three-dimensional chart. -/
def spatialNormalSplit : SpatialPoint ≃ₗᵢ[ℝ] SplitSpace where
  toFun x := WithLp.toLp 2 (x 0,WithLp.toLp 2 ![x 1,x 2])
  invFun y := WithLp.toLp 2 ![y.fst,y.snd 0,y.snd 1]
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · rfl
    · apply PiLp.ext
      intro j
      fin_cases j <;> rfl
  map_smul' a x := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · rfl
    · apply PiLp.ext
      intro j
      fin_cases j <;> rfl
  left_inv x := by ext j; fin_cases j <;> rfl
  right_inv y := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · rfl
    · apply PiLp.ext
      intro j
      fin_cases j <;> rfl
  norm_map' x := by
    change ‖WithLp.toLp 2 (x 0,(WithLp.toLp 2 ![x 1,x 2] : BoundaryTangent))‖=‖x‖
    simp [WithLp.prod_norm_eq_of_L2,EuclideanSpace.norm_eq,Fin.sum_univ_two,Fin.sum_univ_three,add_assoc,
      Real.sq_sqrt (add_nonneg (sq_nonneg (x 1)) (sq_nonneg (x 2)))]

private theorem trace_matrix_hessian (A : CovariantTensor) (u : SpatialPoint → ℝ) (x : SpatialPoint)
    (hu : ContDiffAt ℝ 2 u x) :
    traceCLM ℝ SpatialPoint ((Elliptic.matrixCLM A) ∘L hessianOperator u x) =
      -principalValue (fun _ => A) u x := by
  rw [traceCLM_apply, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun SpatialIndex ℝ)]
  unfold principalValue
  rw [neg_neg]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm]
  change inner ℝ (Elliptic.matrixCLM A (hessianOperator u x (EuclideanSpace.basisFun SpatialIndex ℝ i))) (EuclideanSpace.basisFun SpatialIndex ℝ i) = _
  rw [EuclideanSpace.inner_basisFun_real, Elliptic.matrixCLM_apply]
  apply Finset.sum_congr rfl
  intro j _
  have h := inner_hessianOperator_left u x (EuclideanSpace.basisFun SpatialIndex ℝ i) (EuclideanSpace.basisFun SpatialIndex ℝ j)
  rw [EuclideanSpace.inner_basisFun_real] at h
  rw [h]
  change _= A i j*partialDerivative i (partialDerivative j u) x
  rw [Elliptic.secondPartial_eq_fderiv_fderiv hu]
  simp [spatialDirection,EuclideanSpace.basisFun_apply]

private theorem hessian_orthogonal_comp {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (e : V ≃ₗᵢ[ℝ] W) (u : W → ℝ) (x : V) (hu : ContDiff ℝ 2 u) :
    hessianOperator (u ∘ e) x = e.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      (hessianOperator u (e x) ∘L e.toContinuousLinearEquiv.toContinuousLinearMap) := by
  ext v : 1
  apply ext_inner_right ℝ
  intro w
  rw [inner_hessianOperator_left]
  change _ = inner ℝ (e.symm (hessianOperator u (e x) (e v))) w
  rw [← e.inner_map_map, e.apply_symm_apply, inner_hessianOperator_left]
  have h := e.toContinuousLinearEquiv.toContinuousLinearMap.iteratedFDeriv_comp_right hu x (i:=2) (by norm_num)
  have h' := congrArg (fun L => L ![v,w]) h
  have he : (e.toContinuousLinearEquiv.toContinuousLinearMap : V → W) = e := rfl
  simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    Fin.isValue,Matrix.cons_val_fin_one,he] using h'

def spatialPositiveSide (a : ℝ) : Set SpatialPoint := {x | a < x 0}

private theorem spatial_side_measurable (a : ℝ) : MeasurableSet (spatialPositiveSide a) :=
  isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0) |>.measurableSet

/-- Half-space estimate in the original coordinates and for their original scalar
nondivergence operator. Boundary vanishing is pointwise on the normal plane. -/
theorem compact_spatial_halfspace_lp {p : ℝ≥0∞} [Fact (1≤p)] (hp : 1<p) (hp' : p≠⊤) :
    ∃ C : ℝ≥0, ∃ δ > (0:ℝ), ∀ (a : ℝ) (A₀ : CovariantTensor) (ell : ℝ), 0<ell →
      (∀ v : SpatialPoint, ell*‖v‖^2 ≤ A₀.toQuadraticForm' v.ofLp) →
      ∀ (A : TensorField) (K : Set SpatialPoint) (u : SpatialPoint → ℝ), IsCompact K →
      ContDiff ℝ 2 u → tsupport u ⊆ K → (∀ y : SpatialPoint, y 0=a → u y=0) →
      (∀ y ∈ spatialPositiveSide a, y∈K → ‖Elliptic.matrixCLM (A y)-Elliptic.matrixCLM A₀‖ ≤ δ*ell) →
      let μ := (volume : Measure SpatialPoint).restrict (spatialPositiveSide a)
      MemLp (principalValue A u) p μ →
      lpNorm (iteratedFDeriv ℝ 2 u) p μ ≤ ((C:ℝ)/ell) * lpNorm (principalValue A u) p μ := by
  obtain ⟨C,δ,hδ,hCZ⟩ := compact_c2_halfspace_lp (E:=BoundaryTangent) hp hp'
  refine ⟨C,δ,hδ,?_⟩
  intro a A₀ ell hell hA A K u hK hu hs hz hnear μ hsrc
  let e := spatialNormalSplit
  let v := u ∘ e.symm
  let B := fun y : SplitSpace => e.conjStarAlgEquiv (Elliptic.matrixCLM (A (e.symm y)))
  let B₀ := e.conjStarAlgEquiv (Elliptic.matrixCLM A₀)
  let Ω := normalHalfSpace (E:=BoundaryTangent) a
  let ν := (volume : Measure SplitSpace).restrict (Ω : Set SplitSpace)
  have hpre : e.symm ⁻¹' spatialPositiveSide a = (Ω : Set SplitSpace) := by
    ext y
    change (a < y.fst) ↔ y ∈ normalHalfSpace (E:=BoundaryTangent) a
    simp
  have hmp : MeasurePreserving e.symm ν μ := by
    have h := e.symm.measurePreserving.restrict_preimage (spatial_side_measurable a)
    rwa [hpre] at h
  have hcoer (y : SplitSpace) : ell*‖y‖^2 ≤ inner ℝ (B₀ y) y := by
    have hb := hA (e.symm y)
    rw [e.symm.norm_map] at hb
    have hform (z : SpatialPoint) : A₀.toQuadraticForm' z.ofLp = z.ofLp ⬝ᵥ A₀ *ᵥ z.ofLp := by
      simp [Matrix.toQuadraticForm',Matrix.toLinearMap₂'_apply']
    rw [hform] at hb
    change _ ≤ inner ℝ (e ((Elliptic.matrixCLM A₀) (e.symm y))) y
    rw [← e.symm.inner_map_map, e.symm_apply_apply,real_inner_comm,Elliptic.matrixCLM,Matrix.inner_toEuclideanCLM]
    exact hb
  have hv : ContDiff ℝ 2 v := hu.comp e.symm.toContinuousLinearEquiv.contDiff
  have hs' : tsupport v ⊆ e '' K := by
    apply closure_minimal _ (hK.image e.continuous).isClosed
    intro y hy
    exact ⟨e.symm y,hs (subset_tsupport u hy),e.apply_symm_apply _⟩
  have hsrc' (y : SplitSpace) : traceCLM ℝ SplitSpace (B y ∘L hessianOperator v y) = -principalValue A u (e.symm y) := by
    have hH : hessianOperator v y = e.conjStarAlgEquiv (hessianOperator u (e.symm y)) :=
      hessian_orthogonal_comp e.symm u y hu
    rw [hH]
    change traceCLM ℝ SplitSpace ((e.conjStarAlgEquiv (Elliptic.matrixCLM (A (e.symm y)))) *
      (e.conjStarAlgEquiv (hessianOperator u (e.symm y)))) = _
    rw [←map_mul,traceCLM_apply]
    have ht := LinearMap.trace_conj' ((Elliptic.matrixCLM (A (e.symm y)) ∘L hessianOperator u (e.symm y)).toLinearMap) e.toLinearEquiv
    have ht' := trace_matrix_hessian (A (e.symm y)) u (e.symm y) hu.contDiffAt
    rw [traceCLM_apply] at ht'
    exact ht.trans ht'
  have hbnear : ∀ᵐ y ∂ν, y∈e '' K → ‖B y-B₀‖ ≤ δ*ell := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy hyK
    obtain ⟨x,hx,rfl⟩ := hyK
    have hxO : x∈spatialPositiveSide a := by
      have : e x ∈ e.symm ⁻¹' spatialPositiveSide a := hpre.symm ▸ hy
      simpa using this
    change ‖e.conjStarAlgEquiv _-e.conjStarAlgEquiv _‖ ≤ _
    rw [←map_sub]
    apply le_trans _ (hnear x hxO hx)
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro z
    rw [e.conjStarAlgEquiv_apply_apply, e.norm_map, e.symm_apply_apply]
    simpa only [e.symm.norm_map] using ((Elliptic.matrixCLM (A x))-(Elliptic.matrixCLM A₀)).le_opNorm (e.symm z)
  have hS : (fun y => traceCLM ℝ SplitSpace (B y ∘L hessianOperator v y)) =
      (-(principalValue A u)) ∘ e.symm := funext hsrc'
  have hS' := hsrc.neg.comp_measurePreserving hmp
  have hb := hCZ a B₀ ell hell hcoer B (e '' K) v (hK.image e.continuous) hv hs' (fun y => hz _ rfl) hbnear (hS.symm ▸ hS')
  change lpNorm (iteratedFDeriv ℝ 2 v) p ν ≤ ((C:ℝ)/ell)*lpNorm _ p ν at hb
  rw [hS] at hb
  have hSvol : lpNorm ((-(principalValue A u)) ∘ e.symm) p ν = lpNorm (principalValue A u) p μ := by
    rw [lpNorm, eLpNorm_comp_measurePreserving hsrc.neg.aestronglyMeasurable hmp,eLpNorm_neg]; rfl
  have hHvol : lpNorm (iteratedFDeriv ℝ 2 v) p ν = lpNorm (iteratedFDeriv ℝ 2 u) p μ := by
    have hm := (hu.continuous_iteratedFDeriv (m:=2) (by norm_num)).aestronglyMeasurable (μ:=μ)
    rw [lpNorm,lpNorm,←eLpNorm_comp_measurePreserving hm hmp]
    congr 1
    apply eLpNorm_congr_norm_ae (hv.continuous_iteratedFDeriv (by norm_num)).aestronglyMeasurable (hm.comp_measurePreserving hmp)
    exact ae_of_all _ fun y => e.symm.norm_iteratedFDeriv_comp_right u y 2
  rwa [hSvol,hHvol] at hb
end JSPPenrose.CompactFlatHessian
