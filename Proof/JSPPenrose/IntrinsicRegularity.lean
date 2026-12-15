module

public import JSPPenrose.IntrinsicConnection
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-!
Regularity of the intrinsic connection is recovered from its scalar products
with smooth local frames. Inverting the frame Gram matrix makes this recovery
independent of any regularity assumption on the section being recovered.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Bundle FiberBundle Manifold Matrix
open scoped Manifold ContDiff Topology BigOperators

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

theorem contMDiffAt_matrix_det {matrix : M → CovariantTensor} {x : M}
    (h : ∀ i j, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun y => matrix y i j) x) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun y => (matrix y).det) x := by
  classical
  simp only [Matrix.det_apply']
  exact ContMDiffAt.sum fun permutation _ =>
    contMDiffAt_const.mul (ContMDiffAt.prod fun i _ => h (permutation i) i)

theorem contMDiffAt_matrix_adjugate_entry {matrix : M → CovariantTensor} {x : M}
    (h : ∀ i j, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun y => matrix y i j) x)
    (i j : SpatialIndex) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun y => (matrix y).adjugate i j) x := by
  simp only [Matrix.adjugate_apply]
  apply contMDiffAt_matrix_det
    (matrix := fun y => (matrix y).updateRow j (Pi.single i (1 : ℝ)))
  intro a b
  by_cases ha : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact contMDiffAt_const
  · simpa only [Matrix.updateRow_ne ha] using h a b

theorem contMDiffAt_matrix_inverse_entry {matrix : M → CovariantTensor} {x : M}
    (h : ∀ i j, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun y => matrix y i j) x)
    (hdet : (matrix x).det ≠ 0) (i j : SpatialIndex) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun y => (matrix y)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact ((contMDiffAt_matrix_det h).inv₀ hdet).mul
    (contMDiffAt_matrix_adjugate_entry h i j)

namespace SmoothInitialData

variable [IsManifold (𝓡∂ 3) ∞ M]

def frameGram (data : SmoothInitialData M) (frame : SpatialIndex → SpatialVectorField M)
    (x : M) : CovariantTensor :=
  fun i j => data.metric.inner x (frame i x) (frame j x)

theorem frameGram_det_ne_zero (data : SmoothInitialData M)
    {frame : SpatialIndex → SpatialVectorField M} {domain : Set M}
    (hframe : IsLocalFrameOn (𝓡∂ 3) SpatialPoint ∞ frame domain)
    {x : M} (hx : x ∈ domain) : (data.frameGram frame x).det ≠ 0 := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  change (Matrix.gram ℝ (fun i => frame i x)).det ≠ 0
  exact (Matrix.det_gram_ne_zero_iff_linearIndependent).mpr (hframe.linearIndependent hx)

theorem frameCoefficients_eq_inverse_gram (data : SmoothInitialData M)
    {frame : SpatialIndex → SpatialVectorField M} {domain : Set M}
    (hframe : IsLocalFrameOn (𝓡∂ 3) SpatialPoint ∞ frame domain)
    {x : M} (hx : x ∈ domain) (sectionField : SpatialVectorField M) :
    (fun i => hframe.coeff i x (sectionField x)) =
      (data.frameGram frame x)⁻¹ *ᵥ
        (fun i => data.metric.inner x (sectionField x) (frame i x)) := by
  classical
  have hcomponents : (fun i => data.metric.inner x (sectionField x) (frame i x)) =
      data.frameGram frame x *ᵥ (fun i => hframe.coeff i x (sectionField x)) := by
    funext i
    change data.metric.inner x (sectionField x) (frame i x) =
      ∑ j, data.frameGram frame x i j * hframe.coeff j x (sectionField x)
    conv_lhs => rw [hframe.coeff_sum_eq sectionField hx]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [frameGram, data.metric.symm x (frame j x) (frame i x)]
    ring
  rw [hcomponents, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (data.frameGram_det_ne_zero hframe hx)),
    Matrix.one_mulVec]

theorem section_smooth_of_metric_pairings (data : SmoothInitialData M)
    {frame : SpatialIndex → SpatialVectorField M} {domain : Set M}
    (hframe : IsLocalFrameOn (𝓡∂ 3) SpatialPoint ∞ frame domain)
    (hdomain : IsOpen domain) {x : M} (hx : x ∈ domain)
    (sectionField : SpatialVectorField M)
    (hpairing : ∀ i, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
      (fun y => data.metric.inner y (sectionField y) (frame i y)) x) :
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (sectionField y)) x := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint
      (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  have hgram : ∀ i j, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
      (fun y => data.frameGram frame y i j) x := by
    intro i j
    exact (hframe.contMDiffAt hdomain hx i).inner_bundle
      (hframe.contMDiffAt hdomain hx j)
  apply hframe.contMDiffAt_of_coeff _ (hdomain.mem_nhds hx)
  intro i
  have hsum : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
      (fun y => ∑ j, (data.frameGram frame y)⁻¹ i j *
        data.metric.inner y (sectionField y) (frame j y)) x :=
    ContMDiffAt.sum fun j _ =>
      (contMDiffAt_matrix_inverse_entry hgram (data.frameGram_det_ne_zero hframe hx) i j).mul
        (hpairing j)
  apply hsum.congr_of_eventuallyEq
  filter_upwards [hdomain.mem_nhds hx] with y hy
  exact congrFun (data.frameCoefficients_eq_inverse_gram hframe hy sectionField) i

def koszulExpression (data : SmoothInitialData M) (X Y Z : SpatialVectorField M)
    (x : M) : ℝ :=
  (mvfderiv (I := 𝓡∂ 3) (fun y => data.metric.inner y (Y y) (Z y)) x (X x) +
    mvfderiv (I := 𝓡∂ 3) (fun y => data.metric.inner y (Z y) (X y)) x (Y x) -
    mvfderiv (I := 𝓡∂ 3) (fun y => data.metric.inner y (X y) (Y y)) x (Z x) -
    data.metric.inner x (Y x) (VectorField.mlieBracket (𝓡∂ 3) X Z x) -
    data.metric.inner x (Z x) (VectorField.mlieBracket (𝓡∂ 3) Y X x) +
    data.metric.inner x (X x) (VectorField.mlieBracket (𝓡∂ 3) Z Y x)) / 2

theorem connection_pairing_eq_koszul (data : SmoothInitialData M)
    {X Y Z : SpatialVectorField M} {x : M}
    (hX : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun y => TotalSpace.mk' SpatialPoint y (X y)) x)
    (hY : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun y => TotalSpace.mk' SpatialPoint y (Y y)) x)
    (hZ : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun y => TotalSpace.mk' SpatialPoint y (Z y)) x) :
    data.metric.inner x (data.connection Y x (X x)) (Z x) =
      data.koszulExpression X Y Z x := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint
      (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  exact CovariantDerivative.IsLeviCivitaConnection.apply_eq (𝓡∂ 3)
    data.connection_isLeviCivita hX hY hZ

theorem koszulExpression_smooth (data : SmoothInitialData M)
    {X Y Z : SpatialVectorField M} {x : M}
    (hX : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (X y)) x)
    (hY : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (Y y)) x)
    (hZ : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (Z y)) x) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (data.koszulExpression X Y Z) x := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint
      (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  let : IsManifold (𝓡∂ 3) (minSmoothness ℝ 2) M := by
    simpa using (inferInstance : IsManifold (𝓡∂ 3) 2 M)
  let : IsManifold (𝓡∂ 3) ((∞ : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡∂ 3) ∞ M)
  have hfirst := (hY.inner_bundle hZ).mvfderiv hX (by simp)
  have hsecond := (hZ.inner_bundle hX).mvfderiv hY (by simp)
  have hthird := (hX.inner_bundle hY).mvfderiv hZ (by simp)
  have hfourth := hY.inner_bundle (hX.mlieBracket_vectorField hZ (by simp))
  have hfifth := hZ.inner_bundle (hY.mlieBracket_vectorField hX (by simp))
  have hsixth := hX.inner_bundle (hZ.mlieBracket_vectorField hY (by simp))
  exact (((((hfirst.add hsecond).sub hthird).sub hfourth).sub hfifth).add hsixth).div_const 2

theorem connection_pairing_smooth (data : SmoothInitialData M)
    {X Y Z : SpatialVectorField M} {x : M}
    (hX : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (X y)) x)
    (hY : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (Y y)) x)
    (hZ : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (Z y)) x) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
      (fun y => data.metric.inner y (data.connection Y y (X y)) (Z y)) x := by
  have hXone := hX.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  have hYone := hY.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  have hZone := hZ.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  apply (data.koszulExpression_smooth hX hY hZ).congr_of_eventuallyEq
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hXone,
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hYone,
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hZone] with y hXy hYy hZy
  exact data.connection_pairing_eq_koszul
    (hXy.mdifferentiableAt (by simp)) (hYy.mdifferentiableAt (by simp))
    (hZy.mdifferentiableAt (by simp))

theorem connection_apply_smooth (data : SmoothInitialData M)
    {X Y : SpatialVectorField M} {x : M}
    (hX : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (X y)) x)
    (hY : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (Y y)) x) :
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (data.connection Y y (X y))) x := by
  let trivialization := trivializationAt SpatialPoint (SpatialTangent : M → Type _) x
  let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
  have hframe := trivialization.isLocalFrameOn_localFrame_baseSet (𝓡∂ 3) ∞ basis
  have hx : x ∈ trivialization.baseSet := mem_baseSet_trivializationAt SpatialPoint _ x
  apply data.section_smooth_of_metric_pairings hframe trivialization.open_baseSet hx
  intro i
  exact data.connection_pairing_smooth hX hY
    (hframe.contMDiffAt trivialization.open_baseSet hx i)

end SmoothInitialData

end

end JSPPenrose
