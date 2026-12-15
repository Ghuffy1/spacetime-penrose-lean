module

public import JSPPenrose.ConformalCurvatureContraction

/-!
The scalar-curvature transformation for the actual conformal metric in
three dimensions. Both traces are computed in the original orthonormal
basis, using the previously proved inverse-metric transformation.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle FiberBundle Manifold Module
open scoped BigOperators Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem conformal_ricciValue_eq_sum (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (point : M) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    ∀ {ι : Type*} [Fintype ι] (basis : OrthonormalBasis ι ℝ (SpatialTangent point))
      (first second : SpatialTangent point),
      (data.conformal factor hsmooth hpositive).ricciValue point first second =
        ∑ i, data.metric.inner point (basis i)
          ((data.conformal factor hsmooth hpositive).riemannTensor point (basis i) second first) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  intro ι _ basis first second
  change LinearMap.trace ℝ (SpatialTangent point) _ = _
  rw [LinearMap.trace_eq_sum_inner _ basis]
  rfl

theorem conformal_scalarCurvature_eq_sum (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (point : M) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    ∀ {ι : Type*} [Fintype ι] (basis : OrthonormalBasis ι ℝ (SpatialTangent point)),
      (data.conformal factor hsmooth hpositive).scalarCurvature point =
        (factor point ^ 4)⁻¹ * ∑ j, ∑ i, data.metric.inner point (basis i)
          ((data.conformal factor hsmooth hpositive).riemannTensor point (basis i) (basis j) (basis j)) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  intro ι _ basis
  rw [scalarCurvature, data.conformal_intrinsicTrace factor hsmooth hpositive,
    data.intrinsicTrace_eq_sum _ point basis]
  simp_rw [ricciTensor_apply, data.conformal_ricciValue_eq_sum factor hsmooth hpositive point basis]

theorem conformal_scalarCurvature (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (point : M) :
    (data.conformal factor hsmooth hpositive).scalarCurvature point =
      (factor point ^ 4)⁻¹ *
        (data.scalarCurvature point - 8 * (factor point)⁻¹ * data.laplacian factor point) := by
  classical
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let basis := stdOrthonormalBasis ℝ (SpatialTangent point)
  have hdimension : Module.finrank ℝ (SpatialTangent point) = 3 := by
    change Module.finrank ℝ SpatialPoint = 3
    simp [SpatialPoint]
  let correction := fun i j =>
    (6 * (factor point ^ 2)⁻¹) *
        (mvfderiv (I := 𝓡∂ 3) factor point (basis i) ^ 2 +
          mvfderiv (I := 𝓡∂ 3) factor point (basis j) ^ 2) -
      (2 * (factor point)⁻¹) *
        (data.hessianTensor factor point (basis i) (basis i) +
          data.hessianTensor factor point (basis j) (basis j)) -
      (4 * (factor point ^ 2)⁻¹) *
        mvfderiv (I := 𝓡∂ 3) factor point (data.gradient factor point)
  have hcomponent (i j) :
      data.metric.inner point (basis i)
          ((data.conformal factor hsmooth hpositive).riemannTensor point (basis i) (basis j) (basis j)) =
        data.metric.inner point (basis i) (data.riemannTensor point (basis i) (basis j) (basis j)) +
          if i = j then 0 else correction i j := by
    by_cases hij : i = j
    · subst j
      simp only [data.conformal_riemannTensor factor hsmooth hpositive, add_sub_cancel_right,
        ite_true, add_zero]
    · have horthogonal : data.metric.inner point (basis i) (basis j) = 0 :=
        basis.inner_eq_zero hij
      rw [data.conformal_riemannTensor_sectional factor hsmooth hpositive point
        (basis i) (basis j) (basis.inner_eq_one i) (basis.inner_eq_one j) horthogonal,
        ite_eq_right hij]
      dsimp only [correction]
      ring
  have hsum : (∑ j, ∑ i, if i = j then (0 : ℝ) else correction i j) =
      (∑ j, ∑ i, correction i j) - ∑ j, correction j j := by
    calc
      _ = ∑ j, ((∑ i, correction i j) - correction j j) := by
        apply Finset.sum_congr rfl
        intro j _
        calc
          _ = ∑ i, (correction i j - if i = j then correction i j else 0) := by
            apply Finset.sum_congr rfl
            intro i _
            split_ifs <;> simp_all
          _ = _ := by simp [Finset.sum_sub_distrib]
      _ = _ := Finset.sum_sub_distrib _ _
  have hgradient : (∑ i, mvfderiv (I := 𝓡∂ 3) factor point (basis i) ^ 2) =
      mvfderiv (I := 𝓡∂ 3) factor point (data.gradient factor point) := by
    rw [data.gradient_eq_sum factor point basis]
    simp only [map_sum, map_smul, smul_eq_mul, pow_two]
  rw [data.conformal_scalarCurvature_eq_sum factor hsmooth hpositive point basis]
  simp_rw [hcomponent]
  simp only [Finset.sum_add_distrib]
  rw [← data.scalarCurvature_eq_sum point basis, hsum]
  simp only [correction, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin, hdimension]
  rw [hgradient, ← data.laplacian_eq_sum factor point basis]
  ring

theorem conformal_scalarCurvature_weighted (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (point : M) :
    factor point ^ 5 * (data.conformal factor hsmooth hpositive).scalarCurvature point =
      factor point * data.scalarCurvature point - 8 * data.laplacian factor point := by
  rw [data.conformal_scalarCurvature factor hsmooth hpositive]
  field_simp [(hpositive point).ne']

theorem conformal_intrinsicEnergyDensity (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (point : M) :
    (data.conformal factor hsmooth hpositive).intrinsicEnergyDensity point =
      (factor point ^ 4)⁻¹ *
        (data.intrinsicEnergyDensity point - 4 * (factor point)⁻¹ * data.laplacian factor point) := by
  rw [data.conformal_energyDensity_decomposition factor hsmooth hpositive,
    data.conformal_scalarCurvature factor hsmooth hpositive]
  ring

theorem conformal_intrinsicEnergyDensity_weighted (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (point : M) :
    factor point ^ 5 * (data.conformal factor hsmooth hpositive).intrinsicEnergyDensity point =
      factor point * data.intrinsicEnergyDensity point - 4 * data.laplacian factor point := by
  rw [data.conformal_intrinsicEnergyDensity factor hsmooth hpositive]
  field_simp [(hpositive point).ne']

end

end JSPPenrose.SmoothInitialData
