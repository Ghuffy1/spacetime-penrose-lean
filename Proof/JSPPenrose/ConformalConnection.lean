module

public import JSPPenrose.ConformalContractions

/-!
The metric connection under the conformal change `g ↦ u⁴ g`.
The proof compares the two Koszul identities on differentiable fields.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle FiberBundle Manifold
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem connection_pairing_koszul (data : SmoothInitialData M)
    {X Y Z : SpatialVectorField M} {point : M}
    (hX : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun x => TotalSpace.mk' SpatialPoint x (X x)) point)
    (hY : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun x => TotalSpace.mk' SpatialPoint x (Y x)) point)
    (hZ : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun x => TotalSpace.mk' SpatialPoint x (Z x)) point) :
    data.metric.inner point (data.connection Y point (X point)) (Z point) =
      (mvfderiv (I := 𝓡∂ 3) (fun x => data.metric.inner x (Y x) (Z x)) point (X point) +
        mvfderiv (I := 𝓡∂ 3) (fun x => data.metric.inner x (Z x) (X x)) point (Y point) -
        mvfderiv (I := 𝓡∂ 3) (fun x => data.metric.inner x (X x) (Y x)) point (Z point) -
        data.metric.inner point (Y point) (VectorField.mlieBracket (𝓡∂ 3) X Z point) -
        data.metric.inner point (Z point) (VectorField.mlieBracket (𝓡∂ 3) Y X point) +
        data.metric.inner point (X point) (VectorField.mlieBracket (𝓡∂ 3) Z Y point)) / 2 := by
  exact data.connection_pairing_eq_koszul hX hY hZ

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem scalarFourthPower_derivative {function : M → ℝ} {point : M}
    (hsmooth : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function point)
    (direction : SpatialTangent point) :
    mvfderiv (I := 𝓡∂ 3) (fun x => function x ^ 4) point direction =
      4 * function point ^ 3 * mvfderiv (I := 𝓡∂ 3) function point direction := by
  have hsquare := hsmooth.mul hsmooth
  change MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ)
    (fun x => function x * function x) point at hsquare
  rw [show (fun x => function x ^ 4) =
    (fun x => (function x * function x) * (function x * function x)) by funext x; ring]
  rw [mvfderiv_fun_mul hsquare hsquare]
  simp only [add_apply, smul_apply, smul_eq_mul, mvfderiv_fun_mul hsmooth hsmooth]
  ring

theorem conformal_metric_pairing_derivative (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point)
    {X Y : SpatialVectorField M} {point : M}
    (hX : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun x => TotalSpace.mk' SpatialPoint x (X x)) point)
    (hY : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun x => TotalSpace.mk' SpatialPoint x (Y x)) point)
    (direction : SpatialTangent point) :
    mvfderiv (I := 𝓡∂ 3)
        (fun x => (data.conformal factor hsmooth hpositive).metric.inner x (X x) (Y x)) point direction =
      factor point ^ 4 * mvfderiv (I := 𝓡∂ 3) (fun x => data.metric.inner x (X x) (Y x)) point direction +
        4 * factor point ^ 3 * mvfderiv (I := 𝓡∂ 3) factor point direction *
          data.metric.inner point (X point) (Y point) := by
  have hinner := tensorEvaluation_mdifferentiableAt
    (data.metric.contMDiff.mdifferentiableAt (by simp)) hX hY
  have hfactor := hsmooth.mdifferentiableAt (x := point) (by simp)
  have hpower : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun x => factor x ^ 4) point :=
    hfactor.pow 4
  change mvfderiv (I := 𝓡∂ 3)
    (fun x => factor x ^ 4 * data.metric.inner x (X x) (Y x)) point direction = _
  rw [mvfderiv_fun_mul hpower hinner]
  simp only [add_apply, smul_apply, smul_eq_mul, scalarFourthPower_derivative hfactor]
  ring

theorem conformal_connection_on_fields (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point)
    {X Y : SpatialVectorField M} {point : M}
    (hX : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun x => TotalSpace.mk' SpatialPoint x (X x)) point)
    (hY : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun x => TotalSpace.mk' SpatialPoint x (Y x)) point) :
    (data.conformal factor hsmooth hpositive).connection Y point (X point) =
      data.connection Y point (X point) + (2 * (factor point)⁻¹) •
        (mvfderiv (I := 𝓡∂ 3) factor point (X point) • Y point +
          mvfderiv (I := 𝓡∂ 3) factor point (Y point) • X point -
          data.metric.inner point (X point) (Y point) • data.gradient factor point) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  apply injective_inner_mdifferentiableAt_section (𝓡∂ 3) SpatialPoint
    (SpatialTangent : M → Type _) point
  funext Z hZ
  have horiginal := data.connection_pairing_koszul hX hY hZ
  have htransformed := (data.conformal factor hsmooth hpositive).connection_pairing_koszul hX hY hZ
  rw [data.conformal_metric_pairing_derivative factor hsmooth hpositive hY hZ,
    data.conformal_metric_pairing_derivative factor hsmooth hpositive hZ hX,
    data.conformal_metric_pairing_derivative factor hsmooth hpositive hX hY] at htransformed
  simp only [data.conformal_metric_inner] at htransformed
  rw [data.metric.symm point (Z point) (X point)] at htransformed
  have hscaled : factor point ^ 4 *
      (data.metric.inner point
          ((data.conformal factor hsmooth hpositive).connection Y point (X point)) (Z point) -
        data.metric.inner point (data.connection Y point (X point)) (Z point)) =
      2 * factor point ^ 3 *
        (mvfderiv (I := 𝓡∂ 3) factor point (X point) * data.metric.inner point (Y point) (Z point) +
          mvfderiv (I := 𝓡∂ 3) factor point (Y point) * data.metric.inner point (X point) (Z point) -
          mvfderiv (I := 𝓡∂ 3) factor point (Z point) * data.metric.inner point (X point) (Y point)) := by
    linear_combination htransformed - factor point ^ 4 * horiginal
  have hcancelled : factor point *
      (data.metric.inner point
          ((data.conformal factor hsmooth hpositive).connection Y point (X point)) (Z point) -
        data.metric.inner point (data.connection Y point (X point)) (Z point)) =
      2 * (mvfderiv (I := 𝓡∂ 3) factor point (X point) * data.metric.inner point (Y point) (Z point) +
        mvfderiv (I := 𝓡∂ 3) factor point (Y point) * data.metric.inner point (X point) (Z point) -
        mvfderiv (I := 𝓡∂ 3) factor point (Z point) * data.metric.inner point (X point) (Y point)) := by
    apply mul_left_cancel₀ (pow_ne_zero 3 (hpositive point).ne')
    calc
      _ = factor point ^ 4 *
          (data.metric.inner point
              ((data.conformal factor hsmooth hpositive).connection Y point (X point)) (Z point) -
            data.metric.inner point (data.connection Y point (X point)) (Z point)) := by ring
      _ = _ := hscaled
      _ = _ := by ring
  change data.metric.inner point
      ((data.conformal factor hsmooth hpositive).connection Y point (X point)) (Z point) =
    data.metric.inner point
      (data.connection Y point (X point) + (2 * (factor point)⁻¹) •
        (mvfderiv (I := 𝓡∂ 3) factor point (X point) • Y point +
          mvfderiv (I := 𝓡∂ 3) factor point (Y point) • X point -
          data.metric.inner point (X point) (Y point) • data.gradient factor point)) (Z point)
  simp only [map_add, add_apply, map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul,
    data.gradient_pairing]
  field_simp [(hpositive point).ne']
  linear_combination hcancelled

theorem conformal_connection_apply (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point)
    {Y : SpatialVectorField M} {point : M}
    (hY : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun x => TotalSpace.mk' SpatialPoint x (Y x)) point)
    (direction : SpatialTangent point) :
    (data.conformal factor hsmooth hpositive).connection Y point direction =
      data.connection Y point direction + (2 * (factor point)⁻¹) •
        (mvfderiv (I := 𝓡∂ 3) factor point direction • Y point +
          mvfderiv (I := 𝓡∂ 3) factor point (Y point) • direction -
          data.metric.inner point direction (Y point) • data.gradient factor point) := by
  simpa only [extend_apply_self] using data.conformal_connection_on_fields factor hsmooth hpositive
    (mdifferentiableAt_extend (𝓡∂ 3) SpatialPoint direction) hY

end

end JSPPenrose.SmoothInitialData
