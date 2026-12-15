module

public import JSPPenrose.ConformalConnectionDerivative

/-!
Curvature of the conformally changed connection. The identity includes
the covariant derivative and quadratic terms of the connection difference.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle FiberBundle Filter Manifold
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem conformal_covariantDerivative_eventually_eq (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (X : SpatialVectorField M)
    {Y : SpatialVectorField M} {point : M}
    (hY : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 1
      (fun x => TotalSpace.mk' SpatialPoint x (Y x)) point) :
    (data.conformal factor hsmooth hpositive).covariantDerivative X Y =ᶠ[𝓝 point]
      (data.covariantDerivative X Y + fun x => data.conformalConnectionTensor factor x (X x) (Y x)) := by
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hY] with x hx
  exact data.conformal_connection_eq_add_tensor factor hsmooth hpositive
    (hx.mdifferentiableAt (by simp)) (X x)

theorem conformal_curvatureOnFields (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) {X Y Z : SpatialVectorField M} {point : M}
    (hX : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => TotalSpace.mk' SpatialPoint x (X x)) point)
    (hY : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => TotalSpace.mk' SpatialPoint x (Y x)) point)
    (hZ : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => TotalSpace.mk' SpatialPoint x (Z x)) point) :
    (data.conformal factor hsmooth hpositive).curvatureOnFields X Y Z point =
      data.curvatureOnFields X Y Z point +
        data.conformalConnectionDerivative factor point (X point) (Y point) (Z point) -
        data.conformalConnectionDerivative factor point (Y point) (X point) (Z point) +
        data.conformalConnectionTensor factor point (X point)
          (data.conformalConnectionTensor factor point (Y point) (Z point)) -
        data.conformalConnectionTensor factor point (Y point)
          (data.conformalConnectionTensor factor point (X point) (Z point)) := by
  let transformed := data.conformal factor hsmooth hpositive
  have hsecond (U V : SpatialVectorField M)
      (hV : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
        (fun x => TotalSpace.mk' SpatialPoint x (V x)) point) :
      transformed.covariantDerivative U (transformed.covariantDerivative V Z) point =
        data.covariantDerivative U (data.covariantDerivative V Z) point +
          data.conformalConnectionTensor factor point (data.connection V point (U point)) (Z point) +
          data.conformalConnectionTensor factor point (V point) (data.connection Z point (U point)) +
          data.conformalConnectionDerivative factor point (U point) (V point) (Z point) +
          data.conformalConnectionTensor factor point (U point)
            (data.covariantDerivative V Z point +
              data.conformalConnectionTensor factor point (V point) (Z point)) := by
    have hold := data.connection_apply_smooth hV hZ
    have hnew := transformed.connection_apply_smooth hV hZ
    have hcorrection := data.conformalConnectionTensor_smooth factor hsmooth hpositive hV hZ
    have hequal := data.conformal_covariantDerivative_eventually_eq factor hsmooth hpositive V
      (hZ.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp))
    have hvalue : transformed.connection Z point (V point) =
        data.connection Z point (V point) +
          data.conformalConnectionTensor factor point (V point) (Z point) := hequal.self_of_nhds
    have hconnection := data.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hnew.mdifferentiableAt (by simp)) ((hold.add_section hcorrection).mdifferentiableAt (by simp))
      (by simp) hequal
    change (data.conformal factor hsmooth hpositive).connection
      (fun x => transformed.connection Z x (V x)) point (U point) = _
    rw [data.conformal_connection_eq_add_tensor factor hsmooth hpositive
      (hnew.mdifferentiableAt (by simp)), hconnection,
      data.connection.isCovariantDerivativeOnUniv.add
        (hold.mdifferentiableAt (by simp)) (hcorrection.mdifferentiableAt (by simp))]
    simp only [add_apply]
    rw [data.connection_conformalConnectionTensor factor hsmooth hpositive hV hZ,
      hvalue]
    have hbase : data.connection (fun x => data.connection Z x (V x)) point (U point) =
        data.covariantDerivative U (data.covariantDerivative V Z) point := rfl
    rw [hbase]
    abel
  have hlast : transformed.covariantDerivative (VectorField.mlieBracket (𝓡∂ 3) X Y) Z point =
      data.covariantDerivative (VectorField.mlieBracket (𝓡∂ 3) X Y) Z point +
        data.conformalConnectionTensor factor point (VectorField.mlieBracket (𝓡∂ 3) X Y point)
          (Z point) :=
    data.conformal_connection_eq_add_tensor factor hsmooth hpositive
      (hZ.mdifferentiableAt (by simp)) (VectorField.mlieBracket (𝓡∂ 3) X Y point)
  have htorsion := data.connection_torsion_free
    (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))
  change transformed.covariantDerivative X (transformed.covariantDerivative Y Z) point -
      transformed.covariantDerivative Y (transformed.covariantDerivative X Z) point -
      transformed.covariantDerivative (VectorField.mlieBracket (𝓡∂ 3) X Y) Z point = _
  rw [hsecond X Y hY, hsecond Y X hX, hlast, ← htorsion]
  simp only [curvatureOnFields, covariantDerivative, Pi.sub_apply, map_add, map_sub, sub_apply]
  abel

theorem conformal_riemannTensor (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (point : M)
    (first second third : SpatialTangent point) :
    (data.conformal factor hsmooth hpositive).riemannTensor point first second third =
      data.riemannTensor point first second third +
        data.conformalConnectionDerivative factor point first second third -
        data.conformalConnectionDerivative factor point second first third +
        data.conformalConnectionTensor factor point first
          (data.conformalConnectionTensor factor point second third) -
        data.conformalConnectionTensor factor point second
          (data.conformalConnectionTensor factor point first third) := by
  have hfirst := contMDiffAt_extend (𝓡∂ 3) SpatialPoint (k := ∞) first
  have hsecond := contMDiffAt_extend (𝓡∂ 3) SpatialPoint (k := ∞) second
  have hthird := contMDiffAt_extend (𝓡∂ 3) SpatialPoint (k := ∞) third
  have h := data.conformal_curvatureOnFields factor hsmooth hpositive hfirst hsecond hthird
  rw [← (data.conformal factor hsmooth hpositive).riemannTensor_eq hfirst hsecond hthird,
    ← data.riemannTensor_eq hfirst hsecond hthird] at h
  simpa only [extend_apply_self] using h

end

end JSPPenrose.SmoothInitialData
