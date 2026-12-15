module

public import JSPPenrose.EmbeddedSurfaceMetric
public import JSPPenrose.CoordinateContractions
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
The Levi-Civita connection of the actual metric induced on a smooth embedded
surface. Smoothness is obtained from the Koszul formula in smooth local frames.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle FiberBundle Filter Manifold Matrix Set
open scoped BigOperators ContDiff Manifold Topology

abbrev SurfaceVectorField (S : Type*) [TopologicalSpace S] [ChartedSpace SurfacePoint S] :=
  ∀ point : S, SurfaceTangent point

abbrev SurfaceTensorField (S : Type*) [TopologicalSpace S] [ChartedSpace SurfacePoint S] :=
  ∀ point : S, SurfaceTangent point →L[ℝ] SurfaceTangent point →L[ℝ] ℝ

variable {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S]

private theorem surface_matrix_det_smooth {matrix : S → Matrix (Fin 2) (Fin 2) ℝ}
    {point : S}
    (h : ∀ i j, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun x => matrix x i j) point) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun x => (matrix x).det) point := by
  classical
  simp only [Matrix.det_apply']
  exact ContMDiffAt.sum fun permutation _ =>
    contMDiffAt_const.mul (ContMDiffAt.prod fun i _ => h (permutation i) i)

private theorem surface_matrix_adjugate_smooth {matrix : S → Matrix (Fin 2) (Fin 2) ℝ}
    {point : S}
    (h : ∀ i j, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun x => matrix x i j) point)
    (i j : Fin 2) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun x => (matrix x).adjugate i j) point := by
  simp only [Matrix.adjugate_apply]
  apply surface_matrix_det_smooth
    (matrix := fun x => (matrix x).updateRow j (Pi.single i (1 : ℝ)))
  intro a b
  by_cases ha : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact contMDiffAt_const
  · simpa only [Matrix.updateRow_ne ha] using h a b

private theorem surface_matrix_inverse_smooth {matrix : S → Matrix (Fin 2) (Fin 2) ℝ}
    {point : S}
    (h : ∀ i j, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun x => matrix x i j) point)
    (hdet : (matrix point).det ≠ 0) (i j : Fin 2) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun x => (matrix x)⁻¹ i j) point := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact ((surface_matrix_det_smooth h).inv₀ hdet).mul
    (surface_matrix_adjugate_smooth h i j)

namespace EmbeddedSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [IsManifold (𝓡 2) ∞ S]

def surfaceConnection (surface : EmbeddedSurface M S) (data : SmoothInitialData M) :
    CovariantDerivative (𝓡 2) SurfacePoint (SurfaceTangent : S → Type _) :=
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle (𝓡 2) ∞ SurfacePoint
      (SurfaceTangent : S → Type _) :=
    ⟨surface.inducedMetric data, surface.inducedMetric_contMDiff data, fun _ _ _ => rfl⟩
  letI : IsManifold (𝓡 2) 2 S := IsManifold.of_le (I := 𝓡 2) (M := S) (n := ∞) (by simp)
  letI : IsContMDiffRiemannianBundle (𝓡 2) 1 SurfacePoint
      (SurfaceTangent : S → Type _) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  CovariantDerivative.leviCivitaConnection (𝓡 2) S

set_option maxHeartbeats 800000 in
theorem surfaceConnection_isLeviCivita (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) :
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    letI : IsContMDiffRiemannianBundle (𝓡 2) ∞ SurfacePoint
        (SurfaceTangent : S → Type _) :=
      ⟨surface.inducedMetric data, surface.inducedMetric_contMDiff data, fun _ _ _ => rfl⟩
    letI : IsManifold (𝓡 2) 2 S :=
      IsManifold.of_le (I := 𝓡 2) (M := S) (n := ∞) (by simp)
    letI : IsContMDiffRiemannianBundle (𝓡 2) 1 SurfacePoint
        (SurfaceTangent : S → Type _) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    (surface.surfaceConnection data).IsLeviCivitaConnection := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle (𝓡 2) ∞ SurfacePoint
      (SurfaceTangent : S → Type _) :=
    ⟨surface.inducedMetric data, surface.inducedMetric_contMDiff data, fun _ _ _ => rfl⟩
  letI : IsManifold (𝓡 2) 2 S :=
    IsManifold.of_le (I := 𝓡 2) (M := S) (n := ∞) (by simp)
  letI : IsContMDiffRiemannianBundle (𝓡 2) 1 SurfacePoint
      (SurfaceTangent : S → Type _) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  change (CovariantDerivative.leviCivitaConnection (𝓡 2) S).IsLeviCivitaConnection
  exact CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (𝓡 2) (M := S)

theorem surfaceConnection_metricDerivative (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) {point : S} (direction : SurfaceTangent point)
    {X Y : SurfaceVectorField S}
    (hX : MDifferentiableAt (𝓡 2) (𝓡 2).tangent
      (fun x => TotalSpace.mk' SurfacePoint x (X x)) point)
    (hY : MDifferentiableAt (𝓡 2) (𝓡 2).tangent
      (fun x => TotalSpace.mk' SurfacePoint x (Y x)) point) :
    mvfderiv (I := 𝓡 2) (fun x => surface.inducedMetric data x (X x) (Y x))
        point direction =
      surface.inducedMetric data point (surface.surfaceConnection data X point direction)
        (Y point) +
      surface.inducedMetric data point (X point)
        (surface.surfaceConnection data Y point direction) := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle (𝓡 2) ∞ SurfacePoint
      (SurfaceTangent : S → Type _) :=
    ⟨surface.inducedMetric data, surface.inducedMetric_contMDiff data, fun _ _ _ => rfl⟩
  letI : IsManifold (𝓡 2) 2 S :=
    IsManifold.of_le (I := 𝓡 2) (M := S) (n := ∞) (by simp)
  letI : IsContMDiffRiemannianBundle (𝓡 2) 1 SurfacePoint
      (SurfaceTangent : S → Type _) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have h := (surface.surfaceConnection_isLeviCivita data).isMetricCompatible.mvfderiv_inner_eq
    (extend SurfacePoint direction) hX hY
  simp only [extend_apply_self] at h
  change mvfderiv (I := 𝓡 2) (fun x => surface.inducedMetric data x (X x) (Y x))
      point direction =
    surface.inducedMetric data point (surface.surfaceConnection data X point direction)
      (Y point) +
    surface.inducedMetric data point (X point)
      (surface.surfaceConnection data Y point direction) at h
  exact h

theorem surfaceConnection_torsion_free (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) {point : S} {X Y : SurfaceVectorField S}
    (hX : MDifferentiableAt (𝓡 2) (𝓡 2).tangent
      (fun x => TotalSpace.mk' SurfacePoint x (X x)) point)
    (hY : MDifferentiableAt (𝓡 2) (𝓡 2).tangent
      (fun x => TotalSpace.mk' SurfacePoint x (Y x)) point) :
    surface.surfaceConnection data Y point (X point) -
        surface.surfaceConnection data X point (Y point) =
      VectorField.mlieBracket (𝓡 2) X Y point := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle (𝓡 2) ∞ SurfacePoint
      (SurfaceTangent : S → Type _) :=
    ⟨surface.inducedMetric data, surface.inducedMetric_contMDiff data, fun _ _ _ => rfl⟩
  letI : IsManifold (𝓡 2) 2 S :=
    IsManifold.of_le (I := 𝓡 2) (M := S) (n := ∞) (by simp)
  letI : IsContMDiffRiemannianBundle (𝓡 2) 1 SurfacePoint
      (SurfaceTangent : S → Type _) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  exact ((CovariantDerivative.torsion_eq_zero_iff (surface.surfaceConnection data)).mp
    (surface.surfaceConnection_isLeviCivita data).torsion) hX hY

def surfaceFrameGram (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (frame : Fin 2 → SurfaceVectorField S) (point : S) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => surface.inducedMetric data point (frame i point) (frame j point)

theorem surfaceFrameGram_det_ne_zero (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) {frame : Fin 2 → SurfaceVectorField S} {domain : Set S}
    (hframe : IsLocalFrameOn (𝓡 2) SurfacePoint ∞ frame domain)
    {point : S} (hpoint : point ∈ domain) :
    (surface.surfaceFrameGram data frame point).det ≠ 0 := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  change (Matrix.gram ℝ (fun i => frame i point)).det ≠ 0
  exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr (hframe.linearIndependent hpoint)

theorem surfaceFrameCoefficients_eq_inverse_gram (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) {frame : Fin 2 → SurfaceVectorField S} {domain : Set S}
    (hframe : IsLocalFrameOn (𝓡 2) SurfacePoint ∞ frame domain)
    {point : S} (hpoint : point ∈ domain) (sectionField : SurfaceVectorField S) :
    (fun i => hframe.coeff i point (sectionField point)) =
      (surface.surfaceFrameGram data frame point)⁻¹ *ᵥ
        (fun i => surface.inducedMetric data point (sectionField point) (frame i point)) := by
  classical
  have hcomponents :
      (fun i => surface.inducedMetric data point (sectionField point) (frame i point)) =
        surface.surfaceFrameGram data frame point *ᵥ
          (fun i => hframe.coeff i point (sectionField point)) := by
    funext i
    change surface.inducedMetric data point (sectionField point) (frame i point) =
      ∑ j, surface.surfaceFrameGram data frame point i j *
        hframe.coeff j point (sectionField point)
    conv_lhs => rw [hframe.coeff_sum_eq sectionField hpoint]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [surfaceFrameGram, surface.inducedMetric_symmetric data point (frame j point) (frame i point)]
    ring
  rw [hcomponents, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr (surface.surfaceFrameGram_det_ne_zero data hframe hpoint)),
    Matrix.one_mulVec]

theorem surfaceFrameInverseGram_smoothAt (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) {frame : Fin 2 → SurfaceVectorField S} {domain : Set S}
    (hframe : IsLocalFrameOn (𝓡 2) SurfacePoint ∞ frame domain)
    (hdomain : IsOpen domain) {point : S} (hpoint : point ∈ domain) (i j : Fin 2) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun x => (surface.surfaceFrameGram data frame x)⁻¹ i j) point := by
  apply surface_matrix_inverse_smooth _
    (surface.surfaceFrameGram_det_ne_zero data hframe hpoint) i j
  intro a b
  exact surface.contMDiffAt_inducedMetric_apply data
    (hframe.contMDiffAt hdomain hpoint a) (hframe.contMDiffAt hdomain hpoint b)

theorem surfaceSection_smooth_of_metric_pairings (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) {frame : Fin 2 → SurfaceVectorField S} {domain : Set S}
    (hframe : IsLocalFrameOn (𝓡 2) SurfacePoint ∞ frame domain)
    (hdomain : IsOpen domain) {point : S} (hpoint : point ∈ domain)
    (sectionField : SurfaceVectorField S)
    (hpairing : ∀ i, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun x => surface.inducedMetric data x (sectionField x) (frame i x)) point) :
    ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (sectionField x)) point := by
  apply hframe.contMDiffAt_of_coeff _ (hdomain.mem_nhds hpoint)
  intro i
  have hsum : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun x => ∑ j, (surface.surfaceFrameGram data frame x)⁻¹ i j *
        surface.inducedMetric data x (sectionField x) (frame j x)) point :=
    ContMDiffAt.sum fun j _ =>
      (surface.surfaceFrameInverseGram_smoothAt data hframe hdomain hpoint i j).mul (hpairing j)
  apply hsum.congr_of_eventuallyEq
  filter_upwards [hdomain.mem_nhds hpoint] with x hx
  exact congrFun (surface.surfaceFrameCoefficients_eq_inverse_gram data hframe hx sectionField) i

def surfaceKoszulExpression (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (X Y Z : SurfaceVectorField S) (point : S) : ℝ :=
  (mvfderiv (I := 𝓡 2) (fun x => surface.inducedMetric data x (Y x) (Z x)) point (X point) +
    mvfderiv (I := 𝓡 2) (fun x => surface.inducedMetric data x (Z x) (X x)) point (Y point) -
    mvfderiv (I := 𝓡 2) (fun x => surface.inducedMetric data x (X x) (Y x)) point (Z point) -
    surface.inducedMetric data point (Y point) (VectorField.mlieBracket (𝓡 2) X Z point) -
    surface.inducedMetric data point (Z point) (VectorField.mlieBracket (𝓡 2) Y X point) +
    surface.inducedMetric data point (X point) (VectorField.mlieBracket (𝓡 2) Z Y point)) / 2

theorem surfaceConnection_pairing_eq_koszul (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) {X Y Z : SurfaceVectorField S} {point : S}
    (hX : MDifferentiableAt (𝓡 2) (𝓡 2).tangent
      (fun x => TotalSpace.mk' SurfacePoint x (X x)) point)
    (hY : MDifferentiableAt (𝓡 2) (𝓡 2).tangent
      (fun x => TotalSpace.mk' SurfacePoint x (Y x)) point)
    (hZ : MDifferentiableAt (𝓡 2) (𝓡 2).tangent
      (fun x => TotalSpace.mk' SurfacePoint x (Z x)) point) :
    surface.inducedMetric data point (surface.surfaceConnection data Y point (X point))
      (Z point) = surface.surfaceKoszulExpression data X Y Z point := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle (𝓡 2) ∞ SurfacePoint
      (SurfaceTangent : S → Type _) :=
    ⟨surface.inducedMetric data, surface.inducedMetric_contMDiff data, fun _ _ _ => rfl⟩
  letI : IsManifold (𝓡 2) 2 S := IsManifold.of_le (I := 𝓡 2) (M := S) (n := ∞) (by simp)
  letI : IsContMDiffRiemannianBundle (𝓡 2) 1 SurfacePoint
      (SurfaceTangent : S → Type _) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  exact CovariantDerivative.IsLeviCivitaConnection.apply_eq (𝓡 2)
    (surface.surfaceConnection_isLeviCivita data) hX hY hZ

theorem surfaceKoszulExpression_smoothAt (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) {X Y Z : SurfaceVectorField S} {point : S}
    (hX : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (X x)) point)
    (hY : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (Y x)) point)
    (hZ : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (Z x)) point) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (surface.surfaceKoszulExpression data X Y Z) point := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle (𝓡 2) ∞ SurfacePoint
      (SurfaceTangent : S → Type _) :=
    ⟨surface.inducedMetric data, surface.inducedMetric_contMDiff data, fun _ _ _ => rfl⟩
  letI : IsManifold (𝓡 2) (minSmoothness ℝ 2) S := by
    simpa using (inferInstance : IsManifold (𝓡 2) 2 S)
  letI : IsManifold (𝓡 2) ((∞ : ℕ∞ω) + 1) S := by
    simpa using (inferInstance : IsManifold (𝓡 2) ∞ S)
  have hfirst := (hY.inner_bundle hZ).mvfderiv hX (by simp)
  have hsecond := (hZ.inner_bundle hX).mvfderiv hY (by simp)
  have hthird := (hX.inner_bundle hY).mvfderiv hZ (by simp)
  have hfourth := hY.inner_bundle (hX.mlieBracket_vectorField hZ (by simp))
  have hfifth := hZ.inner_bundle (hY.mlieBracket_vectorField hX (by simp))
  have hsixth := hX.inner_bundle (hZ.mlieBracket_vectorField hY (by simp))
  exact (((((hfirst.add hsecond).sub hthird).sub hfourth).sub hfifth).add hsixth).div_const 2

theorem surfaceConnection_pairing_smoothAt (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) {X Y Z : SurfaceVectorField S} {point : S}
    (hX : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (X x)) point)
    (hY : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (Y x)) point)
    (hZ : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (Z x)) point) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun x => surface.inducedMetric data x (surface.surfaceConnection data Y x (X x))
        (Z x)) point := by
  have hXone := hX.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  have hYone := hY.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  have hZone := hZ.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  apply (surface.surfaceKoszulExpression_smoothAt data hX hY hZ).congr_of_eventuallyEq
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hXone,
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hYone,
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hZone] with x hXx hYx hZx
  exact surface.surfaceConnection_pairing_eq_koszul data
    (hXx.mdifferentiableAt (by simp)) (hYx.mdifferentiableAt (by simp))
    (hZx.mdifferentiableAt (by simp))

theorem surfaceConnection_apply_smoothAt (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) {X Y : SurfaceVectorField S} {point : S}
    (hX : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (X x)) point)
    (hY : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (Y x)) point) :
    ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x
        (surface.surfaceConnection data Y x (X x))) point := by
  let trivialization := trivializationAt SurfacePoint (SurfaceTangent : S → Type _) point
  let basis := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hframe := trivialization.isLocalFrameOn_localFrame_baseSet (𝓡 2) ∞ basis
  have hpoint : point ∈ trivialization.baseSet := mem_baseSet_trivializationAt SurfacePoint _ point
  apply surface.surfaceSection_smooth_of_metric_pairings data hframe trivialization.open_baseSet hpoint
  intro i
  exact surface.surfaceConnection_pairing_smoothAt data hX hY
    (hframe.contMDiffAt trivialization.open_baseSet hpoint i)

end EmbeddedSurface

end

end JSPPenrose
