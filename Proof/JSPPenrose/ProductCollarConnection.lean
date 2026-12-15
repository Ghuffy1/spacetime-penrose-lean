module

public import JSPPenrose.ProductCollarForms
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
The Levi-Civita connection and actual time and leaf tangent fields for the
smooth collar metric on the natural product manifold.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ProductCollar

noncomputable section

open Bundle Filter Manifold Set
open scoped BigOperators ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

abbrev CollarVectorField (S : Type*) [TopologicalSpace S] [ChartedSpace SurfacePoint S] :=
  (point : S × ℝ) → Tangent point

def timeField (point : S × ℝ) : Tangent point := (0, 1)

def leafLift (field : SurfaceVectorField S) (point : S × ℝ) : Tangent point :=
  (field point.1, 0)

theorem timeField_smooth :
    ContMDiff model model.tangent ∞
      (fun point : S × ℝ => TotalSpace.mk' (SurfacePoint × ℝ) point (timeField point)) := by
  have hleaf : ContMDiff model (𝓡 2).tangent ∞
      (fun point : S × ℝ => TotalSpace.mk' SurfacePoint point.1 (0 : SurfaceTangent point.1)) :=
    (contMDiff_zeroSection ℝ (SurfaceTangent : S → Type _)).comp contMDiff_fst
  have htime : ContMDiff model (𝓘(ℝ, ℝ)).tangent ∞
      (fun point : S × ℝ => TotalSpace.mk' ℝ point.2 (1 : TangentSpace 𝓘(ℝ, ℝ) point.2)) := by
    have hconstant : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ)).tangent ∞
        (fun time : ℝ => TotalSpace.mk' ℝ time (1 : TangentSpace 𝓘(ℝ, ℝ) time)) :=
      contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
    exact hconstant.comp contMDiff_snd
  exact (contMDiff_equivTangentBundleProd_symm (I := 𝓡 2) (M := S)
    (I' := 𝓘(ℝ, ℝ)) (M' := ℝ)).comp
    (hleaf.prodMk htime)

theorem leafLift_smoothAt {field : SurfaceVectorField S} {point : S × ℝ}
    (hfield : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun other => TotalSpace.mk' SurfacePoint other (field other)) point.1) :
    ContMDiffAt model model.tangent ∞
      (fun other => TotalSpace.mk' (SurfacePoint × ℝ) other (leafLift field other)) point := by
  have hleaf : ContMDiffAt model (𝓡 2).tangent ∞
      (fun other : S × ℝ => TotalSpace.mk' SurfacePoint other.1 (field other.1)) point :=
    hfield.comp point (contMDiffAt_fst : ContMDiffAt model (𝓡 2) ∞
      (fun other : S × ℝ => other.1) point)
  have htime : ContMDiffAt model (𝓘(ℝ, ℝ)).tangent ∞
      (fun other : S × ℝ => TotalSpace.mk' ℝ other.2
        (0 : TangentSpace 𝓘(ℝ, ℝ) other.2)) point := by
    have hconstant : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ)).tangent ∞
        (fun time : ℝ => TotalSpace.mk' ℝ time (0 : TangentSpace 𝓘(ℝ, ℝ) time)) :=
      contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)
    exact hconstant.contMDiffAt.comp point
      (contMDiffAt_snd : ContMDiffAt model 𝓘(ℝ, ℝ) ∞
        (fun other : S × ℝ => other.2) point)
  exact (contMDiff_equivTangentBundleProd_symm (I := 𝓡 2) (M := S)
    (I' := 𝓘(ℝ, ℝ)) (M' := ℝ)).contMDiffAt.comp
    point (hleaf.prodMk htime)

theorem normal_smoothAt {lapse : S × ℝ → ℝ} {point : S × ℝ}
    (hlapse : ContMDiffAt model 𝓘(ℝ, ℝ) ∞ lapse point) (hpositive : lapse point ≠ 0) :
    ContMDiffAt model model.tangent ∞
      (fun other => TotalSpace.mk' (SurfacePoint × ℝ) other (normal lapse other)) point := by
  have h := (hlapse.inv₀ hpositive).smul_section (timeField_smooth point)
  have hfield : (fun other => (lapse other)⁻¹ • timeField other) = normal lapse := by
    funext other
    change ((lapse other)⁻¹ • (0, (1 : ℝ)) : SurfacePoint × ℝ) =
      (0, (lapse other)⁻¹)
    simp only [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
  change ContMDiffAt model model.tangent ∞
    (fun other => TotalSpace.mk' (SurfacePoint × ℝ) other
      ((lapse other)⁻¹ • timeField other)) point at h
  have htotal :
      (fun other => TotalSpace.mk' (SurfacePoint × ℝ) other
        ((lapse other)⁻¹ • timeField other)) =
      (fun other => TotalSpace.mk' (SurfacePoint × ℝ) other (normal lapse other)) := by
    funext other
    exact congrArg (TotalSpace.mk' (SurfacePoint × ℝ) other) (congrFun hfield other)
  rw [htotal] at h
  exact h

theorem mvfderiv_timeField {function : S × ℝ → ℝ} {point : S × ℝ}
    (hfunction : MDifferentiableAt model 𝓘(ℝ, ℝ) function point) :
    mvfderiv (I := model) function point (timeField point) =
      deriv (fun time => function (point.1, time)) point.2 := by
  have hchain := mvfderiv_comp_apply point.2 hfunction
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id) (1 : ℝ)
  simp only [id_eq] at hchain
  rw [mfderiv_prod_right] at hchain
  change mvfderiv (I := 𝓘(ℝ, ℝ)) (fun time => function (point.1, time)) point.2 1 =
    mvfderiv (I := model) function point (timeField point) at hchain
  rw [mvfderiv_eq_fderiv] at hchain
  change fderiv ℝ (fun time => function (point.1, time)) point.2 1 =
    mvfderiv (I := model) function point (timeField point) at hchain
  rw [fderiv_apply_one_eq_deriv] at hchain
  exact hchain.symm

theorem mvfderiv_leafLift {function : S × ℝ → ℝ} {point : S × ℝ}
    (hfunction : MDifferentiableAt model 𝓘(ℝ, ℝ) function point)
    (field : SurfaceVectorField S) :
    mvfderiv (I := model) function point (leafLift field point) =
      mvfderiv (I := 𝓡 2) (fun other => function (other, point.2)) point.1 (field point.1) := by
  have hchain := mvfderiv_comp_apply point.1 hfunction
    (mdifferentiableAt_id.prodMk mdifferentiableAt_const) (field point.1)
  simp only [id_eq] at hchain
  rw [mfderiv_prod_left] at hchain
  exact hchain.symm

theorem mvfderiv_leafFunction {function : S → ℝ} {point : S × ℝ}
    (hfunction : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) function point.1)
    (vector : Tangent point) :
    mvfderiv (I := model) (fun other : S × ℝ => function other.1) point vector =
      mvfderiv (I := 𝓡 2) function point.1 vector.1 := by
  have hchain := mvfderiv_comp_apply point hfunction mdifferentiableAt_fst vector
  rw [mfderiv_fst] at hchain
  exact hchain

theorem mvfderiv_timeCoordinate (point : S × ℝ) (vector : Tangent point) :
    mvfderiv (I := model) (fun other : S × ℝ => other.2) point vector = vector.2 := by
  change mfderiv model 𝓘(ℝ, ℝ) (@Prod.snd S ℝ) point vector = vector.2
  rw [mfderiv_snd]
  rfl

def connection (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor : S × ℝ → ℝ)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hfactor : ContMDiff model 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, lapse point ≠ 0) :
    CovariantDerivative model (SurfacePoint × ℝ) (Tangent : S × ℝ → Type _) :=
  letI : RiemannianBundle (Tangent : S × ℝ → Type _) :=
    ⟨(smoothMetric surface data lapse factor hlapse hfactor hpositive).toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle model 1 (SurfacePoint × ℝ) (Tangent : S × ℝ → Type _) :=
    ⟨metricForm surface data lapse factor,
      (metricForm_smooth surface data hlapse hfactor).of_le (by simp),
      fun _ _ _ => rfl⟩
  CovariantDerivative.leviCivitaConnection model (S × ℝ)

theorem connection_isLeviCivita (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor : S × ℝ → ℝ)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hfactor : ContMDiff model 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, lapse point ≠ 0) :
    letI : RiemannianBundle (Tangent : S × ℝ → Type _) :=
      ⟨(smoothMetric surface data lapse factor hlapse hfactor hpositive).toRiemannianMetric⟩
    letI : IsContMDiffRiemannianBundle model ∞ (SurfacePoint × ℝ) (Tangent : S × ℝ → Type _) :=
      ⟨metricForm surface data lapse factor, metricForm_smooth surface data hlapse hfactor,
        fun _ _ _ => rfl⟩
    letI : IsContMDiffRiemannianBundle model 1 (SurfacePoint × ℝ) (Tangent : S × ℝ → Type _) :=
      ⟨metricForm surface data lapse factor,
        (metricForm_smooth surface data hlapse hfactor).of_le (by simp),
        fun _ _ _ => rfl⟩
    (connection surface data lapse factor hlapse hfactor hpositive).IsLeviCivitaConnection := by
  letI : RiemannianBundle (Tangent : S × ℝ → Type _) :=
    ⟨(smoothMetric surface data lapse factor hlapse hfactor hpositive).toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle model 1 (SurfacePoint × ℝ) (Tangent : S × ℝ → Type _) :=
    ⟨metricForm surface data lapse factor,
      (metricForm_smooth surface data hlapse hfactor).of_le (by simp),
      fun _ _ _ => rfl⟩
  exact CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection model

def koszulExpression (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor : S × ℝ → ℝ) (X Y Z : CollarVectorField S) (point : S × ℝ) : ℝ :=
  (mvfderiv (I := model) (fun other => metricForm surface data lapse factor other (Y other) (Z other))
      point (X point) +
    mvfderiv (I := model) (fun other => metricForm surface data lapse factor other (Z other) (X other))
      point (Y point) -
    mvfderiv (I := model) (fun other => metricForm surface data lapse factor other (X other) (Y other))
      point (Z point) -
    metricForm surface data lapse factor point (Y point) (VectorField.mlieBracket model X Z point) -
    metricForm surface data lapse factor point (Z point) (VectorField.mlieBracket model Y X point) +
    metricForm surface data lapse factor point (X point) (VectorField.mlieBracket model Z Y point)) / 2

theorem connection_pairing_eq_koszul (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor : S × ℝ → ℝ)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hfactor : ContMDiff model 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, lapse point ≠ 0)
    {X Y Z : CollarVectorField S} {point : S × ℝ}
    (hX : MDifferentiableAt model model.tangent
      (fun other => TotalSpace.mk' (SurfacePoint × ℝ) other (X other)) point)
    (hY : MDifferentiableAt model model.tangent
      (fun other => TotalSpace.mk' (SurfacePoint × ℝ) other (Y other)) point)
    (hZ : MDifferentiableAt model model.tangent
      (fun other => TotalSpace.mk' (SurfacePoint × ℝ) other (Z other)) point) :
    metricForm surface data lapse factor point
      (connection surface data lapse factor hlapse hfactor hpositive Y point (X point)) (Z point) =
      koszulExpression surface data lapse factor X Y Z point := by
  letI : RiemannianBundle (Tangent : S × ℝ → Type _) :=
    ⟨(smoothMetric surface data lapse factor hlapse hfactor hpositive).toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle model 1 (SurfacePoint × ℝ) (Tangent : S × ℝ → Type _) :=
    ⟨metricForm surface data lapse factor,
      (metricForm_smooth surface data hlapse hfactor).of_le (by simp),
      fun _ _ _ => rfl⟩
  exact CovariantDerivative.IsLeviCivitaConnection.apply_eq model
    (connection_isLeviCivita surface data lapse factor hlapse hfactor hpositive) hX hY hZ

end

end JSPPenrose.ProductCollar
