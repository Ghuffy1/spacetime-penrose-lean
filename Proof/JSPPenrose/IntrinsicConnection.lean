module

public import JSPPenrose.GlobalInitialData
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-!
The Levi-Civita connection of the specified initial-data metric and the
covariant derivative of a covariant two-tensor. Tensoriality removes the
dependence on extensions of tangent vectors to local vector fields.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Bundle FiberBundle Manifold
open scoped Manifold ContDiff Topology Bundle

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

abbrev SpatialVectorField (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] := ∀ x : M, SpatialTangent x

namespace SmoothInitialData

/-- The connection is constructed from `data.metric` by the Koszul formula. -/
def connection (data : SmoothInitialData M) :
    CovariantDerivative (𝓡∂ 3) SpatialPoint (SpatialTangent : M → Type _) :=
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint
      (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  CovariantDerivative.leviCivitaConnection (𝓡∂ 3) M

theorem connection_isLeviCivita (data : SmoothInitialData M) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) :=
      ⟨data.metric.toRiemannianMetric⟩
    letI : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint
        (SpatialTangent : M → Type _) :=
      ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
    data.connection.IsLeviCivitaConnection := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint
      (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  exact CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (𝓡∂ 3)

@[simp] theorem connection_timeReverse (data : SmoothInitialData M) :
    data.timeReverse.connection = data.connection := rfl

theorem connection_torsion_free (data : SmoothInitialData M)
    {X Y : SpatialVectorField M} {x : M}
    (hX : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent (fun y => TotalSpace.mk' SpatialPoint y (X y)) x)
    (hY : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent (fun y => TotalSpace.mk' SpatialPoint y (Y y)) x) :
    data.connection Y x (X x) - data.connection X x (Y x) =
      VectorField.mlieBracket (𝓡∂ 3) X Y x := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint
      (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  have h := (data.connection_isLeviCivita).torsion
  exact ((CovariantDerivative.torsion_eq_zero_iff data.connection).mp h) hX hY

/-- A section-level formula, to be descended to tangent vectors below. -/
def tensorDerivativeOnFields (data : SmoothInitialData M) (tensor : IntrinsicTensorField M)
    (x : M) (u : SpatialTangent x) (X Y : SpatialVectorField M) : ℝ :=
  mvfderiv (I := 𝓡∂ 3) (fun y => tensor y (X y) (Y y)) x u -
    tensor x (data.connection X x u) (Y x) -
    tensor x (X x) (data.connection Y x u)

theorem tensorEvaluation_mdifferentiableAt {tensor : IntrinsicTensorField M} {x : M}
    (htensor : MDifferentiableAt (𝓡∂ 3)
      ((𝓡∂ 3).prod 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ))
      (fun y => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)
        y (tensor y)) x)
    {X Y : SpatialVectorField M}
    (hX : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent (fun y => TotalSpace.mk' SpatialPoint y (X y)) x)
    (hY : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent (fun y => TotalSpace.mk' SpatialPoint y (Y y)) x) :
    MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y => tensor y (X y) (Y y)) x := by
  have heval : MDifferentiableAt (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, ℝ))
      (fun y => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ)
        y (tensor y (X y) (Y y))) x :=
    MDifferentiableAt.clm_bundle_apply₂ (F₁ := SpatialPoint) (F₂ := SpatialPoint)
      htensor hX hY
  simp only [mdifferentiableAt_totalSpace] at heval
  exact heval.2

theorem tensorDerivativeOnFields_tensorial_left (data : SmoothInitialData M)
    {tensor : IntrinsicTensorField M} {x : M}
    (htensor : MDifferentiableAt (𝓡∂ 3)
      ((𝓡∂ 3).prod 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ))
      (fun y => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)
        y (tensor y)) x)
    (u : SpatialTangent x) {Y : SpatialVectorField M}
    (hY : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent (fun y => TotalSpace.mk' SpatialPoint y (Y y)) x) :
    TensorialAt (𝓡∂ 3) SpatialPoint
      (fun X => data.tensorDerivativeOnFields tensor x u X Y) x where
  smul {f X} hf hX := by
    have heval := tensorEvaluation_mdifferentiableAt htensor hX hY
    simp [tensorDerivativeOnFields,
      data.connection.isCovariantDerivativeOnUniv.leibniz hX hf,
      mvfderiv_fun_mul hf heval, map_smul, map_add]
    ring
  add {X X'} hX hX' := by
    have heval := tensorEvaluation_mdifferentiableAt htensor hX hY
    have heval' := tensorEvaluation_mdifferentiableAt htensor hX' hY
    simp [tensorDerivativeOnFields, Pi.add_apply,
      data.connection.isCovariantDerivativeOnUniv.add hX hX',
      mvfderiv_fun_add heval heval', map_add]
    ring

theorem tensorDerivativeOnFields_tensorial_right (data : SmoothInitialData M)
    {tensor : IntrinsicTensorField M} {x : M}
    (htensor : MDifferentiableAt (𝓡∂ 3)
      ((𝓡∂ 3).prod 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ))
      (fun y => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)
        y (tensor y)) x)
    (u : SpatialTangent x) {X : SpatialVectorField M}
    (hX : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent (fun y => TotalSpace.mk' SpatialPoint y (X y)) x) :
    TensorialAt (𝓡∂ 3) SpatialPoint
      (fun Y => data.tensorDerivativeOnFields tensor x u X Y) x where
  smul {f Y} hf hY := by
    have heval := tensorEvaluation_mdifferentiableAt htensor hX hY
    simp [tensorDerivativeOnFields,
      data.connection.isCovariantDerivativeOnUniv.leibniz hY hf,
      mvfderiv_fun_mul hf heval, map_smul, map_add]
    ring
  add {Y Y'} hY hY' := by
    have heval := tensorEvaluation_mdifferentiableAt htensor hX hY
    have heval' := tensorEvaluation_mdifferentiableAt htensor hX hY'
    simp [tensorDerivativeOnFields, Pi.add_apply,
      data.connection.isCovariantDerivativeOnUniv.add hY hY',
      mvfderiv_fun_add heval heval', map_add]
    ring

/-- The covariant derivative of `k` in a fixed tangent direction. -/
def secondFundamentalDerivative (data : SmoothInitialData M) (x : M)
    (u : SpatialTangent x) : SpatialTangent x →L[ℝ] SpatialTangent x →L[ℝ] ℝ :=
  TensorialAt.mkHom₂
    (fun X Y => data.tensorDerivativeOnFields data.secondFundamentalForm x u X Y) x
    (fun _ hY => data.tensorDerivativeOnFields_tensorial_left
      (data.tensor_smooth.mdifferentiableAt (by simp)) u hY)
    (fun _ hX => data.tensorDerivativeOnFields_tensorial_right
      (data.tensor_smooth.mdifferentiableAt (by simp)) u hX)

theorem secondFundamentalDerivative_apply (data : SmoothInitialData M)
    {x : M} (u : SpatialTangent x) {X Y : SpatialVectorField M}
    (hX : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent (fun y => TotalSpace.mk' SpatialPoint y (X y)) x)
    (hY : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent (fun y => TotalSpace.mk' SpatialPoint y (Y y)) x) :
    data.secondFundamentalDerivative x u (X x) (Y x) =
      data.tensorDerivativeOnFields data.secondFundamentalForm x u X Y :=
  TensorialAt.mkHom₂_apply _ _ hX hY

theorem secondFundamentalDerivative_eq_extend (data : SmoothInitialData M)
    (x : M) (u v w : SpatialTangent x) :
    data.secondFundamentalDerivative x u v w =
      data.tensorDerivativeOnFields data.secondFundamentalForm x u
        (extend SpatialPoint v) (extend SpatialPoint w) := rfl

theorem secondFundamentalDerivative_add_direction (data : SmoothInitialData M)
    (x : M) (u v : SpatialTangent x) :
    data.secondFundamentalDerivative x (u + v) =
      data.secondFundamentalDerivative x u + data.secondFundamentalDerivative x v := by
  ext a b
  simp only [secondFundamentalDerivative_eq_extend, add_apply,
    tensorDerivativeOnFields, map_add]
  ring

theorem secondFundamentalDerivative_smul_direction (data : SmoothInitialData M)
    (x : M) (c : ℝ) (u : SpatialTangent x) :
    data.secondFundamentalDerivative x (c • u) =
      c • data.secondFundamentalDerivative x u := by
  ext a b
  simp only [secondFundamentalDerivative_eq_extend, smul_apply,
    tensorDerivativeOnFields, map_smul, smul_eq_mul]
  ring

theorem secondFundamentalDerivative_symmetric (data : SmoothInitialData M)
    (x : M) (u v w : SpatialTangent x) :
    data.secondFundamentalDerivative x u v w =
      data.secondFundamentalDerivative x u w v := by
  simp only [secondFundamentalDerivative_eq_extend, tensorDerivativeOnFields]
  have hscalar :
      (fun y => data.secondFundamentalForm y
        (extend SpatialPoint v y) (extend SpatialPoint w y)) =
      (fun y => data.secondFundamentalForm y
        (extend SpatialPoint w y) (extend SpatialPoint v y)) := by
    funext y
    exact data.tensor_symmetric y _ _
  rw [hscalar]
  simp only [data.tensor_symmetric x]
  ring

/-- All three slots of the covariant derivative are continuous linear. -/
def secondFundamentalCovariantDerivative (data : SmoothInitialData M) (x : M) :
    SpatialTangent x →L[ℝ] SpatialTangent x →L[ℝ] SpatialTangent x →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := data.secondFundamentalDerivative x
    map_add' := data.secondFundamentalDerivative_add_direction x
    map_smul' := data.secondFundamentalDerivative_smul_direction x
  }

theorem connection_metricDerivative_zero (data : SmoothInitialData M)
    {x : M} (u : SpatialTangent x) {X Y : SpatialVectorField M}
    (hX : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun y => TotalSpace.mk' SpatialPoint y (X y)) x)
    (hY : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun y => TotalSpace.mk' SpatialPoint y (Y y)) x) :
    data.tensorDerivativeOnFields data.metric.inner x u X Y = 0 := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint
      (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  have h := (data.connection_isLeviCivita).isMetricCompatible.mvfderiv_inner_eq
    (extend SpatialPoint u) hX hY
  simp only [extend_apply_self] at h
  change mvfderiv (I := 𝓡∂ 3) (fun y => data.metric.inner y (X y) (Y y)) x u =
    data.metric.inner x (data.connection X x u) (Y x) +
      data.metric.inner x (X x) (data.connection Y x u) at h
  unfold tensorDerivativeOnFields
  linarith

end SmoothInitialData

end

end JSPPenrose
