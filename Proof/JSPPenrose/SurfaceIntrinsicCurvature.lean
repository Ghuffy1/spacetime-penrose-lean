module

public import JSPPenrose.SurfaceScalarCalculus
public import JSPPenrose.SmoothManifoldTensoriality
public import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
Curvature of the actual Levi-Civita connection of the induced surface metric.
Its convention is R(X,Y)Z = nabla_X nabla_Y Z - nabla_Y nabla_X Z - nabla_[X,Y] Z.
Smooth-germ tensoriality identifies the values with genuine tangent vectors.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle FiberBundle Manifold
open scoped Manifold ContDiff Topology

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

namespace EmbeddedSurface

def surfaceCovariantDerivative (surface : EmbeddedSurface M S) (data : SmoothInitialData M) (X Y : SurfaceVectorField S) :
    SurfaceVectorField S := fun x => (surface.surfaceConnection data) Y x (X x)

@[simp] theorem surfaceCovariantDerivative_apply (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (X Y : SurfaceVectorField S) (x : S) :
    surface.surfaceCovariantDerivative data X Y x = (surface.surfaceConnection data) Y x (X x) := rfl

theorem surfaceCovariantDerivative_add_left (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (X X' Y : SurfaceVectorField S) :
    surface.surfaceCovariantDerivative data (X + X') Y =
      surface.surfaceCovariantDerivative data X Y + surface.surfaceCovariantDerivative data X' Y := by
  funext x
  exact map_add _ _ _

theorem surfaceCovariantDerivative_neg_left (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (X Y : SurfaceVectorField S) :
    surface.surfaceCovariantDerivative data (-X) Y = -surface.surfaceCovariantDerivative data X Y := by
  funext x
  exact map_neg _ _

theorem surfaceCovariantDerivative_smul_left (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (f : S → ℝ) (X Y : SurfaceVectorField S) :
    surface.surfaceCovariantDerivative data (f • X) Y = f • surface.surfaceCovariantDerivative data X Y := by
  funext x
  change (surface.surfaceConnection data) Y x (f x • X x) = f x • (surface.surfaceConnection data) Y x (X x)
  exact map_smul ((surface.surfaceConnection data) Y x) (f x) (X x)

def surfaceCurvatureOnFields (surface : EmbeddedSurface M S) (data : SmoothInitialData M) (X Y Z : SurfaceVectorField S) :
    SurfaceVectorField S :=
  surface.surfaceCovariantDerivative data X (surface.surfaceCovariantDerivative data Y Z) -
    surface.surfaceCovariantDerivative data Y (surface.surfaceCovariantDerivative data X Z) -
    surface.surfaceCovariantDerivative data (VectorField.mlieBracket (𝓡 2) X Y) Z

@[simp] theorem surfaceCurvatureOnFields_self (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (X Z : SurfaceVectorField S) : surface.surfaceCurvatureOnFields data X X Z = 0 := by
  funext x
  simp [surfaceCurvatureOnFields, surfaceCovariantDerivative, VectorField.mlieBracket_self]

theorem surfaceCurvatureOnFields_swap (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (X Y Z : SurfaceVectorField S) :
    surface.surfaceCurvatureOnFields data Y X Z = -surface.surfaceCurvatureOnFields data X Y Z := by
  have hswap := VectorField.mlieBracket_swap (I := 𝓡 2) (V := Y) (W := X)
  simp only [surfaceCurvatureOnFields, hswap, surfaceCovariantDerivative_neg_left]
  abel

theorem surfaceCurvatureOnFields_smooth (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    {X Y Z : SurfaceVectorField S} {x : S}
    (hX : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y => TotalSpace.mk' SurfacePoint y (X y)) x)
    (hY : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y => TotalSpace.mk' SurfacePoint y (Y y)) x)
    (hZ : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y => TotalSpace.mk' SurfacePoint y (Z y)) x) :
    ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y => TotalSpace.mk' SurfacePoint y (surface.surfaceCurvatureOnFields data X Y Z y)) x := by
  let : IsManifold (𝓡 2) (minSmoothness ℝ 2) S := by
    simpa using (inferInstance : IsManifold (𝓡 2) 2 S)
  let : IsManifold (𝓡 2) ((∞ : ℕ∞ω) + 1) S := by
    simpa using (inferInstance : IsManifold (𝓡 2) ∞ S)
  have hbracket : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y => TotalSpace.mk' SurfacePoint y (VectorField.mlieBracket (𝓡 2) X Y y)) x :=
    hX.mlieBracket_vectorField hY (by simp)
  change ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
    (fun y => TotalSpace.mk' SurfacePoint y
      ((surface.surfaceConnection data) (fun z => (surface.surfaceConnection data) Z z (Y z)) y (X y) -
        (surface.surfaceConnection data) (fun z => (surface.surfaceConnection data) Z z (X z)) y (Y y) -
        (surface.surfaceConnection data) Z y (VectorField.mlieBracket (𝓡 2) X Y y))) x
  exact
    ((surface.surfaceConnection_apply_smoothAt data hX (surface.surfaceConnection_apply_smoothAt data hY hZ)).sub_section
      (surface.surfaceConnection_apply_smoothAt data hY (surface.surfaceConnection_apply_smoothAt data hX hZ))).sub_section
      (surface.surfaceConnection_apply_smoothAt data hbracket hZ)

theorem surfaceCurvatureOnFields_add_left (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    {X X' Y Z : SurfaceVectorField S} {x : S}
    (hX : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y => TotalSpace.mk' SurfacePoint y (X y)) x)
    (hX' : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y => TotalSpace.mk' SurfacePoint y (X' y)) x)
    (hZ : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y => TotalSpace.mk' SurfacePoint y (Z y)) x) :
    surface.surfaceCurvatureOnFields data (X + X') Y Z x =
      surface.surfaceCurvatureOnFields data X Y Z x + surface.surfaceCurvatureOnFields data X' Y Z x := by
  have hXZ := (surface.surfaceConnection_apply_smoothAt data hX hZ).mdifferentiableAt (by simp)
  have hX'Z := (surface.surfaceConnection_apply_smoothAt data hX' hZ).mdifferentiableAt (by simp)
  have hbracket := VectorField.mlieBracket_add_left
    (hX.mdifferentiableAt (by simp)) (hX'.mdifferentiableAt (by simp)) (W := Y)
  have hconnection : (surface.surfaceConnection data)
      (surface.surfaceCovariantDerivative data X Z + surface.surfaceCovariantDerivative data X' Z) x =
      (surface.surfaceConnection data) (surface.surfaceCovariantDerivative data X Z) x +
        (surface.surfaceConnection data) (surface.surfaceCovariantDerivative data X' Z) x :=
    (surface.surfaceConnection data).isCovariantDerivativeOnUniv.add hXZ hX'Z
  simp only [surfaceCurvatureOnFields, surfaceCovariantDerivative_add_left, Pi.sub_apply]
  change _ - (surface.surfaceConnection data)
    (surface.surfaceCovariantDerivative data X Z + surface.surfaceCovariantDerivative data X' Z) x (Y x) - _ = _
  rw [hconnection]
  simp only [surfaceCovariantDerivative_apply, Pi.add_apply]
  rw [hbracket]
  simp only [map_add, add_apply]
  abel

theorem surfaceCurvatureOnFields_smul_left (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    {f : S → ℝ} {X Y Z : SurfaceVectorField S} {x : S}
    (hf : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) f x)
    (hX : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y => TotalSpace.mk' SurfacePoint y (X y)) x)
    (hZ : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y => TotalSpace.mk' SurfacePoint y (Z y)) x) :
    surface.surfaceCurvatureOnFields data (f • X) Y Z x = f x • surface.surfaceCurvatureOnFields data X Y Z x := by
  have hXZ := (surface.surfaceConnection_apply_smoothAt data hX hZ).mdifferentiableAt (by simp)
  have hbracket := VectorField.mlieBracket_smul_left hf
    (hX.mdifferentiableAt (by simp)) (W := Y)
  have hconnection : (surface.surfaceConnection data) (f • surface.surfaceCovariantDerivative data X Z) x =
      f x • (surface.surfaceConnection data) (surface.surfaceCovariantDerivative data X Z) x +
        (mvfderiv (I := 𝓡 2) f x).smulRight (surface.surfaceCovariantDerivative data X Z x) :=
    (surface.surfaceConnection data).isCovariantDerivativeOnUniv.leibniz hXZ hf
  simp only [surfaceCurvatureOnFields, surfaceCovariantDerivative_smul_left, Pi.sub_apply]
  change _ - (surface.surfaceConnection data) (f • surface.surfaceCovariantDerivative data X Z) x (Y x) - _ = _
  rw [hconnection]
  simp only [surfaceCovariantDerivative_apply, Pi.smul_apply']
  rw [hbracket]
  simp only [map_add, map_neg, map_smul, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_sub, neg_smul]
  abel

theorem surfaceCurvatureOnFields_add_middle (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    {X Y Y' Z : SurfaceVectorField S} {x : S}
    (hY : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y => TotalSpace.mk' SurfacePoint y (Y y)) x)
    (hY' : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y => TotalSpace.mk' SurfacePoint y (Y' y)) x)
    (hZ : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y => TotalSpace.mk' SurfacePoint y (Z y)) x) :
    surface.surfaceCurvatureOnFields data X (Y + Y') Z x =
      surface.surfaceCurvatureOnFields data X Y Z x + surface.surfaceCurvatureOnFields data X Y' Z x := by
  rw [surface.surfaceCurvatureOnFields_swap data (Y + Y') X Z]
  simp only [Pi.neg_apply]
  rw [surface.surfaceCurvatureOnFields_add_left data hY hY' hZ,
    surface.surfaceCurvatureOnFields_swap data X Y Z, surface.surfaceCurvatureOnFields_swap data X Y' Z]
  simp [add_comm]

theorem surfaceCurvatureOnFields_smul_middle (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    {f : S → ℝ} {X Y Z : SurfaceVectorField S} {x : S}
    (hf : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) f x)
    (hY : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y => TotalSpace.mk' SurfacePoint y (Y y)) x)
    (hZ : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y => TotalSpace.mk' SurfacePoint y (Z y)) x) :
    surface.surfaceCurvatureOnFields data X (f • Y) Z x = f x • surface.surfaceCurvatureOnFields data X Y Z x := by
  rw [surface.surfaceCurvatureOnFields_swap data (f • Y) X Z]
  simp only [Pi.neg_apply]
  rw [surface.surfaceCurvatureOnFields_smul_left data hf hY hZ, surface.surfaceCurvatureOnFields_swap data X Y Z]
  simp

theorem surfaceConnection_sub (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    {Y Z : SurfaceVectorField S} {x : S}
    (hY : MDifferentiableAt (𝓡 2) (𝓡 2).tangent
      (fun y => TotalSpace.mk' SurfacePoint y (Y y)) x)
    (hZ : MDifferentiableAt (𝓡 2) (𝓡 2).tangent
      (fun y => TotalSpace.mk' SurfacePoint y (Z y)) x) :
    (surface.surfaceConnection data) (Y - Z) x = (surface.surfaceConnection data) Y x - (surface.surfaceConnection data) Z x := by
  have hneg : (surface.surfaceConnection data) (-Z) x = -(surface.surfaceConnection data) Z x := by
    simpa only [neg_one_smul] using
      (surface.surfaceConnection data).isCovariantDerivativeOnUniv.smul_const (-1 : ℝ) hZ
  rw [sub_eq_add_neg, (surface.surfaceConnection data).isCovariantDerivativeOnUniv.add hY
    (mdifferentiableAt_neg_section hZ), hneg, sub_eq_add_neg]

theorem surfaceCovariantDerivative_bracket (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    {X Y Z : SurfaceVectorField S} {x : S}
    (hY : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y => TotalSpace.mk' SurfacePoint y (Y y)) x)
    (hZ : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y => TotalSpace.mk' SurfacePoint y (Z y)) x) :
    surface.surfaceCovariantDerivative data X (VectorField.mlieBracket (𝓡 2) Y Z) x =
      surface.surfaceCovariantDerivative data X (surface.surfaceCovariantDerivative data Y Z) x -
        surface.surfaceCovariantDerivative data X (surface.surfaceCovariantDerivative data Z Y) x := by
  let : IsManifold (𝓡 2) (minSmoothness ℝ 2) S := by
    simpa using (inferInstance : IsManifold (𝓡 2) 2 S)
  let : IsManifold (𝓡 2) ((∞ : ℕ∞ω) + 1) S := by
    simpa using (inferInstance : IsManifold (𝓡 2) ∞ S)
  have hbracket : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y => TotalSpace.mk' SurfacePoint y (VectorField.mlieBracket (𝓡 2) Y Z y)) x :=
    hY.mlieBracket_vectorField hZ (by simp)
  have hYZ := surface.surfaceConnection_apply_smoothAt data hY hZ
  have hZY := surface.surfaceConnection_apply_smoothAt data hZ hY
  have hequal : ∀ᶠ y in 𝓝 x, VectorField.mlieBracket (𝓡 2) Y Z y =
      (surface.surfaceCovariantDerivative data Y Z - surface.surfaceCovariantDerivative data Z Y) y := by
    filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp
      (hY.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)),
      (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp
      (hZ.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp))] with y hYy hZy
    exact (surface.surfaceConnection_torsion_free data
      (hYy.mdifferentiableAt (by simp)) (hZy.mdifferentiableAt (by simp))).symm
  have hconnection := (surface.surfaceConnection data).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hbracket.mdifferentiableAt (by simp))
    ((hYZ.sub_section hZY).mdifferentiableAt (by simp)) (by simp) hequal
  change (surface.surfaceConnection data) (VectorField.mlieBracket (𝓡 2) Y Z) x (X x) = _
  rw [hconnection, surface.surfaceConnection_sub data (hYZ.mdifferentiableAt (by simp))
    (hZY.mdifferentiableAt (by simp))]
  rfl

theorem surfaceCurvatureOnFields_bianchi (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    {X Y Z : SurfaceVectorField S} {x : S}
    (hX : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y => TotalSpace.mk' SurfacePoint y (X y)) x)
    (hY : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y => TotalSpace.mk' SurfacePoint y (Y y)) x)
    (hZ : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y => TotalSpace.mk' SurfacePoint y (Z y)) x) :
    surface.surfaceCurvatureOnFields data X Y Z x + surface.surfaceCurvatureOnFields data Y Z X x +
      surface.surfaceCurvatureOnFields data Z X Y x = 0 := by
  let : IsManifold (𝓡 2) (minSmoothness ℝ 2) S := by
    simpa using (inferInstance : IsManifold (𝓡 2) 2 S)
  let : IsManifold (𝓡 2) (minSmoothness ℝ 3) S := by
    simpa using (inferInstance : IsManifold (𝓡 2) 3 S)
  let : IsManifold (𝓡 2) ((∞ : ℕ∞ω) + 1) S := by
    simpa using (inferInstance : IsManifold (𝓡 2) ∞ S)
  have hXY := hX.mlieBracket_vectorField hY (m := ⊤) (by simp)
  have hYZ := hY.mlieBracket_vectorField hZ (m := ⊤) (by simp)
  have hZX := hZ.mlieBracket_vectorField hX (m := ⊤) (by simp)
  have hXZ := hX.mlieBracket_vectorField hZ (m := ⊤) (by simp)
  have htX := surface.surfaceConnection_torsion_free data (hX.mdifferentiableAt (by simp))
    (hYZ.mdifferentiableAt (by simp))
  have htY := surface.surfaceConnection_torsion_free data (hY.mdifferentiableAt (by simp))
    (hZX.mdifferentiableAt (by simp))
  have htZ := surface.surfaceConnection_torsion_free data (hZ.mdifferentiableAt (by simp))
    (hXY.mdifferentiableAt (by simp))
  have hJacobi := VectorField.leibniz_identity_mlieBracket_apply
    (hX.of_le (by simp)) (hY.of_le (by simp)) (hZ.of_le (by simp))
  have hnegative : VectorField.mlieBracket (𝓡 2) Y
      (-VectorField.mlieBracket (𝓡 2) X Z) x =
      -VectorField.mlieBracket (𝓡 2) Y (VectorField.mlieBracket (𝓡 2) X Z) x := by
    simpa only [neg_one_smul] using VectorField.mlieBracket_const_smul_right
      (V := Y) (c := (-1 : ℝ)) (hXZ.mdifferentiableAt (by simp))
  calc
    _ = (surface.surfaceCovariantDerivative data X (VectorField.mlieBracket (𝓡 2) Y Z) x -
          surface.surfaceCovariantDerivative data (VectorField.mlieBracket (𝓡 2) Y Z) X x) +
        (surface.surfaceCovariantDerivative data Y (VectorField.mlieBracket (𝓡 2) Z X) x -
          surface.surfaceCovariantDerivative data (VectorField.mlieBracket (𝓡 2) Z X) Y x) +
        (surface.surfaceCovariantDerivative data Z (VectorField.mlieBracket (𝓡 2) X Y) x -
          surface.surfaceCovariantDerivative data (VectorField.mlieBracket (𝓡 2) X Y) Z x) := by
      rw [surface.surfaceCovariantDerivative_bracket data hY hZ, surface.surfaceCovariantDerivative_bracket data hZ hX,
        surface.surfaceCovariantDerivative_bracket data hX hY]
      simp only [surfaceCurvatureOnFields, Pi.sub_apply]
      abel
    _ = VectorField.mlieBracket (𝓡 2) X (VectorField.mlieBracket (𝓡 2) Y Z) x +
        VectorField.mlieBracket (𝓡 2) Y (VectorField.mlieBracket (𝓡 2) Z X) x +
        VectorField.mlieBracket (𝓡 2) Z (VectorField.mlieBracket (𝓡 2) X Y) x := by
      exact congrArg₂ (· + ·) (congrArg₂ (· + ·) htX htY) htZ
    _ = 0 := by
      rw [VectorField.mlieBracket_swap (V := Z) (W := X), hnegative, hJacobi,
        VectorField.mlieBracket_swap (V := Z) (W := VectorField.mlieBracket (𝓡 2) X Y)]
      simp only [Pi.neg_apply]
      abel

theorem surfaceCurvatureOnFields_congr_first (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    {X X' Y Z : SurfaceVectorField S} {x : S}
    (hX : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y => TotalSpace.mk' SurfacePoint y (X y)) x)
    (hX' : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y => TotalSpace.mk' SurfacePoint y (X' y)) x)
    (hZ : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y => TotalSpace.mk' SurfacePoint y (Z y)) x)
    (hvalue : X x = X' x) :
    surface.surfaceCurvatureOnFields data X Y Z x = surface.surfaceCurvatureOnFields data X' Y Z x := by
  have hoperation : SmoothManifoldTensorialAt (fun U => surface.surfaceCurvatureOnFields data U Y Z x) x := {
    add := fun hU hU' => surface.surfaceCurvatureOnFields_add_left data hU hU' hZ
    smul := fun hf hU => surface.surfaceCurvatureOnFields_smul_left data (hf.mdifferentiableAt (by simp)) hU hZ
  }
  exact hoperation.pointwise hX hX' hvalue

theorem surfaceCurvatureOnFields_congr_middle (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    {X Y Y' Z : SurfaceVectorField S} {x : S}
    (hY : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y => TotalSpace.mk' SurfacePoint y (Y y)) x)
    (hY' : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y => TotalSpace.mk' SurfacePoint y (Y' y)) x)
    (hZ : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y => TotalSpace.mk' SurfacePoint y (Z y)) x)
    (hvalue : Y x = Y' x) :
    surface.surfaceCurvatureOnFields data X Y Z x = surface.surfaceCurvatureOnFields data X Y' Z x := by
  have hoperation : SmoothManifoldTensorialAt (fun U => surface.surfaceCurvatureOnFields data X U Z x) x := {
    add := fun hU hU' => surface.surfaceCurvatureOnFields_add_middle data hU hU' hZ
    smul := fun hf hU => surface.surfaceCurvatureOnFields_smul_middle data (hf.mdifferentiableAt (by simp)) hU hZ
  }
  exact hoperation.pointwise hY hY' hvalue

theorem surfaceCurvatureOnFields_congr_last (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    {X Y Z Z' : SurfaceVectorField S} {x : S}
    (hX : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y => TotalSpace.mk' SurfacePoint y (X y)) x)
    (hY : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y => TotalSpace.mk' SurfacePoint y (Y y)) x)
    (hZ : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y => TotalSpace.mk' SurfacePoint y (Z y)) x)
    (hZ' : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y => TotalSpace.mk' SurfacePoint y (Z' y)) x)
    (hvalue : Z x = Z' x) :
    surface.surfaceCurvatureOnFields data X Y Z x = surface.surfaceCurvatureOnFields data X Y Z' x := by
  have hfirst := surface.surfaceCurvatureOnFields_congr_first data (Y := X) hZ hZ' hY hvalue
  have hmiddle := surface.surfaceCurvatureOnFields_congr_middle data (X := Y) hZ hZ' hX hvalue
  have hleft := surface.surfaceCurvatureOnFields_bianchi data hX hY hZ
  have hright := surface.surfaceCurvatureOnFields_bianchi data hX hY hZ'
  rw [hfirst, hmiddle] at hleft
  exact add_right_cancel (add_right_cancel (hleft.trans hright.symm))

/-- The curvature value on tangent vectors, using smooth local extensions. -/
def surfaceRiemannValue (surface : EmbeddedSurface M S) (data : SmoothInitialData M) (x : S) (u v w : SurfaceTangent x) :
    SurfaceTangent x :=
  surface.surfaceCurvatureOnFields data (extend SurfacePoint u) (extend SurfacePoint v)
    (extend SurfacePoint w) x

theorem surfaceRiemannValue_eq (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    {X Y Z : SurfaceVectorField S} {x : S}
    (hX : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y => TotalSpace.mk' SurfacePoint y (X y)) x)
    (hY : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y => TotalSpace.mk' SurfacePoint y (Y y)) x)
    (hZ : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y => TotalSpace.mk' SurfacePoint y (Z y)) x) :
    surface.surfaceRiemannValue data x (X x) (Y x) (Z x) = surface.surfaceCurvatureOnFields data X Y Z x := by
  have hExtend (v : SurfaceTangent x) : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y => TotalSpace.mk' SurfacePoint y (extend SurfacePoint v y)) x :=
    contMDiffAt_extend (𝓡 2) SurfacePoint v
  unfold surfaceRiemannValue
  trans surface.surfaceCurvatureOnFields data X (extend SurfacePoint (Y x)) (extend SurfacePoint (Z x)) x
  · exact surface.surfaceCurvatureOnFields_congr_first data (hExtend _) hX (hExtend _) (by simp)
  trans surface.surfaceCurvatureOnFields data X Y (extend SurfacePoint (Z x)) x
  · exact surface.surfaceCurvatureOnFields_congr_middle data (hExtend _) hY (hExtend _) (by simp)
  exact surface.surfaceCurvatureOnFields_congr_last data hX hY (hExtend _) hZ (by simp)

end EmbeddedSurface

end

end JSPPenrose
