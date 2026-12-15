module

public import JSPPenrose.IntrinsicRegularity
public import JSPPenrose.SmoothTensoriality

/-!
Curvature of the metric connection on vector fields, with convention
`R(X,Y)Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X,Y] Z`.
Smooth-germ tensoriality makes its value depend only on the tangent vectors
at the point of evaluation. `RiemannTensor.lean` bundles the trilinear map.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Bundle FiberBundle Manifold
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

namespace SmoothInitialData

def covariantDerivative (data : SmoothInitialData M) (X Y : SpatialVectorField M) :
    SpatialVectorField M := fun x => data.connection Y x (X x)

@[simp] theorem covariantDerivative_apply (data : SmoothInitialData M)
    (X Y : SpatialVectorField M) (x : M) :
    data.covariantDerivative X Y x = data.connection Y x (X x) := rfl

theorem covariantDerivative_add_left (data : SmoothInitialData M)
    (X X' Y : SpatialVectorField M) :
    data.covariantDerivative (X + X') Y =
      data.covariantDerivative X Y + data.covariantDerivative X' Y := by
  funext x
  exact map_add _ _ _

theorem covariantDerivative_neg_left (data : SmoothInitialData M)
    (X Y : SpatialVectorField M) :
    data.covariantDerivative (-X) Y = -data.covariantDerivative X Y := by
  funext x
  exact map_neg _ _

theorem covariantDerivative_smul_left (data : SmoothInitialData M)
    (f : M → ℝ) (X Y : SpatialVectorField M) :
    data.covariantDerivative (f • X) Y = f • data.covariantDerivative X Y := by
  funext x
  change data.connection Y x (f x • X x) = f x • data.connection Y x (X x)
  exact map_smul (data.connection Y x) (f x) (X x)

def curvatureOnFields (data : SmoothInitialData M) (X Y Z : SpatialVectorField M) :
    SpatialVectorField M :=
  data.covariantDerivative X (data.covariantDerivative Y Z) -
    data.covariantDerivative Y (data.covariantDerivative X Z) -
    data.covariantDerivative (VectorField.mlieBracket (𝓡∂ 3) X Y) Z

@[simp] theorem curvatureOnFields_self (data : SmoothInitialData M)
    (X Z : SpatialVectorField M) : data.curvatureOnFields X X Z = 0 := by
  funext x
  simp [curvatureOnFields, covariantDerivative, VectorField.mlieBracket_self]

theorem curvatureOnFields_swap (data : SmoothInitialData M)
    (X Y Z : SpatialVectorField M) :
    data.curvatureOnFields Y X Z = -data.curvatureOnFields X Y Z := by
  have hswap := VectorField.mlieBracket_swap (I := 𝓡∂ 3) (V := Y) (W := X)
  simp only [curvatureOnFields, hswap, covariantDerivative_neg_left]
  abel

theorem curvatureOnFields_smooth (data : SmoothInitialData M)
    {X Y Z : SpatialVectorField M} {x : M}
    (hX : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (X y)) x)
    (hY : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (Y y)) x)
    (hZ : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (Z y)) x) :
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (data.curvatureOnFields X Y Z y)) x := by
  let : IsManifold (𝓡∂ 3) (minSmoothness ℝ 2) M := by
    simpa using (inferInstance : IsManifold (𝓡∂ 3) 2 M)
  let : IsManifold (𝓡∂ 3) ((∞ : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡∂ 3) ∞ M)
  have hbracket : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (VectorField.mlieBracket (𝓡∂ 3) X Y y)) x :=
    hX.mlieBracket_vectorField hY (by simp)
  change ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
    (fun y => TotalSpace.mk' SpatialPoint y
      (data.connection (fun z => data.connection Z z (Y z)) y (X y) -
        data.connection (fun z => data.connection Z z (X z)) y (Y y) -
        data.connection Z y (VectorField.mlieBracket (𝓡∂ 3) X Y y))) x
  exact
    ((data.connection_apply_smooth hX (data.connection_apply_smooth hY hZ)).sub_section
      (data.connection_apply_smooth hY (data.connection_apply_smooth hX hZ))).sub_section
      (data.connection_apply_smooth hbracket hZ)

theorem curvatureOnFields_add_left (data : SmoothInitialData M)
    {X X' Y Z : SpatialVectorField M} {x : M}
    (hX : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (X y)) x)
    (hX' : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (X' y)) x)
    (hZ : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (Z y)) x) :
    data.curvatureOnFields (X + X') Y Z x =
      data.curvatureOnFields X Y Z x + data.curvatureOnFields X' Y Z x := by
  have hXZ := (data.connection_apply_smooth hX hZ).mdifferentiableAt (by simp)
  have hX'Z := (data.connection_apply_smooth hX' hZ).mdifferentiableAt (by simp)
  have hbracket := VectorField.mlieBracket_add_left
    (hX.mdifferentiableAt (by simp)) (hX'.mdifferentiableAt (by simp)) (W := Y)
  have hconnection : data.connection
      (data.covariantDerivative X Z + data.covariantDerivative X' Z) x =
      data.connection (data.covariantDerivative X Z) x +
        data.connection (data.covariantDerivative X' Z) x :=
    data.connection.isCovariantDerivativeOnUniv.add hXZ hX'Z
  simp only [curvatureOnFields, covariantDerivative_add_left, Pi.sub_apply]
  change _ - data.connection
    (data.covariantDerivative X Z + data.covariantDerivative X' Z) x (Y x) - _ = _
  rw [hconnection]
  simp only [covariantDerivative_apply, Pi.add_apply]
  rw [hbracket]
  simp only [map_add, add_apply]
  abel

theorem curvatureOnFields_smul_left (data : SmoothInitialData M)
    {f : M → ℝ} {X Y Z : SpatialVectorField M} {x : M}
    (hf : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) f x)
    (hX : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (X y)) x)
    (hZ : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (Z y)) x) :
    data.curvatureOnFields (f • X) Y Z x = f x • data.curvatureOnFields X Y Z x := by
  have hXZ := (data.connection_apply_smooth hX hZ).mdifferentiableAt (by simp)
  have hbracket := VectorField.mlieBracket_smul_left hf
    (hX.mdifferentiableAt (by simp)) (W := Y)
  have hconnection : data.connection (f • data.covariantDerivative X Z) x =
      f x • data.connection (data.covariantDerivative X Z) x +
        (mvfderiv (I := 𝓡∂ 3) f x).smulRight (data.covariantDerivative X Z x) :=
    data.connection.isCovariantDerivativeOnUniv.leibniz hXZ hf
  simp only [curvatureOnFields, covariantDerivative_smul_left, Pi.sub_apply]
  change _ - data.connection (f • data.covariantDerivative X Z) x (Y x) - _ = _
  rw [hconnection]
  simp only [covariantDerivative_apply, Pi.smul_apply']
  rw [hbracket]
  simp only [map_add, map_neg, map_smul, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_sub, neg_smul]
  abel

theorem curvatureOnFields_add_middle (data : SmoothInitialData M)
    {X Y Y' Z : SpatialVectorField M} {x : M}
    (hY : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (Y y)) x)
    (hY' : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (Y' y)) x)
    (hZ : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (Z y)) x) :
    data.curvatureOnFields X (Y + Y') Z x =
      data.curvatureOnFields X Y Z x + data.curvatureOnFields X Y' Z x := by
  rw [data.curvatureOnFields_swap (Y + Y') X Z]
  simp only [Pi.neg_apply]
  rw [data.curvatureOnFields_add_left hY hY' hZ,
    data.curvatureOnFields_swap X Y Z, data.curvatureOnFields_swap X Y' Z]
  simp [add_comm]

theorem curvatureOnFields_smul_middle (data : SmoothInitialData M)
    {f : M → ℝ} {X Y Z : SpatialVectorField M} {x : M}
    (hf : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) f x)
    (hY : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (Y y)) x)
    (hZ : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (Z y)) x) :
    data.curvatureOnFields X (f • Y) Z x = f x • data.curvatureOnFields X Y Z x := by
  rw [data.curvatureOnFields_swap (f • Y) X Z]
  simp only [Pi.neg_apply]
  rw [data.curvatureOnFields_smul_left hf hY hZ, data.curvatureOnFields_swap X Y Z]
  simp

theorem connection_sub (data : SmoothInitialData M)
    {Y Z : SpatialVectorField M} {x : M}
    (hY : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun y => TotalSpace.mk' SpatialPoint y (Y y)) x)
    (hZ : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun y => TotalSpace.mk' SpatialPoint y (Z y)) x) :
    data.connection (Y - Z) x = data.connection Y x - data.connection Z x := by
  have hneg : data.connection (-Z) x = -data.connection Z x := by
    simpa only [neg_one_smul] using
      data.connection.isCovariantDerivativeOnUniv.smul_const (-1 : ℝ) hZ
  rw [sub_eq_add_neg, data.connection.isCovariantDerivativeOnUniv.add hY
    (mdifferentiableAt_neg_section hZ), hneg, sub_eq_add_neg]

theorem covariantDerivative_bracket (data : SmoothInitialData M)
    {X Y Z : SpatialVectorField M} {x : M}
    (hY : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (Y y)) x)
    (hZ : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (Z y)) x) :
    data.covariantDerivative X (VectorField.mlieBracket (𝓡∂ 3) Y Z) x =
      data.covariantDerivative X (data.covariantDerivative Y Z) x -
        data.covariantDerivative X (data.covariantDerivative Z Y) x := by
  let : IsManifold (𝓡∂ 3) (minSmoothness ℝ 2) M := by
    simpa using (inferInstance : IsManifold (𝓡∂ 3) 2 M)
  let : IsManifold (𝓡∂ 3) ((∞ : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡∂ 3) ∞ M)
  have hbracket : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (VectorField.mlieBracket (𝓡∂ 3) Y Z y)) x :=
    hY.mlieBracket_vectorField hZ (by simp)
  have hYZ := data.connection_apply_smooth hY hZ
  have hZY := data.connection_apply_smooth hZ hY
  have hequal : ∀ᶠ y in 𝓝 x, VectorField.mlieBracket (𝓡∂ 3) Y Z y =
      (data.covariantDerivative Y Z - data.covariantDerivative Z Y) y := by
    filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp
      (hY.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)),
      (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp
      (hZ.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp))] with y hYy hZy
    exact (data.connection_torsion_free
      (hYy.mdifferentiableAt (by simp)) (hZy.mdifferentiableAt (by simp))).symm
  have hconnection := data.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hbracket.mdifferentiableAt (by simp))
    ((hYZ.sub_section hZY).mdifferentiableAt (by simp)) (by simp) hequal
  change data.connection (VectorField.mlieBracket (𝓡∂ 3) Y Z) x (X x) = _
  rw [hconnection, data.connection_sub (hYZ.mdifferentiableAt (by simp))
    (hZY.mdifferentiableAt (by simp))]
  rfl

theorem curvatureOnFields_bianchi (data : SmoothInitialData M)
    {X Y Z : SpatialVectorField M} {x : M}
    (hX : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (X y)) x)
    (hY : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (Y y)) x)
    (hZ : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (Z y)) x) :
    data.curvatureOnFields X Y Z x + data.curvatureOnFields Y Z X x +
      data.curvatureOnFields Z X Y x = 0 := by
  let : IsManifold (𝓡∂ 3) (minSmoothness ℝ 2) M := by
    simpa using (inferInstance : IsManifold (𝓡∂ 3) 2 M)
  let : IsManifold (𝓡∂ 3) (minSmoothness ℝ 3) M := by
    simpa using (inferInstance : IsManifold (𝓡∂ 3) 3 M)
  let : IsManifold (𝓡∂ 3) ((∞ : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡∂ 3) ∞ M)
  have hXY := hX.mlieBracket_vectorField hY (m := ⊤) (by simp)
  have hYZ := hY.mlieBracket_vectorField hZ (m := ⊤) (by simp)
  have hZX := hZ.mlieBracket_vectorField hX (m := ⊤) (by simp)
  have hXZ := hX.mlieBracket_vectorField hZ (m := ⊤) (by simp)
  have htX := data.connection_torsion_free (hX.mdifferentiableAt (by simp))
    (hYZ.mdifferentiableAt (by simp))
  have htY := data.connection_torsion_free (hY.mdifferentiableAt (by simp))
    (hZX.mdifferentiableAt (by simp))
  have htZ := data.connection_torsion_free (hZ.mdifferentiableAt (by simp))
    (hXY.mdifferentiableAt (by simp))
  have hJacobi := VectorField.leibniz_identity_mlieBracket_apply
    (hX.of_le (by simp)) (hY.of_le (by simp)) (hZ.of_le (by simp))
  have hnegative : VectorField.mlieBracket (𝓡∂ 3) Y
      (-VectorField.mlieBracket (𝓡∂ 3) X Z) x =
      -VectorField.mlieBracket (𝓡∂ 3) Y (VectorField.mlieBracket (𝓡∂ 3) X Z) x := by
    simpa only [neg_one_smul] using VectorField.mlieBracket_const_smul_right
      (V := Y) (c := (-1 : ℝ)) (hXZ.mdifferentiableAt (by simp))
  calc
    _ = (data.covariantDerivative X (VectorField.mlieBracket (𝓡∂ 3) Y Z) x -
          data.covariantDerivative (VectorField.mlieBracket (𝓡∂ 3) Y Z) X x) +
        (data.covariantDerivative Y (VectorField.mlieBracket (𝓡∂ 3) Z X) x -
          data.covariantDerivative (VectorField.mlieBracket (𝓡∂ 3) Z X) Y x) +
        (data.covariantDerivative Z (VectorField.mlieBracket (𝓡∂ 3) X Y) x -
          data.covariantDerivative (VectorField.mlieBracket (𝓡∂ 3) X Y) Z x) := by
      rw [data.covariantDerivative_bracket hY hZ, data.covariantDerivative_bracket hZ hX,
        data.covariantDerivative_bracket hX hY]
      simp only [curvatureOnFields, Pi.sub_apply]
      abel
    _ = VectorField.mlieBracket (𝓡∂ 3) X (VectorField.mlieBracket (𝓡∂ 3) Y Z) x +
        VectorField.mlieBracket (𝓡∂ 3) Y (VectorField.mlieBracket (𝓡∂ 3) Z X) x +
        VectorField.mlieBracket (𝓡∂ 3) Z (VectorField.mlieBracket (𝓡∂ 3) X Y) x := by
      exact congrArg₂ (· + ·) (congrArg₂ (· + ·) htX htY) htZ
    _ = 0 := by
      rw [VectorField.mlieBracket_swap (V := Z) (W := X), hnegative, hJacobi,
        VectorField.mlieBracket_swap (V := Z) (W := VectorField.mlieBracket (𝓡∂ 3) X Y)]
      simp only [Pi.neg_apply]
      abel

theorem curvatureOnFields_congr_first (data : SmoothInitialData M)
    {X X' Y Z : SpatialVectorField M} {x : M}
    (hX : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (X y)) x)
    (hX' : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (X' y)) x)
    (hZ : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (Z y)) x)
    (hvalue : X x = X' x) :
    data.curvatureOnFields X Y Z x = data.curvatureOnFields X' Y Z x := by
  have hoperation : SmoothTensorialAt (fun U => data.curvatureOnFields U Y Z x) x := {
    add := fun hU hU' => data.curvatureOnFields_add_left hU hU' hZ
    smul := fun hf hU => data.curvatureOnFields_smul_left (hf.mdifferentiableAt (by simp)) hU hZ
  }
  exact hoperation.pointwise hX hX' hvalue

theorem curvatureOnFields_congr_middle (data : SmoothInitialData M)
    {X Y Y' Z : SpatialVectorField M} {x : M}
    (hY : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (Y y)) x)
    (hY' : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (Y' y)) x)
    (hZ : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (Z y)) x)
    (hvalue : Y x = Y' x) :
    data.curvatureOnFields X Y Z x = data.curvatureOnFields X Y' Z x := by
  have hoperation : SmoothTensorialAt (fun U => data.curvatureOnFields X U Z x) x := {
    add := fun hU hU' => data.curvatureOnFields_add_middle hU hU' hZ
    smul := fun hf hU => data.curvatureOnFields_smul_middle (hf.mdifferentiableAt (by simp)) hU hZ
  }
  exact hoperation.pointwise hY hY' hvalue

theorem curvatureOnFields_congr_last (data : SmoothInitialData M)
    {X Y Z Z' : SpatialVectorField M} {x : M}
    (hX : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (X y)) x)
    (hY : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (Y y)) x)
    (hZ : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (Z y)) x)
    (hZ' : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (Z' y)) x)
    (hvalue : Z x = Z' x) :
    data.curvatureOnFields X Y Z x = data.curvatureOnFields X Y Z' x := by
  have hfirst := data.curvatureOnFields_congr_first (Y := X) hZ hZ' hY hvalue
  have hmiddle := data.curvatureOnFields_congr_middle (X := Y) hZ hZ' hX hvalue
  have hleft := data.curvatureOnFields_bianchi hX hY hZ
  have hright := data.curvatureOnFields_bianchi hX hY hZ'
  rw [hfirst, hmiddle] at hleft
  exact add_right_cancel (add_right_cancel (hleft.trans hright.symm))

/-- The curvature value on tangent vectors, using smooth local extensions. -/
def riemannValue (data : SmoothInitialData M) (x : M) (u v w : SpatialTangent x) :
    SpatialTangent x :=
  data.curvatureOnFields (extend SpatialPoint u) (extend SpatialPoint v)
    (extend SpatialPoint w) x

theorem riemannValue_eq (data : SmoothInitialData M)
    {X Y Z : SpatialVectorField M} {x : M}
    (hX : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (X y)) x)
    (hY : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (Y y)) x)
    (hZ : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (Z y)) x) :
    data.riemannValue x (X x) (Y x) (Z x) = data.curvatureOnFields X Y Z x := by
  have hExtend (v : SpatialTangent x) : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (extend SpatialPoint v y)) x :=
    contMDiffAt_extend (𝓡∂ 3) SpatialPoint v
  unfold riemannValue
  trans data.curvatureOnFields X (extend SpatialPoint (Y x)) (extend SpatialPoint (Z x)) x
  · exact data.curvatureOnFields_congr_first (hExtend _) hX (hExtend _) (by simp)
  trans data.curvatureOnFields X Y (extend SpatialPoint (Z x)) x
  · exact data.curvatureOnFields_congr_middle (hExtend _) hY (hExtend _) (by simp)
  exact data.curvatureOnFields_congr_last hX hY (hExtend _) hZ (by simp)

end SmoothInitialData

end

end JSPPenrose
