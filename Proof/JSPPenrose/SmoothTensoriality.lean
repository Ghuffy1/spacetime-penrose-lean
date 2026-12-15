module

public import JSPPenrose.IntrinsicConnection
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-!
A smooth-germ version of the tensoriality criterion. Curvature involves two
derivatives, so its field-level identities are used on smooth sections.
The local-frame argument follows mathlib's `TensorialAt.pointwise` criterion.
-/

@[expose] public section

namespace JSPPenrose

open Bundle FiberBundle
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]
  {A : Type*} [AddCommGroup A] [Module ℝ A]

structure SmoothTensorialAt (operation : SpatialVectorField M → A) (x : M) : Prop where
  add {X Y : SpatialVectorField M}
    (hX : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (X y)) x)
    (hY : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (Y y)) x) :
    operation (X + Y) = operation X + operation Y
  smul {f : M → ℝ} {X : SpatialVectorField M}
    (hf : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f x)
    (hX : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (X y)) x) :
    operation (f • X) = f x • operation X

namespace SmoothTensorialAt

variable {operation : SpatialVectorField M → A} {x : M}

theorem zero (h : SmoothTensorialAt operation x) : operation 0 = 0 := by
  have hzero : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y ((0 : SpatialVectorField M) y)) x :=
    contMDiffAt_zeroSection ℝ (SpatialTangent : M → Type _)
  simpa using h.smul (f := fun _ => (0 : ℝ)) contMDiffAt_const hzero

theorem congr_germ (h : SmoothTensorialAt operation x)
    {X Y : SpatialVectorField M}
    (hX : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (X y)) x)
    (hY : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (Y y)) x)
    (hXY : X =ᶠ[𝓝 x] Y) : operation X = operation Y := by
  classical
  let cutoff (y : M) : ℝ := if X y = Y y then 1 else 0
  have hx : cutoff x = 1 := by simp [cutoff, hXY.self_of_nhds]
  have hcutoff : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff x := by
    apply (show ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
      (fun _ : M => (1 : ℝ)) x from contMDiffAt_const).congr_of_eventuallyEq
    exact hXY.mono fun y hy => by simp [cutoff, hy]
  have hfields : cutoff • X = cutoff • Y := by
    funext y
    by_cases hy : X y = Y y <;> simp [cutoff, hy]
  calc
    operation X = operation (cutoff • X) := by rw [h.smul hcutoff hX, hx, one_smul]
    _ = operation (cutoff • Y) := congrArg operation hfields
    _ = operation Y := by rw [h.smul hcutoff hY, hx, one_smul]

theorem sum (h : SmoothTensorialAt operation x) {ι : Type*} (indices : Finset ι)
    (fields : ι → SpatialVectorField M)
    (hfields : ∀ i ∈ indices, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (fields i y)) x) :
    operation (fun y => ∑ i ∈ indices, fields i y) = ∑ i ∈ indices, operation (fields i) := by
  classical
  induction indices using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change operation (0 : SpatialVectorField M) = 0
    exact h.zero
  | @insert i indices hi ih =>
    have hi' := hfields i (Finset.mem_insert_self i indices)
    have hrest : ∀ j ∈ indices, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
        (fun y => TotalSpace.mk' SpatialPoint y (fields j y)) x :=
      fun j hj => hfields j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    change operation (fields i + (fun y => ∑ j ∈ indices, fields j y)) = _
    exact (h.add hi' (ContMDiffAt.sum_section hrest)).trans
      (congrArg (fun value => operation (fields i) + value) (ih hrest))

theorem pointwise (h : SmoothTensorialAt operation x)
    {X Y : SpatialVectorField M}
    (hX : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (X y)) x)
    (hY : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (Y y)) x)
    (hXY : X x = Y x) : operation X = operation Y := by
  classical
  let trivialization := trivializationAt SpatialPoint (SpatialTangent : M → Type _) x
  let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
  let frame := trivialization.localFrame basis
  let coeff := trivialization.localFrameCoeff (𝓡∂ 3) basis
  have hx : x ∈ trivialization.baseSet := mem_baseSet_trivializationAt SpatialPoint _ x
  have hframe (i : SpatialIndex) : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun y => TotalSpace.mk' SpatialPoint y (frame i y)) x :=
    (trivialization.isLocalFrameOn_localFrame_baseSet (𝓡∂ 3) ∞ basis).contMDiffAt
      trivialization.open_baseSet hx i
  have hcoeff {field : SpatialVectorField M}
      (hfield : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
        (fun y => TotalSpace.mk' SpatialPoint y (field y)) x) (i : SpatialIndex) :
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun y => coeff i y (field y)) x :=
    contMDiffAt_localFrameCoeff basis hx hfield i
  have expand {field : SpatialVectorField M}
      (hfield : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
        (fun y => TotalSpace.mk' SpatialPoint y (field y)) x) :
      operation field = ∑ i, coeff i x (field x) • operation (frame i) := by
    let pieces (i : SpatialIndex) : SpatialVectorField M :=
      (fun y => coeff i y (field y)) • frame i
    have hpieces i : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
        (fun y => TotalSpace.mk' SpatialPoint y (pieces i y)) x :=
      (hcoeff hfield i).smul_section (hframe i)
    calc
      operation field = operation (fun y => ∑ i, pieces i y) :=
        h.congr_germ hfield (ContMDiffAt.sum_section fun i _ => hpieces i)
          (trivialization.eventually_eq_localFrame_sum_coeff_smul basis hx)
      _ = ∑ i, operation (pieces i) := h.sum Finset.univ pieces (fun i _ => hpieces i)
      _ = ∑ i, coeff i x (field x) • operation (frame i) := by
        apply Finset.sum_congr rfl
        intro i _
        exact h.smul (hcoeff hfield i) (hframe i)
  rw [expand hX, expand hY, hXY]

end SmoothTensorialAt

end JSPPenrose
