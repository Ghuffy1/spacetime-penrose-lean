module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
A smooth-germ tensoriality criterion for finite-dimensional real manifolds.
The proof uses the actual tangent bundle local frame and its coefficients.
It extends the existing three-dimensional criterion to any model space.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

open Bundle FiberBundle
open scoped Manifold ContDiff Topology

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {A : Type*} [AddCommGroup A] [Module ℝ A]

structure SmoothManifoldTensorialAt (operation : (∀ point : N, TangentSpace I point) → A) (x : N) : Prop where
  add {X Y : (∀ point : N, TangentSpace I point)}
    (hX : ContMDiffAt I I.tangent ∞
      (fun y => TotalSpace.mk' E y (X y)) x)
    (hY : ContMDiffAt I I.tangent ∞
      (fun y => TotalSpace.mk' E y (Y y)) x) :
    operation (X + Y) = operation X + operation Y
  smul {f : N → ℝ} {X : (∀ point : N, TangentSpace I point)}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x)
    (hX : ContMDiffAt I I.tangent ∞
      (fun y => TotalSpace.mk' E y (X y)) x) :
    operation (f • X) = f x • operation X

namespace SmoothManifoldTensorialAt

variable {operation : (∀ point : N, TangentSpace I point) → A} {x : N}

theorem zero (h : SmoothManifoldTensorialAt operation x) : operation 0 = 0 := by
  have hzero : ContMDiffAt I I.tangent ∞
      (fun y => TotalSpace.mk' E y ((0 : (∀ point : N, TangentSpace I point)) y)) x :=
    contMDiffAt_zeroSection ℝ (TangentSpace I : N → Type _)
  simpa using h.smul (f := fun _ => (0 : ℝ)) contMDiffAt_const hzero

theorem congr_germ (h : SmoothManifoldTensorialAt operation x)
    {X Y : (∀ point : N, TangentSpace I point)}
    (hX : ContMDiffAt I I.tangent ∞
      (fun y => TotalSpace.mk' E y (X y)) x)
    (hY : ContMDiffAt I I.tangent ∞
      (fun y => TotalSpace.mk' E y (Y y)) x)
    (hXY : X =ᶠ[𝓝 x] Y) : operation X = operation Y := by
  classical
  let cutoff (y : N) : ℝ := if X y = Y y then 1 else 0
  have hx : cutoff x = 1 := by simp [cutoff, hXY.self_of_nhds]
  have hcutoff : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ cutoff x := by
    apply (show ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun _ : N => (1 : ℝ)) x from contMDiffAt_const).congr_of_eventuallyEq
    exact hXY.mono fun y hy => by simp [cutoff, hy]
  have hfields : cutoff • X = cutoff • Y := by
    funext y
    by_cases hy : X y = Y y <;> simp [cutoff, hy]
  calc
    operation X = operation (cutoff • X) := by rw [h.smul hcutoff hX, hx, one_smul]
    _ = operation (cutoff • Y) := congrArg operation hfields
    _ = operation Y := by rw [h.smul hcutoff hY, hx, one_smul]

theorem sum (h : SmoothManifoldTensorialAt operation x) {ι : Type*} (indices : Finset ι)
    (fields : ι → (∀ point : N, TangentSpace I point))
    (hfields : ∀ i ∈ indices, ContMDiffAt I I.tangent ∞
      (fun y => TotalSpace.mk' E y (fields i y)) x) :
    operation (fun y => ∑ i ∈ indices, fields i y) = ∑ i ∈ indices, operation (fields i) := by
  classical
  induction indices using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change operation (0 : (∀ point : N, TangentSpace I point)) = 0
    exact h.zero
  | @insert i indices hi ih =>
    have hi' := hfields i (Finset.mem_insert_self i indices)
    have hrest : ∀ j ∈ indices, ContMDiffAt I I.tangent ∞
        (fun y => TotalSpace.mk' E y (fields j y)) x :=
      fun j hj => hfields j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    change operation (fields i + (fun y => ∑ j ∈ indices, fields j y)) = _
    exact (h.add hi' (ContMDiffAt.sum_section hrest)).trans
      (congrArg (fun value => operation (fields i) + value) (ih hrest))

theorem pointwise (h : SmoothManifoldTensorialAt operation x)
    {X Y : (∀ point : N, TangentSpace I point)}
    (hX : ContMDiffAt I I.tangent ∞
      (fun y => TotalSpace.mk' E y (X y)) x)
    (hY : ContMDiffAt I I.tangent ∞
      (fun y => TotalSpace.mk' E y (Y y)) x)
    (hXY : X x = Y x) : operation X = operation Y := by
  classical
  let trivialization := trivializationAt E (TangentSpace I : N → Type _) x
  let basis := Module.finBasis ℝ E
  let frame := trivialization.localFrame basis
  let coeff := trivialization.localFrameCoeff I basis
  have hx : x ∈ trivialization.baseSet := mem_baseSet_trivializationAt E _ x
  have hframe (i : Fin (Module.finrank ℝ E)) : ContMDiffAt I I.tangent ∞
      (fun y => TotalSpace.mk' E y (frame i y)) x :=
    (trivialization.isLocalFrameOn_localFrame_baseSet I ∞ basis).contMDiffAt
      trivialization.open_baseSet hx i
  have hcoeff {field : (∀ point : N, TangentSpace I point)}
      (hfield : ContMDiffAt I I.tangent ∞
        (fun y => TotalSpace.mk' E y (field y)) x) (i : Fin (Module.finrank ℝ E)) :
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => coeff i y (field y)) x :=
    contMDiffAt_localFrameCoeff basis hx hfield i
  have expand {field : (∀ point : N, TangentSpace I point)}
      (hfield : ContMDiffAt I I.tangent ∞
        (fun y => TotalSpace.mk' E y (field y)) x) :
      operation field = ∑ i, coeff i x (field x) • operation (frame i) := by
    let pieces (i : Fin (Module.finrank ℝ E)) : (∀ point : N, TangentSpace I point) :=
      (fun y => coeff i y (field y)) • frame i
    have hpieces i : ContMDiffAt I I.tangent ∞
        (fun y => TotalSpace.mk' E y (pieces i y)) x :=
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

end SmoothManifoldTensorialAt

end JSPPenrose
