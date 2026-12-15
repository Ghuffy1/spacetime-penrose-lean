import JSPPenrose.LocalFirstHolder

/-! Directional derivatives, principal part and local data for linear divergence equations. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open TopologicalSpace EllipticPdes EllipticPdes.Embedding WeakRegularizedSource
open CompactFlatHessian VectorWeakChain


abbrev LinearField := SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint

def linFlux (A : LinearField) (u : SpatialPoint × SpatialPoint) := A u.1 u.2

theorem linear_joint_derivative (A : LinearField) (x v : SpatialPoint)
    (h : ContDiffAt ℝ 1 A x) (a b : SpatialPoint) :
    fderiv ℝ (linFlux A) (x,v) (a,b) = A x b + (fderiv ℝ A x a) v := by
  have hd := ((h.differentiableAt one_ne_zero).hasFDerivAt.comp (x,v)
    (hasFDerivAt_fst (𝕜:=ℝ) (p:=(x,v)))).clm_apply
      (hasFDerivAt_snd (𝕜:=ℝ) (p:=(x,v)))
  exact congrArg (fun L : SpatialPoint × SpatialPoint →L[ℝ] SpatialPoint => L (a,b)) hd.fderiv

theorem linear_joint_principal (A : LinearField) (f : SpatialPoint → ℝ)
    {x : SpatialPoint} (h : ContDiffAt ℝ 1 A x) :
    jointFluxPrincipal (linFlux A) f x = A x := by
  ext v : 1
  change fderiv ℝ (linFlux A) (x, _root_.gradient f x) (0,v) = _
  rw [linear_joint_derivative A _ _ h]
  simp

theorem linear_joint_spatial (A : LinearField) (f : SpatialPoint → ℝ) (i : SpatialIndex)
    {x : SpatialPoint} (h : ContDiffAt ℝ 1 A x) :
    jointFluxSpatial (linFlux A) f i x = dir A i x (_root_.gradient f x) := by
  unfold jointFluxSpatial dir
  rw [linear_joint_derivative A _ _ h,map_zero,zero_add]

theorem linear_joint_holder {A : LinearField} {s f : SpatialPoint → ℝ} (ha : FirstHolder A)
    (hs : HolderAtZero s) (hf : HolderAtZero (_root_.gradient f)) :
    ∃ U ∈ 𝓝 (0:SpatialPoint), ∃ C α : ℝ≥0, 0 < α ∧
      HolderOnWith C α (jointFluxPrincipal (linFlux A) f) U ∧
      ∀ i, HolderOnWith C α (fun x => -(jointFluxSpatial (linFlux A) f i x +
        s x • spatialDirection i)) U := by
  have a : HolderAtZero (jointFluxPrincipal (linFlux A) f) :=
    (holder_of_C1 ha.regular).congr ((ha.regular.eventually (by simp)).mono
      (fun _ hx => linear_joint_principal A f hx))
  let b := fun x i => -(jointFluxSpatial (linFlux A) f i x + s x • spatialDirection i)
  have hb : HolderAtZero b := by
    apply holder_pi
    intro i
    have m : HolderAtZero (fun x => s x • spatialDirection i) :=
      hs.comp (v:=fun q : ℝ => q • spatialDirection i) (contDiffAt_id.smul contDiffAt_const)
    have t := ((ha.holder i).apply_map hf).add m
    apply (t.comp (v:=fun v : SpatialPoint => -v) contDiffAt_id.neg).congr
    filter_upwards [ha.regular.eventually (by simp)] with x hx
    simp only [b,Function.comp_apply,linear_joint_spatial A f i hx]
  obtain ⟨U,hu,C,α,hα,hold⟩ := a.pair hb
  refine ⟨U,hu,C,α,hα,?_,?_⟩
  · intro x hx y hy
    have d := hold x hx y hy
    rw [Prod.edist_eq] at d
    exact (max_le_iff.mp d).1
  intro i x hx y hy
  have d := hold x hx y hy
  rw [Prod.edist_eq] at d
  exact edist_pi_le_iff.mp (max_le_iff.mp d).2 i

end JSPPenrose.FixedProfileJet.ExhaustionData
