import JSPPenrose.HolderFirstJet

/-! Finite orders of Hölder regularity at the chart center. The exponent and neighborhood may decrease with the order. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open TopologicalSpace EllipticPdes EllipticPdes.Embedding WeakRegularizedSource
open CompactFlatHessian VectorWeakChain


variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n : ℕ} {u : SpatialPoint → E} {v : SpatialPoint → F}

def HigherHolder : ℕ → (SpatialPoint → E) → Prop
  | 0, f => HolderAtZero f
  | k+1, f => ContDiffAt ℝ 1 f 0 ∧ ∀ i, HigherHolder k (dir f i)

theorem HigherHolder.first (h : HigherHolder (n+1) u) : ContDiffAt ℝ 1 u 0 := by
  rw [HigherHolder] at h
  exact h.1

theorem HigherHolder.direction (h : HigherHolder (n+1) u) (i : SpatialIndex) :
    HigherHolder n (dir u i) := by
  rw [HigherHolder] at h
  exact h.2 i

theorem HigherHolder.lower (h : HigherHolder (n+1) u) : HigherHolder n u := by
  induction n generalizing u with
  | zero => exact holder_of_C1 h.first
  | succ k ih => exact ⟨h.first,fun i => ih (h.direction i)⟩

theorem HigherHolder.one (h : HigherHolder 1 u) : FirstHolder u :=
  ⟨h.first,fun i => h.direction i⟩

theorem HigherHolder.smooth (n : ℕ) (h : ContDiffAt ℝ (⊤:ℕ∞) u 0) : HigherHolder n u := by
  induction n generalizing u with
  | zero => exact holder_of_C1 (h.of_le (by simp))
  | succ k ih =>
    refine ⟨h.of_le (by simp),fun i => ih ?_⟩
    exact (h.fderiv_right (m:=(⊤:ℕ∞)) (by simp)).clm_apply contDiffAt_const

theorem HigherHolder.congr (h : HigherHolder n u) {w : SpatialPoint → E}
    (eq : w =ᶠ[𝓝 0] u) : HigherHolder n w := by
  induction n generalizing u w with
  | zero => exact HolderAtZero.congr h eq
  | succ k ih =>
    refine ⟨h.first.congr_of_eventuallyEq eq, fun i => ih (h.direction i) ?_⟩
    filter_upwards [eq.eventuallyEq_nhds] with x hx
    unfold dir
    rw [hx.fderiv_eq]

theorem HigherHolder.pair (a : HigherHolder n u) (b : HigherHolder n v) :
    HigherHolder n (fun x => (u x,v x)) := by
  induction n generalizing u v with
  | zero => exact HolderAtZero.pair a b
  | succ k ih =>
    refine ⟨a.first.prodMk b.first, fun i => ?_⟩
    apply (ih (a.direction i) (b.direction i)).congr
    filter_upwards [a.first.eventually_differentiableAt le_rfl,
      b.first.eventually_differentiableAt le_rfl] with x hx hy
    unfold dir
    rw [(hx.hasFDerivAt.prodMk hy.hasFDerivAt).fderiv]
    rfl

theorem HigherHolder.comp {g : E → F} (a : HigherHolder n u)
    (b : ContDiffAt ℝ (⊤:ℕ∞) g (u 0)) : HigherHolder n (g ∘ u) := by
  induction n generalizing E F with
  | zero => exact HolderAtZero.comp a (b.of_le (by simp))
  | succ k ih =>
    refine ⟨(b.of_le (by simp)).comp 0 a.first,fun i => ?_⟩
    have h : HigherHolder k (fderiv ℝ g ∘ u) := ih a.lower (b.fderiv_right (by simp))
    have apply := ih (h.pair (a.direction i))
      (g:=fun p : (E →L[ℝ] F) × E => p.1 p.2) (contDiffAt_fst.clm_apply contDiffAt_snd)
    apply apply.congr
    filter_upwards [a.first.eventually_differentiableAt le_rfl,
      a.first.continuousAt.eventually (b.eventually_differentiableAt (by simp))] with x hx hy
    unfold dir
    rw [fderiv_comp x hy hx]
    rfl

theorem higherHolder_pi {ι : Type} [Fintype ι] {f : SpatialPoint → ι → E}
    (h : ∀ i, HigherHolder n (fun x => f x i)) : HigherHolder n f := by
  induction n generalizing f with
  | zero => exact holder_pi h
  | succ k ih =>
    have reg : ContDiffAt ℝ 1 f 0 := contDiffAt_pi.mpr (fun i => (h i).first)
    refine ⟨reg,fun j => ih fun i => ?_⟩
    apply ((h i).direction j).congr
    filter_upwards [reg.eventually_differentiableAt le_rfl] with x hx
    let pr := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : ι => E) i)
    have hd := (pr.hasFDerivAt.comp x hx.hasFDerivAt).fderiv
    exact (congrArg (fun L : SpatialPoint →L[ℝ] E => L (spatialDirection j)) hd).symm

end JSPPenrose.FixedProfileJet.ExhaustionData
