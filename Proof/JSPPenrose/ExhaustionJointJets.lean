import JSPPenrose.ExhaustionSequenceIndex

/-! Uniformly convergent first jets on an interior ball define continuous joint data on the tail and its limit. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

attribute [local instance] indexTopology indexOrder
open CompactFlatHessian CoupledWarp


def tailField {E : Type*} (N : ℕ) (f : ℕ → E) (g : E) (i : ℕ∞) : E :=
  if i = ⊤ then g else f (i.toNat + N)

theorem tail_top {E : Type*} (N : ℕ) (f : ℕ → E) (g : E) : tailField N f g ⊤ = g := by simp [tailField]

theorem tail_nat {E : Type*} (N : ℕ) (f : ℕ → E) (g : E) (i : ℕ) :
    tailField N f g i = f (i + N) := by
  simp [tailField]

theorem joint_tail {X E : Type*} [TopologicalSpace X] [MetricSpace E] {D : Set X}
    (N : ℕ) (u : ℕ∞ → X → E) {f : ℕ → X → E} {g : X → E}
    (top : u ⊤ = g) (nat : ∀ n : ℕ, u n = f (n + N))
    (reg : ∀ i, ContinuousOn (u i) D)
    (lim : TendstoUniformlyOn f g atTop D) :
    ContinuousOn (Function.uncurry u) (univ ×ˢ D) := by
  refine joint_of_sequence u reg (Metric.tendstoUniformlyOn_iff.mpr ?_)
  intro ε he
  have h : Tendsto (fun i : ℕ => i+N) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_right i N) tendsto_id
  filter_upwards [h.eventually (Metric.tendstoUniformlyOn_iff.mp lim ε he)] with n hn
  rw [top,nat]
  exact hn

theorem JetConvergence.joint {f : ℕ → SpatialPoint → ℝ} {g : SpatialPoint → ℝ}
    {R : ℝ} (lim : JetConvergence f g R) {D : Set SpatialPoint} (sub : D ⊆ ball 0 R)
    (N : ℕ) (reg : ∀ i, ∀ y ∈ D, ContDiffAt ℝ 1 (tailField N f g i) y) :
    ContinuousOn (Function.uncurry (tailField N f g)) (univ ×ˢ D) ∧
    ContinuousOn (fun z : ℕ∞ × SpatialPoint => _root_.gradient (tailField N f g z.1) z.2)
      (univ ×ˢ D) := by
  refine ⟨joint_tail N _ (tail_top N f g) (tail_nat N f g)
    (fun i y hy => (reg i y hy).continuousAt.continuousWithinAt) (lim.continuous_limit.mono sub),?_⟩
  have der := joint_tail N (fun i => fderiv ℝ (tailField N f g i))
    (f:=fun n => fderiv ℝ (f n)) (g:=fderiv ℝ g)
    (by rw [tail_top]) (fun n => by rw [tail_nat])
    (fun i y hy => ((reg i y hy).continuousAt_fderiv one_ne_zero).continuousWithinAt)
    (lim.derivative.mono sub)
  exact (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn der

end JSPPenrose.FixedProfileJet.ExhaustionData
