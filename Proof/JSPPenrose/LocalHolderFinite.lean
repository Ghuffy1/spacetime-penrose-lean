import JSPPenrose.LocalHolderCalculus

/-! Hölder estimates for arrays, tensor entries and first differentials. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open TopologicalSpace EllipticPdes EllipticPdes.Embedding WeakRegularizedSource
open CompactFlatHessian VectorWeakChain


variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem HolderAtZero.add {u v : SpatialPoint → X} (a : HolderAtZero u) (b : HolderAtZero v) :
    HolderAtZero (fun x => u x + v x) :=
  (a.pair b).comp (v := fun p : X × X => p.1 + p.2) (contDiffAt_fst.add contDiffAt_snd)

theorem HolderAtZero.sub {u v : SpatialPoint → X} (a : HolderAtZero u) (b : HolderAtZero v) :
    HolderAtZero (fun x => u x - v x) :=
  (a.pair b).comp (v := fun p : X × X => p.1 - p.2) (contDiffAt_fst.sub contDiffAt_snd)

theorem HolderAtZero.mul {u v : SpatialPoint → ℝ} (a : HolderAtZero u) (b : HolderAtZero v) :
    HolderAtZero (fun x => u x * v x) :=
  (a.pair b).comp (v := fun p : ℝ × ℝ => p.1 * p.2) (contDiffAt_fst.mul contDiffAt_snd)

theorem holder_sum {ι : Type*} (s : Finset ι) {f : ι → SpatialPoint → X}
    (h : ∀ i, HolderAtZero (f i)) : HolderAtZero (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact holder_of_C1 contDiffAt_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem holder_pi {ι : Type*} [Fintype ι] {f : SpatialPoint → ι → X}
    (h : ∀ i, HolderAtZero (fun x => f x i)) : HolderAtZero f := by
  classical
  let g (i : ι) : SpatialPoint → ι → X := fun x j => if j = i then f x i else 0
  have a (i : ι) : HolderAtZero (g i) := by
    apply (h i).comp (v:=fun u j => if j = i then u else 0)
    apply contDiffAt_pi.mpr
    intro j
    by_cases hj : j = i
    · simpa only [hj,ite_true] using! (contDiffAt_id (𝕜 := ℝ) (n:=1) (x := f 0 i))
    simp only [ite_eq_right hj]
    exact contDiffAt_const
  apply (holder_sum Finset.univ a).congr
  exact Eventually.of_forall fun x => by
    ext j
    simp [Finset.sum_apply,g]

theorem holder_matrix {f : SpatialPoint → CovariantTensor}
    (h : ∀ i j, HolderAtZero (fun x => f x i j)) : HolderAtZero f := by
  exact holder_pi (f := fun x i j => f x i j) fun i => holder_pi (h i)

theorem HolderAtZero.component {f : SpatialPoint → SpatialPoint} (h : HolderAtZero f)
    (i : SpatialIndex) : HolderAtZero (fun x => f x i) :=
  h.comp (v:=fun p : SpatialPoint => p i) ((contDiffAt_piLp 2).mp
    (contDiffAt_id (𝕜 := ℝ) (n:=1) (x:=f 0)) i)

theorem HolderAtZero.differential {f : SpatialPoint → ℝ}
    (h : HolderAtZero (_root_.gradient f)) : HolderAtZero (fderiv ℝ f) := by
  have a := h.comp (v:=InnerProductSpace.toDual ℝ SpatialPoint)
    (InnerProductSpace.toDual ℝ SpatialPoint).contDiff.contDiffAt
  exact a.congr (Eventually.of_forall fun x => by simp [_root_.gradient])

end JSPPenrose.FixedProfileJet.ExhaustionData
