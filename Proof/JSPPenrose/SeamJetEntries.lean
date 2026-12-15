import JSPPenrose.FullMetricMomentum
import JSPPenrose.SeamJetBasics

/-! Entrywise continuity of the coordinate connection and its first variation on an invertible family. -/
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 210000
namespace JSPPenrose.CollarCoordinates
open Matrix Filter Set Metric
open scoped Matrix.Norms.Elementwise
open scoped Topology ContDiff


variable {X : Type*} [TopologicalSpace X] {x : X}
    {g T : X → CovariantTensor}
    {F H : X → SpatialIndex → CovariantTensor}
    {A : X → SpatialIndex → SpatialIndex → CovariantTensor}

theorem seamJetSum {A B : Type*} [TopologicalSpace A] {a : A}
    {s : Finset B} {f : A → B → ℝ} (h : ∀ i, ContinuousAt (fun x => f x i) a) :
    ContinuousAt (fun x => ∑ i ∈ s, f x i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (continuousAt_const (y := (0:ℝ)) (x := a))
  | @insert i t hnot hi =>
    simp only [Finset.sum_insert hnot]
    exact (h i).add hi


theorem seamEntry (hg : ContinuousAt g x) (i j : SpatialIndex) :
    ContinuousAt (fun t => g t i j) x :=
  (tensorEntryMap i j).continuous.continuousAt.comp hg

theorem seamFirst (h : ContinuousAt F x) (i j k : SpatialIndex) :
    ContinuousAt (fun t => F t i j k) x :=
  seamEntry (g := fun t => F t i) ((continuous_apply i).continuousAt.comp h) j k

theorem seamSecond (h : ContinuousAt A x) (i j k l : SpatialIndex) :
    ContinuousAt (fun t => A t i j k l) x :=
  seamFirst (F := fun t => A t i) ((continuous_apply i).continuousAt.comp h) j k l

theorem seamChristoffel (hi : ContinuousAt (fun t => (g t)⁻¹) x)
    (hf : ContinuousAt F x) (u i j : SpatialIndex) :
    ContinuousAt (fun t => metricChristoffelJet (g t) (F t) u i j) x := by
  unfold metricChristoffelJet
  apply ContinuousAt.div_const
  refine seamJetSum (fun k => ?_)
  exact (seamEntry hi u k).mul
    (((seamFirst hf i k j).add (seamFirst hf j i k)).sub (seamFirst hf k i j))

theorem seamChristoffelChange (hi : ContinuousAt (fun t => (g t)⁻¹) x)
    (hf : ContinuousAt F x) (ha : ContinuousAt A x) (d u i j : SpatialIndex) :
    ContinuousAt (fun t => metricChristoffelDerivativeJet (g t) (F t) (A t) d u i j) x := by
  unfold metricChristoffelDerivativeJet
  apply ContinuousAt.div_const
  refine seamJetSum (fun k => ?_)
  have ha₁ : ContinuousAt (fun t => ∑ r, ∑ c, (g t)⁻¹ u r * F t d r c * (g t)⁻¹ c k) x := by
    refine seamJetSum (fun r => ?_)
    refine seamJetSum (fun c => ?_)
    exact ((seamEntry hi u r).mul (seamFirst hf d r c)).mul (seamEntry hi c k)
  have hb := ((seamFirst hf i k j).add (seamFirst hf j i k)).sub (seamFirst hf k i j)
  have hc := ((seamSecond ha d i k j).add (seamSecond ha d j i k)).sub (seamSecond ha d k i j)
  exact (ha₁.neg.mul hb).add ((seamEntry hi u k).mul hc)

end JSPPenrose.CollarCoordinates

