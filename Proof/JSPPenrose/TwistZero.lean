import JSPPenrose.TwistOuter

/-! Any positive twist density would give a fixed local contribution on every sufficiently large cutoff. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

variable [T2Space X]
local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩

variable {η : X → ℝ} {a : ℝ}

variable {K : Set X} {b : ℝ} {g : X → ℝ}

def SmallTails (R : Potentials d) : Prop :=
  ∀ K : Set X, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ T : Tail R K,
    (∫ y, T.majorant y ∂d.volume) < ε

namespace Conditions
variable (D : Conditions R)
include D

lemma sign (η : X → ℝ) (hr : ∀ y, η y ∈ Icc (0:ℝ) 1) (a : ℝ) (x : X) :
    0 ≤ positivePart R η a x := by
  by_cases hx : x ∈ (𝓡∂ 3).interior X
  · exact div_nonneg (mul_nonneg (mul_nonneg (hr x).1 (rise_range a _).1)
      (D.toEquations.nonnegative (D.positive x hx))) (sq_nonneg _)
  simp [positivePart,D.boundary _ hx]

theorem zero (e : AsymptoticEnd X) (ht : SmallTails R) (hn : 0 < R.N x) :
    numerator R x = 0 := by
  let : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  let : IsLocallyFiniteMeasure d.volume := d.volume_isLocallyFinite
  let : d.volume.IsOpenPosMeasure := d.volume_isOpenPosMeasure
  have hx : x ∈ (𝓡∂ 3).interior X :=
    Classical.byContradiction fun h => hn.ne' (D.boundary x h)
  by_contra h
  have hn' : 0 < numerator R x := lt_of_le_of_ne
    (D.toEquations.nonnegative (D.positive x hx)) (Ne.symm h)
  let A (y : X) := numerator R y / R.N y ^ 2
  have ha : 0 < A x := div_pos hn' (sq_pos_of_pos hn)
  have hs : ContinuousAt A x :=
    (continuous_numerator R).continuousAt.div (R.regular.continuous.continuousAt.pow 2)
      (pow_ne_zero 2 hn.ne')
  have hb : ∀ᶠ y in 𝓝 x, A x / 2 < A y ∧ R.N x / 2 < R.N y :=
    (hs.eventually (lt_mem_nhds (half_lt_self ha))).and
      (R.regular.continuous.continuousAt.eventually (lt_mem_nhds (half_lt_self hn)))
  obtain ⟨K,hk,hsub,hc⟩ := local_compact_nhds hb
  let w := K.indicator (fun _ => A x / 2)
  have hw : Integrable w d.volume := (integrable_indicator_iff hc.measurableSet).mpr
    (continuousOn_const.integrableOn_compact hc)
  have hw0 : 0 ≤ w := by
    intro y
    by_cases hy : y ∈ K
    · rw [show w y = A x / 2 from indicator_of_mem hy _]
      exact (half_pos ha).le
    rw [show w y = 0 from indicator_of_notMem hy _]
    exact le_rfl
  have hpos : 0 < ∫ y, w y ∂d.volume := by
    rw [integral_pos_iff_support_of_nonneg hw0 hw]
    refine Measure.measure_pos_of_mem_nhds d.volume (mem_of_superset hk ?_)
    intro y hy
    exact show w y ≠ 0 by rw [show w y = A x / 2 from indicator_of_mem hy _]; exact (half_pos ha).ne'
  obtain ⟨T,hT⟩ := ht K hc _ hpos
  apply hT.not_ge
  apply T.comparison D e hw
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show 0 < R.N x / 4 by positivity))] with a hp he
  intro y
  by_cases hy : y ∈ K
  · have hh : A x / 2 < A y ∧ R.N x / 2 < R.N y := hsub hy
    have hg : 2*a < R.N y := by linarith
    rw [show w y = A x / 2 from indicator_of_mem hy _,positivePart,T.onSet y hy,
      (rise_one hp hg).self_of_nhds,one_mul,one_mul]
    exact hh.1.le
  rw [show w y = 0 from indicator_of_notMem hy _]
  exact D.sign _ T.range a y

end Conditions
end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
