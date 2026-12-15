import JSPPenrose.SecantRing

/-! Inversion and positive square roots for the normalized constraint test. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments.Feasible.Change
variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] {z : S} {x : T}
  {F G : ℝ → S → ℝ} {a b : ℝ} {u : S → ℝ}

lemma scale (h : Change F z a) (c : ℝ) :
    Change (fun s y => c * F s y) z (c*a) :=
  ((const c).mul h).congr (by ring)

lemma inv (h : Change F z a) (hne : F 0 z ≠ 0) :
    Change (fun s y => (F s y)⁻¹) z (-a / (F 0 z * F 0 z)) := by
  refine ⟨h.base.inv₀ hne, (h.limit.neg.div (h.value.mul h.base_limit) (mul_ne_zero hne hne)).congr' ?_⟩
  filter_upwards [h.value.eventually_ne hne,h.base_limit.eventually_ne hne] with p hp h0
  change -((F p.1 p.2 - F 0 p.2) / p.1) / (F p.1 p.2 * F 0 p.2) =
    ((F p.1 p.2)⁻¹ - (F 0 p.2)⁻¹) / p.1
  rw [← neg_div,div_right_comm]
  congr 1
  rw [div_eq_iff (mul_ne_zero hp h0)]
  field_simp
  ring

lemma sqrt (h : Change F z a) (hp : 0 < F 0 z) :
    Change (fun s y => Real.sqrt (F s y)) z (a / (2 * Real.sqrt (F 0 z))) := by
  rw [two_mul]
  refine ⟨h.base.sqrt,(h.limit.div (h.value.sqrt.add h.base_limit.sqrt)
    (by positivity)).congr' ?_⟩
  filter_upwards [h.value.eventually_const_lt hp,h.base_limit.eventually_const_lt hp] with p h1 h2
  have ht := Real.sqrt_pos.mpr h1
  have hs := Real.sqrt_pos.mpr h2
  rw [Pi.div_apply,div_right_comm]
  congr 1
  rw [div_eq_iff (add_pos ht hs).ne',mul_comm (_ - _),← sq_sub_sq,Real.sq_sqrt h1.le,Real.sq_sqrt h2.le]

lemma sum {ι : Type*} (I : Finset ι) {L : ι → ℝ → S → ℝ} {b : ι → ℝ}
    (h : ∀ i, Change (L i) z (b i)) :
    Change (fun s y => ∑ i ∈ I, L i s y) z (∑ i ∈ I, b i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (const (z:=z) 0)
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end Robinson.Moments.Feasible.Change

end JSPPenrose.FixedProfileJet.ExhaustionData
