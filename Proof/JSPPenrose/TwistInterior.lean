import JSPPenrose.TwistLogLimit

/-! Local integrability of the absolute normal current divided by the squared Killing norm. -/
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

def defect (R : Potentials d) (x : X) :=
  |mvfderiv (I := 𝓡∂ 3) R.N x (current R x)| / R.N x ^ 2

omit [T2Space X] in
lemma measurable_defect (R : Potentials d) : Measurable (defect R) := by
  have hd : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
      (fun x => mvfderiv (I := 𝓡∂ 3) R.N x (current R x)) :=
    fun x => (R.regular x).mvfderiv (current_reg R x) (by simp)
  exact hd.continuous.abs.measurable.div (R.regular.continuous.pow 2).measurable

omit [T2Space X] in
lemma defect_nonneg (R : Potentials d) (x : X) : 0 ≤ defect R x :=
  div_nonneg (abs_nonneg _) (sq_nonneg _)

lemma interior_support (e : AsymptoticEnd X)
    {K : Set X} (hc : IsCompact K) (hi : K ⊆ (𝓡∂ 3).interior X) :
    ∃ η : X → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ (𝓡∂ 3).interior X ∧ ∀ x ∈ K, η x = 1 := by
  let : SigmaCompactSpace X := e.sigmaCompactSpace
  let : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨A,hA,ha,ha'⟩ := exists_compact_between hc
    ((𝓡∂ 3).isOpen_interior (n := ∞) (by simp)) hi
  obtain ⟨η,hone,hzero,_⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (𝓡∂ 3) hc.isClosed ha (n := (⊤ : ℕ∞))
  have hs : tsupport η ⊆ A := by
    apply closure_minimal _ hA.isClosed
    intro x hx
    by_contra hn
    exact hx (hzero x hn)
  exact ⟨η,η.contMDiff,hA.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans ha',fun x hx => hone.self_of_nhdsSet x hx⟩

namespace Equations
variable (H : Equations R)
include H

theorem interior_integral (e : AsymptoticEnd X)
    (hu : ∀ x ∈ (𝓡∂ 3).interior X, 0 < R.u x)
    {K : Set X} (hc : IsCompact K) (hi : K ⊆ (𝓡∂ 3).interior X) :
    IntegrableOn (defect R) K d.volume := by
  let : IsLocallyFiniteMeasure d.volume := d.volume_isLocallyFinite
  obtain ⟨η,hη,hk,hs,he⟩ := interior_support e hc hi
  obtain ⟨C,hC,hg⟩ := compact_gradient d R.regular (fun x => (H.active x).2.1) hc hi
  have hp (x : X) (hx : x ∈ K) := hu x (hi hx)
  have hInv : ContinuousOn (fun x => (R.u x)⁻¹) K :=
    R.lapse.continuous.continuousOn.inv₀ fun x hx => (hp x hx).ne'
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hInv
  have hw : Continuous (fun x => d.metric.inner x (electric R x) (electric R x) + C / 2) :=
    (pair_reg d (electric_reg R) (electric_reg R)).continuous.add continuous_const
  have hw' := hw.continuousOn.integrableOn_compact (μ := d.volume) hc
  have hj := (H.limit e hu hη hk hs).integrableOn (s := K)
  apply (((hj.const_mul 2).add hw').const_mul B).mono' (measurable_defect R).aestronglyMeasurable
  filter_upwards [ae_restrict_mem hc.measurableSet] with x hx
  have hux := hp x hx
  have hbx := hB x hx
  rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hux)] at hbx
  have hee := inner_nonneg d x (electric R x)
  have h0 := H.cost_sign η 0 x
  change ‖defect R x‖ ≤ B * (2 * cost R η 0 x + (_ + C / 2))
  rw [Real.norm_eq_abs,abs_of_nonneg (defect_nonneg R x)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hbx (by positivity))
  rw [← div_eq_inv_mul,le_div_iff₀ hux]
  by_cases hn : 0 < R.N x
  · have hq := H.current_bound hux hn
    have ht : gradientSq d R.N x / (2 * R.N x) ≤ C / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [hg x hx]
    rw [defect,cost,he x hx,one_pow,one_mul,add_zero,mul_comm _ (R.u x),← mul_div_assoc]
    linarith only [ht,hq]
  · simp only [defect,le_antisymm (le_of_not_gt hn) (H.active x).2.1,
      ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,div_zero,zero_mul]
    positivity

end Equations
end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
