import JSPPenrose.CutEscapeCost

/-! Integration of the mean-convex truncation inequality on the whole exterior. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts
open AMOuter.Minimum
open scoped RealInnerProductSpace
variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {E K : Set X} {f g u v : X → ℝ} {x : X} {t a b ε : ℝ}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

variable {η : X → ℝ} {e : AsymptoticEnd X}
open scoped Classical
namespace Escape
open SmoothInitialData

namespace Barrier
variable (h : Barrier d g)
include h

lemma gain_int (hf : Admissible f) : Integrable (fun x => f x * gain d g x) d.volume := by
  let : IsLocallyFiniteMeasure d.volume := d.volume_isLocallyFinite
  exact (hf.unit.1.continuous.mul h.continuous).integrable_of_hasCompactSupport hf.compact.mul_right

lemma cost (e : AsymptoticEnd X) (hf : Admissible f) :
    (∫ x, f x * gain d g x ∂d.volume) ≤ total d f - d.minimumSmoothEnclosingArea := by
  let : SecondCountableTopology X := e.secondCountableTopology
  let : IsLocallyFiniteMeasure d.volume := d.volume_isLocallyFinite
  let T := fun z => f z * w d g z
  have ht : C∞ T := hf.unit.1.mul h.w_smooth
  have hc : HasCompactSupport T := hf.compact.mul_right
  have hi : tsupport T ⊆ (𝓡∂ 3).interior X :=
    (tsupport_mul_subset_right.trans (Joint.weight_supp d g (rise g))).trans h.away
  have hz : (∫ x, d.scalarGreenIntegrand g T x ∂d.volume) = 0 :=
    (d.integral_scalarGreenIntegrand_compact_test e g T h.smooth ht hc).2.2.trans
      (Joint.vanish_wall d g hi)
  have hG : HasCompactSupport (d.scalarGreenIntegrand g T) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (Joint.green_support d g T)
  have h₁ := (d.scalarGreenIntegrand_continuous h.smooth ht).integrable_of_hasCompactSupport
    (μ := d.volume) hG
  have h₂ := int_speed d hf.unit.1 hf.compact
  have hv := truncated hf h
  have h₃ := int_speed d hv.unit.1 hv.compact
  have h₄ := h.gain_int hf
  have hb := integral_mono (h₃.add h₄) (h₂.add h₁) (h.compare hf)
  rw [integral_add' h₃ h₄,integral_add' h₂ h₁,hz,add_zero] at hb
  have ha := hv.lower d
  unfold total at *
  linarith only [ha,hb]

lemma phase_zero (e : AsymptoticEnd X) (hm : Minimizer d E) (hx : x ∈ phase d E) :
    gain d g x = 0 := by
  obtain ⟨F,hF⟩ := hm
  have hk := h.nonnegative x
  by_contra hn
  let a := gain d g x / 2
  have ha : 0 < a := half_pos (lt_of_le_of_ne hk (Ne.symm hn))
  let : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨K,hK,ho,hV⟩ := exists_compact_between (isCompact_singleton (x:=x))
    (isOpen_lt continuous_const h.continuous)
    (singleton_subset_iff.mpr (show a < gain d g x from half_lt_self (lt_of_le_of_ne hk (Ne.symm hn))))
  have hp := hx K (mem_interior_iff_mem_nhds.mp (ho (mem_singleton x)))
  have he : 0 < ∫ y in K, flag E y ∂d.volume := by
    rw [flag,integral_indicator hF.meas,Measure.restrict_restrict hF.meas,
      setIntegral_const,smul_eq_mul,mul_one,inter_comm,measureReal_def]
    exact ENNReal.toReal_pos hp.ne' (ne_of_lt ((measure_mono inter_subset_left).trans_lt
      (d.volume_compact_lt_top hK)))
  have hb (n : ℕ) : a * (∫ y in K, F n y ∂d.volume) ≤ total d (F n) - d.minimumSmoothEnclosingArea := by
    apply le_trans _ (h.cost e (hF.adm n))
    rw [← integral_const_mul]
    have hi := h.gain_int (hF.adm n)
    refine le_trans ?_ (setIntegral_le_integral (s:=K) hi (Eventually.of_forall fun z =>
      mul_nonneg ((hF.adm n).unit.2 z).1 (h.nonnegative z)))
    refine setIntegral_mono_on ((d.continuous_integrableOn_compact (hF.adm n).unit.1.continuous hK).const_mul a)
      hi.integrableOn hK.measurableSet ?_
    intro y hy
    rw [mul_comm a]
    exact mul_le_mul_of_nonneg_left (le_of_lt (show a < gain d g y from hV hy)) ((hF.adm n).unit.2 y).1
  have hl : Tendsto (fun n => ∫ y in K, F n y ∂d.volume) atTop
      (𝓝 (∫ y in K, flag E y ∂d.volume)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) ?_ (hF.converge K hK)
    intro n
    rw [Real.dist_eq,← integral_sub (d.continuous_integrableOn_compact (hF.adm n).unit.1.continuous hK)
      (integrable_flag d hK hF.meas)]
    simpa only [Real.norm_eq_abs,flag] using norm_integral_le_integral_norm
      (μ:=d.volume.restrict K) (fun y => F n y - flag E y)
  have hle := le_of_tendsto_of_tendsto (hl.const_mul a)
    (hF.cost.sub_const d.minimumSmoothEnclosingArea) (Eventually.of_forall hb)
  rw [sub_self] at hle
  exact (mul_pos ha he).not_ge hle

end Barrier
end Escape
end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
