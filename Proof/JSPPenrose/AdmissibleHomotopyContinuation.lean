module

public import JSPPenrose.NormedSchaefer
public import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic

/-! Compact homotopy continuation through open admissible sections of a normed space. -/

@[expose] public section

namespace JSPPenrose.NormedFixedPoint

noncomputable section

open Filter Metric Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def intervalProjection (parameter : ℝ) : ℝ := max 0 (min 1 parameter)

private theorem intervalProjection_continuous : Continuous intervalProjection :=
  continuous_const.max (continuous_const.min continuous_id)

private theorem intervalProjection_mem (parameter : ℝ) :
    intervalProjection parameter ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem intervalProjection_eq_self {parameter : ℝ}
    (hparameter : parameter ∈ Icc (0 : ℝ) 1) : intervalProjection parameter = parameter := by
  simp only [intervalProjection, min_eq_right hparameter.2, max_eq_right hparameter.1]

theorem exists_admissible_homotopy_fixedPoint
    (homotopy : ℝ × E → E) (hcontinuous : Continuous homotopy)
    (hzero : ∀ value : E, homotopy (0, value) = 0)
    (radius : ℝ) (hradius : 0 < radius)
    (hcompact : IsCompact (closure
      (homotopy '' (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : E) radius))))
    (admissible : Set (ℝ × E)) (hadmissible : IsOpen admissible)
    (hzeroAdmissible : ((0 : ℝ), (0 : E)) ∈ admissible)
    (hinside : ∀ point ∈ admissible, ‖point.2‖ < radius)
    (bound : ℝ) (hbound : bound < radius)
    (hapriori : ∀ point ∈ admissible, point.1 ∈ Icc (0 : ℝ) 1 →
      homotopy point = point.2 → ‖point.2‖ ≤ bound)
    (hclosedAdmissible : ∀ point ∈ closure admissible,
      point ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : E) radius →
      homotopy point = point.2 → point ∈ admissible) :
    ∃ value : E, (1, value) ∈ admissible ∧ homotopy (1, value) = value := by
  classical
  by_contra hnot
  have hnoEnd (value : E) (hvalue : (1, value) ∈ admissible) :
      homotopy (1, value) ≠ value := fun hequal => hnot ⟨value, hvalue, hequal⟩
  let domain : Set (ℝ × E) := Icc (0 : ℝ) 1 ×ˢ closedBall (0 : E) radius
  let retract : E → E := radialRetraction radius
  have hretract : Continuous retract := radialRetraction_continuous radius hradius
  let stationary : Set (ℝ × E) := domain ∩ {point | point.2 = retract (homotopy point)}
  have hstationaryClosed : IsClosed stationary :=
    (isClosed_Icc.prod isClosed_closedBall).inter
      (isClosed_eq continuous_snd (hretract.comp hcontinuous))
  have hactual (point : ℝ × E) (hpoint : point ∈ stationary)
      (hsmall : ‖point.2‖ < radius) : homotopy point = point.2 := by
    by_cases hnorm : ‖homotopy point‖ ≤ radius
    · have hequal := hpoint.2
      change point.2 = radialRetraction radius (homotopy point) at hequal
      rw [radialRetraction_eq_self radius hradius hnorm] at hequal
      exact hequal.symm
    · have hlarge : radius < ‖homotopy point‖ := lt_of_not_ge hnorm
      have hnormRetract : ‖retract (homotopy point)‖ = radius := by
        change ‖(radius / max radius ‖homotopy point‖) • homotopy point‖ = radius
        rw [max_eq_right hlarge.le, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hradius (hradius.trans hlarge))]
        exact div_mul_cancel₀ radius (hradius.trans hlarge).ne'
      have hnormPoint : ‖point.2‖ = radius :=
        (congrArg norm hpoint.2).trans hnormRetract
      exact False.elim ((ne_of_lt hsmall) hnormPoint)
  let good := stationary ∩ admissible
  let bad := stationary \ admissible
  have hgoodBound (point : ℝ × E) (hpoint : point ∈ good) : ‖point.2‖ ≤ bound :=
    hapriori point hpoint.2 hpoint.1.1.1 (hactual point hpoint.1 (hinside point hpoint.2))
  have hgoodClosed : IsClosed good := by
    apply isClosed_of_closure_subset
    intro point hpoint
    have hstationary : point ∈ stationary :=
      closure_minimal inter_subset_left hstationaryClosed hpoint
    have hclosure : point ∈ closure admissible := closure_mono inter_subset_right hpoint
    have hnorm : ‖point.2‖ ≤ bound :=
      closure_minimal (fun other hother => hgoodBound other hother)
        (isClosed_le continuous_snd.norm continuous_const) hpoint
    exact ⟨hstationary, hclosedAdmissible point hclosure hstationary.1
      (hactual point hstationary (hnorm.trans_lt hbound))⟩
  have hbadClosed : IsClosed bad := hstationaryClosed.inter hadmissible.isClosed_compl
  have hdisjoint : Disjoint good bad := by
    apply disjoint_left.mpr
    intro point hgood hbad
    exact hbad.2 hgood.2
  obtain ⟨separator, hseparatorGood, hseparatorBad, _hseparatorRange⟩ :=
    exists_continuous_zero_one_of_isClosed hgoodClosed hbadClosed hdisjoint
  let project : ℝ × E → ℝ × E := fun point =>
    (intervalProjection point.1, retract point.2)
  have hproject : Continuous project :=
    (intervalProjection_continuous.comp continuous_fst).prodMk (hretract.comp continuous_snd)
  have hprojectMem (point : ℝ × E) : project point ∈ domain :=
    ⟨intervalProjection_mem point.1, radialRetraction_mem_closedBall radius hradius point.2⟩
  have hprojectIdentity (point : ℝ × E) (hpoint : point ∈ domain) : project point = point := by
    apply Prod.ext
    · exact intervalProjection_eq_self hpoint.1
    · exact radialRetraction_eq_self radius hradius (mem_closedBall_zero_iff.mp hpoint.2)
  let newMap : ℝ × E → ℝ × E := fun point =>
    (intervalProjection ((project point).1 + 1 - 2 * separator (project point)),
      retract (homotopy (project point)))
  have hnewContinuous : Continuous newMap :=
    (intervalProjection_continuous.comp
      (((continuous_fst.comp hproject).add continuous_const).sub
        (continuous_const.mul (separator.continuous.comp hproject)))).prodMk
      (hretract.comp (hcontinuous.comp hproject))
  have hnewMem (point : ℝ × E) : newMap point ∈ domain :=
    ⟨intervalProjection_mem _, radialRetraction_mem_closedBall radius hradius _⟩
  let larger := max 1 radius
  have hlarger : 0 ≤ larger := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hnewNorm (point : ℝ × E) : ‖newMap point‖ ≤ larger := by
    have hpoint := hnewMem point
    rw [Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg hpoint.1.1]
    exact max_le (hpoint.1.2.trans (le_max_left _ _))
      ((mem_closedBall_zero_iff.mp hpoint.2).trans (le_max_right _ _))
  have hnewCompact : IsCompact (closure (newMap '' closedBall (0 : ℝ × E) larger)) := by
    apply (isCompact_Icc.prod (hcompact.image hretract)).closure_of_subset
    rintro point ⟨input, _hinput, rfl⟩
    refine ⟨(hnewMem input).1, ?_⟩
    exact ⟨homotopy (project input),
      subset_closure (mem_image_of_mem homotopy (hprojectMem input)), rfl⟩
  obtain ⟨point, _hpoint, hfixed⟩ := schauder_closedBall newMap hnewContinuous larger hlarger
    (fun point _ => mem_closedBall_zero_iff.mpr (hnewNorm point)) hnewCompact
  rcases point with ⟨parameter, value⟩
  have hpointDomain : (parameter, value) ∈ domain := hfixed ▸ hnewMem (parameter, value)
  have hprojectPoint := hprojectIdentity (parameter, value) hpointDomain
  have hpointStationary : (parameter, value) ∈ stationary := by
    refine ⟨hpointDomain, ?_⟩
    have h := congrArg Prod.snd hfixed
    change retract (homotopy (project (parameter, value))) = value at h
    rw [hprojectPoint] at h
    exact h.symm
  have htime := congrArg Prod.fst hfixed
  change intervalProjection ((project (parameter, value)).1 + 1 -
    2 * separator (project (parameter, value))) = parameter at htime
  rw [hprojectPoint] at htime
  change intervalProjection (parameter + 1 - 2 * separator (parameter, value)) = parameter at htime
  by_cases hmember : (parameter, value) ∈ admissible
  · have hseparator : separator (parameter, value) = 0 := by
      simpa only [Pi.zero_apply] using hseparatorGood ⟨hpointStationary, hmember⟩
    rw [hseparator, mul_zero, sub_zero] at htime
    have hclip : intervalProjection (parameter + 1) = 1 := by
      unfold intervalProjection
      rw [min_eq_left (by linarith [hpointDomain.1.1]), max_eq_right (by norm_num)]
    rw [hclip] at htime
    have hparameter : parameter = 1 := htime.symm
    subst parameter
    exact hnoEnd value hmember (hactual (1, value) hpointStationary (hinside _ hmember))
  · have hseparator : separator (parameter, value) = 1 := by
      simpa only [Pi.one_apply] using hseparatorBad ⟨hpointStationary, hmember⟩
    rw [hseparator] at htime
    have hnegative : parameter + 1 - 2 * (1 : ℝ) ≤ 0 := by linarith [hpointDomain.1.2]
    have hclip : intervalProjection (parameter + 1 - 2 * (1 : ℝ)) = 0 := by
      unfold intervalProjection
      rw [min_eq_right (hnegative.trans (by norm_num)), max_eq_left hnegative]
    rw [hclip] at htime
    have hparameter : parameter = 0 := htime.symm
    subst parameter
    have hvalue : value = 0 := by
      have h := hpointStationary.2
      change value = radialRetraction radius (homotopy (0, value)) at h
      simpa only [hzero, radialRetraction, norm_zero, smul_zero] using h
    subst value
    exact hmember hzeroAdmissible

end

end JSPPenrose.NormedFixedPoint
