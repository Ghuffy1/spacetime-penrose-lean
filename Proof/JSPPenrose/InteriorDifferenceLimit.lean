module

public import JSPPenrose.InteriorDifferenceValueBound
public import JSPPenrose.WeakL2OrderLimit
public import EllipticPdes.Regularity.WeakLimit
public import EllipticPdes.Regularity.Interior.Support

/-!
A uniform bound for actual interior difference quotients bounds the
original weak derivative. The limit is obtained by a fixed smooth
localization and weak L2 convergence, without selecting a new derivative.
-/

@[expose] public section

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity

theorem ae_gradient_bound_of_interior_differences
    {domain region controlled : Set (EuclideanSpace ℝ (Fin 3))}
    (hdomain : IsOpen domain) (hregion : MeasurableSet region)
    [IsFiniteMeasure (volume.restrict region)]
    (hsubset : region ⊆ domain) (hcontrolled : region ⊆ controlled)
    (graph : H1amb domain) (hgraph : graph ∈ W12 domain)
    {cutoff : EuclideanSpace ℝ (Fin 3) → ℝ} (hcutoff : IsTestFn domain cutoff)
    (hone : ∀ᶠ point in 𝓝ˢ controlled, cutoff point = 1)
    (direction : Fin 3) (margin bound : ℝ) (hmargin : 0 < margin)
    (hshiftInside : ∀ step, |step| < margin →
      ∀ point ∈ region, point + hshift direction step ∈ domain)
    (hshiftControlled : ∀ step, |step| < margin →
      ∀ point ∈ region, point + hshift direction step ∈ controlled)
    (hbound : ∀ step, step ≠ 0 → |step| < margin →
      ∀ᵐ point ∂volume.restrict region,
        |interiorDifferenceGraph hdomain.measurableSet hregion direction step graph 0 point| ≤ bound) :
    ∀ᵐ point ∂volume.restrict region, |graph direction.succ point| ≤ bound := by
  let localized : H01 domain :=
    ⟨cutoffMul hcutoff graph, cutoffMul_mem_H01_of_mem_W12 hdomain hcutoff hgraph⟩
  have hlocal : ∀ᵐ point ∂volume, point ∈ domain → point ∈ controlled →
      ∀ index, cutoffMul hcutoff graph index point = graph index point :=
    (ae_restrict_iff' hdomain.measurableSet).mp (cutoff_graph_eq_on hcutoff graph hone)
  obtain ⟨steps, _, hsteps, hstepsLimit⟩ := exists_seq_strictAnti_tendsto' hmargin
  have hsmall (number : ℕ) : |steps number| < margin := by
    rw [abs_of_pos (hsteps number).1]
    exact (hsteps number).2
  let sequence : ℕ → L2D region := fun number =>
    interiorDifferenceGraph hdomain.measurableSet hregion direction (steps number) graph 0
  let limit : L2D region :=
    restrictL2 (Ω := region) (extendL2 hdomain.measurableSet (graph direction.succ))
  have hsequence (number : ℕ) : sequence number = restrictL2 (Ω := region)
      (diffQuot direction (steps number)
        (extendL2 hdomain.measurableSet ((localized : H1amb domain) 0))) := by
    apply Lp.ext
    filter_upwards [interiorDifferenceComponent_ae hdomain.measurableSet hregion hsubset
        direction (steps number) (hshiftInside (steps number) (hsmall number)) (graph 0),
      interiorDifferenceComponent_ae hdomain.measurableSet hregion hsubset
        direction (steps number) (hshiftInside (steps number) (hsmall number))
          ((localized : H1amb domain) 0), ae_restrict_of_ae hlocal,
      ae_restrict_of_ae (ae_comp_add_right (hshift direction (steps number)) hlocal),
      ae_restrict_mem hregion] with point horiginal hlocalized hpoint hshift hmem
    change interiorDifferenceComponent hdomain.measurableSet hregion direction (steps number)
      (graph 0) point = interiorDifferenceComponent hdomain.measurableSet hregion direction
        (steps number) ((localized : H1amb domain) 0) point
    rw [horiginal, hlocalized,
      hpoint (hsubset hmem) (hcontrolled hmem) 0,
      hshift (hshiftInside _ (hsmall number) point hmem)
        (hshiftControlled _ (hsmall number) point hmem) 0]
  have hderivative : restrictL2 (Ω := region)
      (extendL2 hdomain.measurableSet ((localized : H1amb domain) direction.succ)) = limit := by
    apply Lp.ext
    filter_upwards [coeFn_restrictL2_extendL2_of_subset hdomain.measurableSet hregion hsubset
        ((localized : H1amb domain) direction.succ),
      coeFn_restrictL2_extendL2_of_subset hdomain.measurableSet hregion hsubset (graph direction.succ),
      ae_restrict_of_ae hlocal, ae_restrict_mem hregion]
      with point hfirst hsecond hpoint hmem
    rw [hfirst, hsecond]
    exact hpoint (hsubset hmem) (hcontrolled hmem) direction.succ
  have hweak (test : L2D region) :
      Tendsto (fun number => inner ℝ (sequence number) test) atTop (𝓝 (inner ℝ limit test)) := by
    have h := tendsto_inner_diffQuot_of_hasWeakDeriv direction
      (hasWeakDeriv_extendL2_of_mem_H01 hdomain.measurableSet direction localized.property)
      (fun number => (hsteps number).1.ne') hstepsLimit (extendL2 hregion test)
    have hpair (value : EucL2 3) : inner ℝ value (extendL2 hregion test) =
        inner ℝ (restrictL2 (Ω := region) value) test := by
      rw [real_inner_comm, extendL2_inner_restrictL2, real_inner_comm]
    simp only [hpair, hderivative] at h
    exact h.congr (fun number => by rw [hsequence number])
  have hlimitBound := ae_abs_le_of_weak_L2_limit sequence limit bound
    (fun number => hbound (steps number) (hsteps number).1.ne' (hsmall number)) hweak
  filter_upwards [hlimitBound,
    coeFn_restrictL2_extendL2_of_subset hdomain.measurableSet hregion hsubset (graph direction.succ)]
    with point hpoint hvalue
  simpa only [limit, hvalue] using hpoint

end

end JSPPenrose.NonlinearEvans
