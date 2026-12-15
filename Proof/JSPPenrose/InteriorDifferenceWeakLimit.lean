module

public import JSPPenrose.InteriorDifferenceLimit

/-!
A prescribed sequence of nonzero interior translations converges
weakly to the existing weak derivative. The fixed localization agrees
at both translated points and introduces no new derivative witness.
-/

@[expose] public section

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity

theorem interior_differences_tendsto_weak_derivative
    {domain region controlled : Set (EuclideanSpace ℝ (Fin 3))}
    (hdomain : IsOpen domain) (hregion : MeasurableSet region)
    (hsubset : region ⊆ domain) (hcontrolled : region ⊆ controlled)
    (graph : H1amb domain) (hgraph : graph ∈ W12 domain)
    {cutoff : EuclideanSpace ℝ (Fin 3) → ℝ} (hcutoff : IsTestFn domain cutoff)
    (hone : ∀ᶠ point in 𝓝ˢ controlled, cutoff point = 1)
    (direction : Fin 3) (steps : ℕ → ℝ)
    (hsteps : ∀ number, steps number ≠ 0) (hstepsLimit : Tendsto steps atTop (𝓝 0))
    (hshiftInside : ∀ number, ∀ point ∈ region, point + hshift direction (steps number) ∈ domain)
    (hshiftControlled : ∀ number, ∀ point ∈ region, point + hshift direction (steps number) ∈ controlled) :
    ∀ test : L2D region,
      Tendsto (fun number => inner ℝ
        (interiorDifferenceGraph hdomain.measurableSet hregion direction (steps number) graph 0) test)
        atTop (𝓝 (inner ℝ (restrictL2 (Ω := region)
          (extendL2 hdomain.measurableSet (graph direction.succ))) test)) := by
  let localized : H01 domain :=
    ⟨cutoffMul hcutoff graph, cutoffMul_mem_H01_of_mem_W12 hdomain hcutoff hgraph⟩
  have hlocal : ∀ᵐ point ∂volume, point ∈ domain → point ∈ controlled →
      ∀ index, cutoffMul hcutoff graph index point = graph index point :=
    (ae_restrict_iff' hdomain.measurableSet).mp (cutoff_graph_eq_on hcutoff graph hone)
  have hsequence (number : ℕ) :
      interiorDifferenceGraph hdomain.measurableSet hregion direction (steps number) graph 0 =
      restrictL2 (Ω := region) (diffQuot direction (steps number)
        (extendL2 hdomain.measurableSet ((localized : H1amb domain) 0))) := by
    apply Lp.ext
    filter_upwards [interiorDifferenceComponent_ae hdomain.measurableSet hregion hsubset
        direction (steps number) (hshiftInside number) (graph 0),
      interiorDifferenceComponent_ae hdomain.measurableSet hregion hsubset
        direction (steps number) (hshiftInside number) ((localized : H1amb domain) 0),
      ae_restrict_of_ae hlocal,
      ae_restrict_of_ae (ae_comp_add_right (hshift direction (steps number)) hlocal),
      ae_restrict_mem hregion] with point horiginal hlocalized hpoint hshift hmem
    change interiorDifferenceComponent hdomain.measurableSet hregion direction (steps number)
      (graph 0) point = interiorDifferenceComponent hdomain.measurableSet hregion direction
        (steps number) ((localized : H1amb domain) 0) point
    rw [horiginal, hlocalized, hpoint (hsubset hmem) (hcontrolled hmem) 0,
      hshift (hshiftInside number point hmem) (hshiftControlled number point hmem) 0]
  have hderivative : restrictL2 (Ω := region)
      (extendL2 hdomain.measurableSet ((localized : H1amb domain) direction.succ)) =
      restrictL2 (Ω := region) (extendL2 hdomain.measurableSet (graph direction.succ)) := by
    apply Lp.ext
    filter_upwards [coeFn_restrictL2_extendL2_of_subset hdomain.measurableSet hregion hsubset
        ((localized : H1amb domain) direction.succ),
      coeFn_restrictL2_extendL2_of_subset hdomain.measurableSet hregion hsubset (graph direction.succ),
      ae_restrict_of_ae hlocal, ae_restrict_mem hregion]
      with point hfirst hsecond hpoint hmem
    rw [hfirst, hsecond]
    exact hpoint (hsubset hmem) (hcontrolled hmem) direction.succ
  intro test
  have h := tendsto_inner_diffQuot_of_hasWeakDeriv direction
    (hasWeakDeriv_extendL2_of_mem_H01 hdomain.measurableSet direction localized.property)
    hsteps hstepsLimit (extendL2 hregion test)
  have hpair (value : EucL2 3) : inner ℝ value (extendL2 hregion test) =
      inner ℝ (restrictL2 (Ω := region) value) test := by
    rw [real_inner_comm, extendL2_inner_restrictL2, real_inner_comm]
  simp only [hpair, hderivative] at h
  exact h.congr (fun number => by rw [hsequence number])

end

end JSPPenrose.NonlinearEvans
