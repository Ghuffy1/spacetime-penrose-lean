module

public import JSPPenrose.NonlinearEvansEnergy
public import EllipticPdes.Embedding.GagliardoNirenberg
public import EllipticPdes.Embedding.WeakGradient

/-!
Interior differences of an H1 graph have the expected weak gradient.
Only the points and their translated points need lie in the original
domain. No extension by zero is differentiated across its boundary.
-/

@[expose] public section

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

variable {dimension : ℕ} {region inner : Set (EuclideanSpace ℝ (Fin dimension))}

def interiorDifferenceComponent (hregion : MeasurableSet region) (hinner : MeasurableSet inner)
    (direction : Fin dimension) (step : ℝ) (value : L2D region) : L2D inner :=
  restrictL2 (Ω := inner) (diffQuot direction step (extendL2 hregion value))

def interiorDifferenceGraph (hregion : MeasurableSet region) (hinner : MeasurableSet inner)
    (direction : Fin dimension) (step : ℝ) (graph : H1amb region) : H1amb inner :=
  WithLp.toLp 2 (fun index => interiorDifferenceComponent hregion hinner direction step (graph index))

theorem interiorDifferenceComponent_ae
    (hregion : MeasurableSet region) (hinner : MeasurableSet inner) (hsubset : inner ⊆ region)
    (direction : Fin dimension) (step : ℝ)
    (hshiftInside : ∀ point ∈ inner, point + hshift direction step ∈ region) (value : L2D region) :
    interiorDifferenceComponent hregion hinner direction step value =ᵐ[volume.restrict inner]
      fun point => (value (point + hshift direction step) - value point) / step := by
  filter_upwards [coeFn_restrictL2 (Ω := inner) (diffQuot direction step (extendL2 hregion value)),
    ae_restrict_of_ae (coeFn_diffQuot direction step (extendL2 hregion value)),
    ae_restrict_of_ae (coeFn_extendL2 hregion value),
    ae_restrict_of_ae (ae_eq_comp_add_right (hshift direction step) (coeFn_extendL2 hregion value)),
    ae_restrict_mem hinner] with point hrestrict hdifference horiginal hshifted hpoint
  rw [interiorDifferenceComponent, hrestrict, hdifference, horiginal, hshifted,
    Set.indicator_of_mem (hsubset hpoint), Set.indicator_of_mem (hshiftInside point hpoint)]

private theorem translate_weak_gradient
    (hregion : IsOpen region) (hinner : IsOpen inner) (hsubset : inner ⊆ region)
    (graph : H1amb region) (hgraph : graph ∈ W12 region)
    (shift : EuclideanSpace ℝ (Fin dimension))
    (hshiftInside : ∀ point ∈ inner, point + shift ∈ region) :
    HasWeakGradOn inner (fun point => graph 0 (point + shift))
      (fun index point => graph index.succ (point + shift)) := by
  have hraw := EllipticPdes.Extension.hasWeakGradOn_of_mem_W12 hgraph
  have hshifted : HasWeakGradOn ((fun point => point + shift) ⁻¹' region)
      (fun point => graph 0 (point + shift)) (fun index point => graph index.succ (point + shift)) := by
    rw [hasWeakGradOn_iff] at hraw ⊢
    intro index
    simpa +instances only [ContinuousLinearEquiv.refl_apply, EuclideanSpace.single, PiLp.single] using!
      (hraw index).comp_affine (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin dimension))) shift
        (measurePreserving_add_right volume shift)
  have hpreimage : inner ⊆ (fun point => point + shift) ⁻¹' region := by
    intro point hpoint
    change point + shift ∈ region
    exact hshiftInside point hpoint
  exact hshifted.mono hpreimage

theorem interiorDifferenceGraph_mem_W12
    (hregion : IsOpen region) (hinner : IsOpen inner) (hsubset : inner ⊆ region)
    (direction : Fin dimension) (step : ℝ)
    (hshiftInside : ∀ point ∈ inner, point + hshift direction step ∈ region)
    (graph : H1amb region) (hgraph : graph ∈ W12 region) :
    interiorDifferenceGraph hregion.measurableSet hinner.measurableSet direction step graph ∈ W12 inner := by
  let result := interiorDifferenceGraph hregion.measurableSet hinner.measurableSet direction step graph
  have hvalue (index : Fin (dimension + 1)) :
      (result index : EuclideanSpace ℝ (Fin dimension) → ℝ) =ᵐ[volume.restrict inner]
        fun point => (graph index (point + hshift direction step) - graph index point) / step :=
    interiorDifferenceComponent_ae hregion.measurableSet hinner.measurableSet hsubset
      direction step hshiftInside (graph index)
  have hshiftedWeak := translate_weak_gradient hregion hinner hsubset graph hgraph
    (hshift direction step) hshiftInside
  have hraw := (EllipticPdes.Extension.hasWeakGradOn_of_mem_W12 hgraph).mono hsubset
  have hweak : HasWeakGradOn inner (fun point => (graph 0 (point + hshift direction step) - graph 0 point) / step)
      (fun index point => (graph index.succ (point + hshift direction step) - graph index.succ point) / step) := by
    intro test htest hcompact hsupport index
    have hfirst := hshiftedWeak test htest hcompact hsupport index
    have hsecond := hraw test htest hcompact hsupport index
    have hshiftMem (component : Fin (dimension + 1)) : MemLp
        (fun point => graph component (point + hshift direction step)) 2 (volume.restrict inner) := by
      have hchange := (measurePreserving_add_right volume (hshift direction step)).restrict_preimage_emb
        (measurableEmbedding_addRight (hshift direction step)) region
      have hpreimage : inner ⊆ (fun point => point + hshift direction step) ⁻¹' region := by
        intro point hpoint
        change point + hshift direction step ∈ region
        exact hshiftInside point hpoint
      exact ((Lp.memLp (graph component)).comp_measurePreserving hchange).mono_measure
        (Measure.restrict_mono_set volume hpreimage)
    have horiginalMem (component : Fin (dimension + 1)) : MemLp (graph component) 2 (volume.restrict inner) :=
      (Lp.memLp (graph component)).mono_measure (Measure.restrict_mono_set volume hsubset)
    have htestMem : MemLp test 2 (volume.restrict inner) :=
      htest.continuous.memLp_of_hasCompactSupport hcompact
    have hpartialMem : MemLp (partialD index test) 2 (volume.restrict inner) :=
      ((htest.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hcompact.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single index (1 : ℝ)))
    have hfirstInt := (hshiftMem 0).integrable_mul hpartialMem
    have hsecondInt := (horiginalMem 0).integrable_mul hpartialMem
    have hfirstGradInt := (hshiftMem index.succ).integrable_mul htestMem
    have hsecondGradInt := (horiginalMem index.succ).integrable_mul htestMem
    simp_rw [div_eq_inv_mul, mul_assoc]
    rw [integral_const_mul, integral_const_mul]
    have hleft : (∫ point in inner,
        (graph 0 (point + hshift direction step) - graph 0 point) * partialD index test point) =
        (∫ point in inner, graph 0 (point + hshift direction step) * partialD index test point) -
          ∫ point in inner, graph 0 point * partialD index test point := by
      simp_rw [sub_mul]
      exact integral_sub hfirstInt hsecondInt
    have hright : (∫ point in inner,
        (graph index.succ (point + hshift direction step) - graph index.succ point) * test point) =
        (∫ point in inner, graph index.succ (point + hshift direction step) * test point) -
          ∫ point in inner, graph index.succ point * test point := by
      simp_rw [sub_mul]
      exact integral_sub hfirstGradInt hsecondGradInt
    rw [hleft, hright, hfirst, hsecond]
    ring
  have hresultWeak := hweak.congr_ae (hvalue 0).symm (fun index => (hvalue index.succ).symm)
  have hmember := EllipticPdes.Extension.mem_W12_of_hasWeakGradOn (Lp.memLp (result 0))
    (fun index => Lp.memLp (result index.succ)) hresultWeak
  have hgraphEqual : (WithLp.toLp 2 (Fin.cons ((Lp.memLp (result 0)).toLp (result 0))
      (fun index => (Lp.memLp (result index.succ)).toLp (result index.succ))) : H1amb inner) = result := by
    apply PiLp.ext
    intro index
    refine Fin.cases ?_ (fun direction => ?_) index
    · simpa only [PiLp.toLp_apply, Fin.cons_zero] using Lp.toLp_coeFn (result 0) (Lp.memLp _)
    · simpa only [PiLp.toLp_apply, Fin.cons_succ] using
        Lp.toLp_coeFn (result direction.succ) (Lp.memLp _)
  rw [hgraphEqual] at hmember
  exact hmember

end

end JSPPenrose.NonlinearEvans
