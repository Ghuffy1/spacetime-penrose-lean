module

public import ProfileEstimates.HomotopyInteriorHeight
public import ProfileEstimates.LateCanonicalRange

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open SmoothCoordinateChart CoupledWarp ClosedFloorEstimates Set Matrix Manifold MeasureTheory
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- Recenter the very same spatial weak equation at another candidate floor.
The change in the constant penalty size exactly cancels the normalization. -/
theorem interior_balance_at_new_floor (D : Set M) (data : SmoothInitialData M)
    (F Z : M → ℝ) (scale s δ τ ε size m : ℝ) (hs : 0 < scale)
    (ρ P₀ P₁ : M → ℝ) (penalty : ℝ → ℝ) (hn : penalty (scale*(m+ε)) ≠ 0)
    (h : InteriorScalarBalance D data F Z scale s δ τ ε size hs ρ P₀ P₁ penalty) :
    InteriorScalarBalance D data F Z scale s δ τ (-m) (size*penalty (scale*(m+ε))) hs ρ P₀ P₁
      (fun v => penalty (v+scale*(m+ε))/penalty (scale*(m+ε))) := by
  intro c hi U ho hu hreg test ht hc hts
  rw [h c hi U ho hu hreg test ht hc hts]
  apply setIntegral_congr_fun ho.measurableSet
  intro y _

  unfold canonicalCoordinateBulk scalarLoad
  simp only [show ∀ v : ℝ, scale*(v+-m)+scale*(m+ε)=scale*(v+ε) by intro v; ring]
  field_simp [hn]

/-- Uniform height separation for the whole closed truncation once its
boundary has the stated margin. The gap is chosen before the manifold
fields, homotopy parameter and truncation. -/
theorem uniform_height_band_from_boundary [T2Space M] (scale ε : ℝ) (hs : 0 < scale) (hε : 0 < ε)
    (penalty : ℝ → ℝ) (hp : Continuous penalty) (hp₀ : penalty 0=1) :
    ∃ lower ∈ Ioo (-ε) 0, ∀ (D : Set M) (data : SmoothInitialData M) (F Z H : M → ℝ)
      (s δ τ S : ℝ), 0 ≤ s → s < 4 → δ ≤ 1/8 → 0 < τ → 0 ≤ S →
      IsCompact D → ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F D → ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z D →
      (∀ p ∈ D, p ∉ interior D ∩ (𝓡∂ 3).interior M → F p = 0) →
      ∀ (ρ P₀ P₁ : M → ℝ), Continuous ρ → Continuous P₀ → Continuous P₁ →
      (∀ p ∈ D, 0 ≤ P₀ p ∧ 0 ≤ P₁ p) →
      let d := ProfileHomotopy.dataAt data s
      EqOn (intrinsicFirstTrace d F Z 1 scale hs) (fun p => τ*F p) (interior D) →
      InteriorScalarBalance D d F Z scale s δ τ ε (2*S) hs ρ P₀ P₁ penalty →
      ContinuousOn H D →
      (∀ z ∈ interior D ∩ (𝓡∂ 3).interior M, H z =
        profileHeight (V := ℝ) scale hs (Z z,data.tangentNorm z (data.gradient F z))) →
      (∀ z ∈ D, -ε ≤ H z) → (∀ z ∈ D, z ∉ interior D ∩ (𝓡∂ 3).interior M → -ε/2 ≤ H z) →
      (∀ (c : SmoothCoordinateChart M) (x : SpatialPoint), x ∈ c.chart.target →
        c.chart.symm x ∈ D → c.metricInCoordinates data x = 1 → fderiv ℝ (c.metricInCoordinates data) x = 0 →
        ∃ N : ℝ, (∀ k i m, |partialDerivative k (fun y => c.tensorInCoordinates d y i m) x| ≤ N) ∧
          ρ (c.chart.symm x)+(27+2*scale)*tensorNormSq 1 (c.tensorInCoordinates d x)+6*N < S*P₀ (c.chart.symm x) ∧
          scale*(τ*F (c.chart.symm x))^2/8-coordinateRicci (c.metricInCoordinates data) x 0 0 ≤ S*P₁ (c.chart.symm x)) →
      ∀ p ∈ D, lower ≤ H p := by
  obtain ⟨l,hl,hband⟩ := exists_uniform_penalty_band scale ε (1/2) hε (by norm_num) penalty hp hp₀
  let lower := min l (-ε/2)
  refine ⟨lower,⟨lt_min hl.1 (by linarith only [hε]),(min_le_left _ _).trans_lt hl.2⟩,?_⟩
  intro D data F Z H s δ τ S hs₀ hs₄ hδ hτ hS hc hF hZ hDir ρ P₀ P₁ hρ h₀ h₁ hpos d htrace hw hH hmatch hfloor hbd hmargins p hpD
  obtain ⟨q,hq,hmin⟩ := hc.exists_isMinOn ⟨p,hpD⟩ hH
  apply le_trans _ (isMinOn_iff.mp hmin p hpD)
  by_contra! hsmall
  have hi : q ∈ interior D ∩ (𝓡∂ 3).interior M := by
    by_contra hn
    exact (not_le_of_gt hsmall) ((min_le_right _ _).trans (hbd q hq hn))
  let m := H q
  let value := penalty (scale*(m+ε))
  have hv : 1/2 < value := hband m ⟨hfloor q hq,hsmall.le.trans (min_le_left _ _)⟩
  have hv' : 0 < value := by linarith only [hv]
  let newPenalty := fun v => penalty (v+scale*(m+ε))/value
  have hnew : Continuous newPenalty := (hp.comp (continuous_id.add continuous_const)).div_const value
  have hn₀ : newPenalty 0 = 1 := by simp [newPenalty,value,ne_of_gt hv']
  have hw' := interior_balance_at_new_floor D d F Z scale s δ τ ε (2*S) m hs ρ P₀ P₁ penalty hv'.ne' hw
  have hS' : S ≤ (2*S)*value := by nlinarith only [mul_nonneg hS (sub_nonneg.mpr hv.le)]
  have hclose (z : M) (hz : z ∈ interior D ∩ (𝓡∂ 3).interior M) :
      - -m ≤ profileHeight (V := ℝ) scale hs (Z z,data.tangentNorm z (data.gradient F z)) := by
    rw [neg_neg,← hmatch z hz]
    exact isMinOn_iff.mp hmin z (interior_subset hz.1)
  have hstrict := strict_intrinsic_height_on_homotopy D data F Z scale s δ τ (-m) ((2*S)*value)
    hs hs₀ hs₄ hδ hτ hc hF hZ hDir ρ P₀ P₁ newPenalty hρ h₀ h₁ hnew hn₀ htrace hw' hclose q hi
  have hcontra := hstrict (by
    intro c x hx hcenter hg hgn
    obtain ⟨N,hN,hcharge,hcurv⟩ := hmargins c x hx (hcenter ▸ hq) hg hgn
    rw [hcenter] at hcharge hcurv
    have hps := (profileSlope_bounds hs.le (- -m)).2
    have hnorm : 0 ≤ tensorNormSq 1 (c.tensorInCoordinates d x) := by rw [tensorNormSq_one]; positivity
    refine ⟨N,hN,?_,?_⟩
    · nlinarith only [hcharge,mul_le_mul_of_nonneg_right hps hnorm,mul_le_mul_of_nonneg_right hS' (hpos q hq).1]
    · nlinarith only [hcurv,mul_le_mul_of_nonneg_right hps (sq_nonneg (τ*F q)),
        mul_le_mul_of_nonneg_right hS' (hpos q hq).2])
  change - -m < profileHeight (V := ℝ) scale hs (Z q,data.tangentNorm q (data.gradient F q)) at hcontra
  rw [neg_neg,← hmatch q hi] at hcontra
  exact (lt_irrefl m) hcontra

end JSPPenrose.FixedProfileJet
