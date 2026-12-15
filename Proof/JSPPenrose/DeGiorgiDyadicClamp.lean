module

public import JSPPenrose.DeGiorgiClampEnergy
public import JSPPenrose.DeGiorgiDyadic

/-!
Dyadic upper-level bands have one uniform W12 bound when the original
source norm is below the width of the last band. The bound is derived
from the actual clamped Caccioppoli estimate.
-/

@[expose] public section

namespace JSPPenrose.DeGiorgi

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity
open JSPPenrose.NonlinearEvans

theorem dyadicTail_antitone : Antitone dyadicTail := by
  apply antitone_nat_of_succ_le
  intro index
  exact (dyadicTail_lt index).le

theorem dyadicLevel_strictMono (base : ℝ) : StrictMono (dyadicLevel base) :=
  strictMono_nat_of_lt_succ (dyadicLevel_lt base)

theorem dyadic_normalized_energy_bound
    (index count : ℕ) (hindex : index < count)
    {sourceNorm valueCoefficient sourceCoefficient volume gradientBound : ℝ}
    (hsource : 0 ≤ sourceNorm) (hsourceBound : sourceNorm ≤ dyadicTail count)
    (hvalueCoefficient : 0 ≤ valueCoefficient) (hsourceCoefficient : 0 ≤ sourceCoefficient)
    (hvolume : 0 ≤ volume) :
    (dyadicLevel 0 (index + 1) - dyadicLevel 0 index)⁻¹ ^ 2 *
      (valueCoefficient * ((1 - dyadicLevel 0 index) ^ 2 * gradientBound ^ 2 * volume) +
        sourceCoefficient * sourceNorm ^ 2) ≤
      4 * valueCoefficient * gradientBound ^ 2 * volume + sourceCoefficient := by
  have htail := dyadicTail_pos (index + 1)
  have hsourceTail : sourceNorm ≤ dyadicTail (index + 1) :=
    hsourceBound.trans (dyadicTail_antitone (Nat.succ_le_of_lt hindex))
  have hnormalizedSource : (dyadicTail (index + 1))⁻¹ ^ 2 * sourceNorm ^ 2 ≤ 1 := by
    calc
      _ ≤ (dyadicTail (index + 1))⁻¹ ^ 2 * dyadicTail (index + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left ((sq_le_sq₀ hsource htail.le).mpr hsourceTail) (sq_nonneg _)
      _ = 1 := by field_simp [htail.ne']
  have hlevel : 1 - dyadicLevel 0 index = dyadicTail index := by
    dsimp only [dyadicLevel]
    ring
  rw [dyadicLevel_gap, hlevel]
  have hvalueExact : (dyadicTail (index + 1))⁻¹ ^ 2 *
      (valueCoefficient * (dyadicTail index ^ 2 * gradientBound ^ 2 * volume)) =
      4 * valueCoefficient * gradientBound ^ 2 * volume := by
    rw [dyadicTail_succ]
    field_simp [(dyadicTail_pos index).ne']
    <;> ring
  calc
    _ = 4 * valueCoefficient * gradientBound ^ 2 * volume +
        sourceCoefficient * ((dyadicTail (index + 1))⁻¹ ^ 2 * sourceNorm ^ 2) := by
      rw [mul_add, hvalueExact]
      ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hnormalizedSource hsourceCoefficient
      nlinarith

theorem exists_uniform_dyadic_clamps
    {dimension : ℕ} {domain region : Set (EuclideanSpace ℝ (Fin dimension))}
    (hdomain : IsOpen domain) [IsFiniteMeasure (volume.restrict domain)]
    (hregion : MeasurableSet region) (hsubset : region ⊆ domain)
    (ellipticity coefficientBound gradientBound : ℝ)
    (hellipticity : 0 < ellipticity) (hcoefficientBound : 0 ≤ coefficientBound)
    (hgradientBound : 0 ≤ gradientBound)
    {cutoff : EuclideanSpace ℝ (Fin dimension) → ℝ} (hcutoff : IsTestFn domain cutoff)
    (hone : EqOn cutoff 1 region) (hcutoffBound : ∀ point, |cutoff point| ≤ 1)
    (hgradient : ∀ point, ‖gradient cutoff point‖ ≤ gradientBound) :
    ∃ graphBound > 0, ∀ (count : ℕ)
      (graph : H1amb domain), graph ∈ W12 domain →
      ∀ (coefficient : EuclideanSpace ℝ (Fin dimension) →
        EuclideanSpace ℝ (Fin dimension) →L[ℝ] EuclideanSpace ℝ (Fin dimension))
      (flux forcing : Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict domain)),
      (∀ᵐ point ∂volume.restrict domain, ∀ vector,
        ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient point vector) vector) →
      (∀ᵐ point ∂volume.restrict domain, ‖coefficient point‖ ≤ coefficientBound) →
      (flux =ᵐ[volume.restrict domain] fun point =>
        coefficient point (vectorOfClasses (fun index => graph index.succ) point) - forcing point) →
      (∀ test : H01 domain,
        inner ℝ flux (vectorOfClasses (fun index => (test : H1amb domain) index.succ)) = 0) →
      (∀ᵐ point ∂volume.restrict domain, graph 0 point ≤ 1) →
      ‖forcing‖ ≤ dyadicTail count →
      ∃ clamped : Fin count → W12 region,
        (∀ index, ‖clamped index‖ ≤ graphBound) ∧
        ∀ index, ((clamped index : W12 region) : H1amb region) 0
          =ᵐ[volume.restrict region] fun point =>
            intervalClamp (dyadicLevel 0 index.val) (dyadicLevel 0 (index.val + 1)) (graph 0 point) := by
  let valueCoefficient := 4 * coefficientBound ^ 2 / ellipticity + 1
  let sourceCoefficient := 1 / ellipticity + 1
  let energyBound := (volume.restrict region).real univ + (2 / ellipticity) *
    (4 * valueCoefficient * gradientBound ^ 2 * (volume.restrict domain).real univ + sourceCoefficient)
  have hvalueCoefficient : 0 ≤ valueCoefficient := by dsimp only [valueCoefficient]; positivity
  have hsourceCoefficient : 0 ≤ sourceCoefficient := by dsimp only [sourceCoefficient]; positivity
  have henergyBound : 0 ≤ energyBound := by dsimp only [energyBound]; positivity
  refine ⟨1 + energyBound, by positivity, ?_⟩
  intro count graph hgraph coefficient flux forcing hcoercive hbound hflux hweak hupper hforcing
  have hclamp (index : Fin count) : ∃ clamped : W12 region,
      ‖clamped‖ ≤ 1 + energyBound ∧
      ((clamped : W12 region) : H1amb region) 0 =ᵐ[volume.restrict region] fun point =>
        intervalClamp (dyadicLevel 0 index.val) (dyadicLevel 0 (index.val + 1)) (graph 0 point) := by
    obtain ⟨clamped, hclamped, hvalue, henergy⟩ := exists_clamped_energy_bound
      hdomain hregion hsubset graph hgraph coefficient flux forcing ellipticity coefficientBound
      hellipticity hcoefficientBound hcoercive hbound hflux hweak
      (dyadicLevel 0 index.val) (dyadicLevel 0 (index.val + 1)) (dyadicLevel_lt 0 index.val)
      (by simpa only [zero_add] using dyadicLevel_le_limit 0 index.val) hupper
      hcutoff hone hcutoffBound gradientBound hgradientBound hgradient
    have hnormalized := dyadic_normalized_energy_bound index.val count index.isLt
      (sourceNorm := ‖forcing‖) (valueCoefficient := valueCoefficient)
      (sourceCoefficient := sourceCoefficient) (volume := (volume.restrict domain).real univ)
      (gradientBound := gradientBound) (norm_nonneg _) hforcing
      hvalueCoefficient hsourceCoefficient ENNReal.toReal_nonneg
    have henergyBounded : ‖clamped‖ ^ 2 ≤ energyBound := by
      apply henergy.trans
      dsimp only [energyBound, valueCoefficient, sourceCoefficient] at hnormalized ⊢
      calc
        _ = (volume.restrict region).real univ + (2 / ellipticity) *
            ((dyadicLevel 0 (index.val + 1) - dyadicLevel 0 index.val)⁻¹ ^ 2 *
              ((4 * coefficientBound ^ 2 / ellipticity + 1) *
                ((1 - dyadicLevel 0 index.val) ^ 2 * gradientBound ^ 2 * (volume.restrict domain).real univ) +
                (1 / ellipticity + 1) * ‖forcing‖ ^ 2)) := by ring
        _ ≤ _ := add_le_add_right
          (mul_le_mul_of_nonneg_left hnormalized (by positivity : 0 ≤ 2 / ellipticity)) _
    refine ⟨⟨clamped, hclamped⟩, ?_, hvalue⟩
    change ‖clamped‖ ≤ 1 + energyBound
    nlinarith [norm_nonneg clamped, sq_nonneg (‖clamped‖ - 1)]
  choose clamped hnorm hvalue using hclamp
  exact ⟨clamped, hnorm, hvalue⟩

end

end JSPPenrose.DeGiorgi
