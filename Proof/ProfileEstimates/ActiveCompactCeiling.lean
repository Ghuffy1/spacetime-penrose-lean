module

public import ProfileEstimates.GraphPatchCutoff

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open Filter Set MeasureTheory CoupledWarp
open scoped Topology ENNReal NNReal Classical

/-- Inputs to the scalar weak equation and to the first-order geometric
Sobolev inequality for one test. Every density is given explicitly. -/
def ValidGraphPowerTest {X : Type*} [MeasurableSpace X] (μ γ : Measure X) (j : X → Input)
    (K : X → CovariantTensor) (H : X → ℝ) (scale : ℝ) (hs : 0 < scale) (s k : ℝ)
    (η : X → ℝ) (dη : X → CartesianPoint) (δ τ ε size S : ℝ) (ρ P₀ P₁ : X → ℝ)
    (penalty : ℝ → ℝ) : Prop :=
  let v := fun x => η x * Real.exp (k * (j x).1)
  let Q := fun x => quadratic 1 (K x) scale hs (j x)
  let work := fun x => powerTestWork scale hs (j x) (K x) s k (η x) (dη x) δ τ ε size (ρ x) (P₀ x) (P₁ x) penalty
  let energy := fun x => Real.exp (2*k*(j x).1)*(η x)^2*(Q x + k * ordinaryGraphGradientSq (j x) (j x).2.1)
  let cost := fun x => Real.exp (2*k*(j x).1)*((η x)^2 + axialPair 1 (dη x) (dη x))
  let e := fun x => 16 * ordinaryGraphGradientSq (j x) (cutoffPowerDerivative (j x) k (η x) (dη x)) + (H x)^2 * (v x)^2
  Integrable work μ ∧ (∫ x, work x ∂μ) = 0 ∧ Integrable cost γ ∧
    AEStronglyMeasurable (fun x => (ordinaryGraphWeight (j x):ℝ) * energy x) μ ∧
    AEStronglyMeasurable v γ ∧ Integrable (fun x => (v x)^6) γ ∧ AEStronglyMeasurable e γ ∧
    (∫ x, (v x)^6 ∂γ) ^ (2/3 : ℝ) ≤ S * ∫ x, |v x|^3 * Real.sqrt (e x) ∂γ

/-- A uniform compact ceiling for the active branch under the canonical
weak tests, the first-order geometric Sobolev inequality and the background
bounds. No solution-dependent scalar, gradient or ellipticity bound is a
parameter of the resulting ceiling. -/
theorem exists_active_compact_ceiling {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (scale floor δ τ ε size P N T A S L : ℝ)
    (hs : 0 < scale) (hδ : 0 < δ) (hτ : 0 < τ) (hP : 0 ≤ P) (hN : 0 ≤ N)
    (hT : 0 ≤ T) (hA : 0 ≤ A) (hS : 0 ≤ S) (penalty : ℝ → ℝ) (hpen : ∀ u, penalty u ≤ 1) :
    let k₀ := max 1 (5 * (scale+2)^2 / δ)
    ∃ B : ℝ, ∀ (μ : Measure X) [μ.IsOpenPosMeasure] (j : X → Input) (K : X → CovariantTensor)
      (H φ : X → ℝ) (dφ : X → CartesianPoint) (ρ P₀ P₁ : X → ℝ) (s : ℝ),
      s ∈ Icc (0:ℝ) 1 → Continuous φ → Measurable (fun x => (j x).1) → Measurable (fun x => slopeNormSq 1 (j x)) →
      let Z := fun x => (j x).1
      let γ := μ.withDensity (fun x => (ordinaryGraphWeight (j x) : ℝ≥0∞))
      let region := {x | φ x ≤ 1}
      IsCompact region → ContinuousOn Z region → γ region < ⊤ →
      (∫ x in region, Real.exp (2 * Z x) ∂γ) ≤ Real.exp L →
      (∀ᵐ x ∂μ, floor ≤ height 1 scale hs (j x) ∧
        (∀ i ≠ (0 : SpatialIndex), (j x).2.2.1 i = 0) ∧ (∀ i m, K x i m = K x m i) ∧
        (∀ i m, (j x).2.2.2 i m = (j x).2.2.2 m i) ∧ tensorNormSq 1 (K x) ≤ N ∧
        0 ≤ ρ x ∧ size * (P₀ x + (1 - (denominator 1 scale hs (j x))⁻¹) * P₁ x) ∈ Icc 0 P) →
      (∀ᵐ x ∂γ, axialPair 1 (dφ x) (dφ x) ≤ T ∧ (H x)^2 ≤ A * (1 + quadratic 1 (K x) scale hs (j x))) →
      (∀ m n : ℕ,
        let η := fun x => iterationCutoff m n (φ x)
        let dη := fun x i => deriv (iterationCutoff m n) (φ x) * dφ x i
        ValidGraphPowerTest μ γ j K H scale hs s (k₀ * (3:ℝ)^n) η dη δ τ ε size S ρ P₀ P₁ penalty) →
      ∀ x, φ x < 1 / 2 → Z x ≤ B := by
  intro k₀
  have hk₀ : 1 ≤ k₀ := le_max_left _ _
  obtain ⟨C, hC, hcacc⟩ := exists_active_graph_caccioppoli (Y := X) scale floor δ τ ε size P N hs hδ hτ hP hN penalty hpen
  obtain ⟨J, hJ, hcut⟩ := exists_composed_cutoff_cost T hT
  let C' := S^2 * (32+A) * (1+C)
  have hC' : 0 ≤ C' := by dsimp only [C']; positivity
  obtain ⟨B, hupper⟩ := exists_patch_upper_of_cutoff_estimates (X := X) k₀ C' J L hk₀ hC' hJ
  refine ⟨B, ?_⟩
  intro μ _ j K H φ dφ ρ P₀ P₁ s hpath hφ hZmeas hq Z γ region hcompact hZ hfin hbase hgeom hback htests
  let W := fun x => (ordinaryGraphWeight (j x) : ℝ≥0∞)
  have hweight (x : X) : (1:ℝ≥0∞) ≤ W x := by
    change (1:ℝ≥0∞) ≤ ((ordinaryGraphWeight (j x) : ℝ≥0) : ℝ≥0∞)
    apply ENNReal.coe_le_coe.mpr
    change (1:ℝ) ≤ Real.sqrt (1 + slopeNormSq 1 (j x))
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (show 0 ≤ slopeNormSq 1 (j x) from le_max_left _ _))
  have hdom : μ ≤ γ := by
    have h := withDensity_mono (μ := μ) (show (1 : X → ℝ≥0∞) ≤ᵐ[μ] W from Eventually.of_forall hweight)
    rwa [withDensity_one] at h
  let _ : γ.IsOpenPosMeasure := ⟨fun V ho hn => ((ho.measure_pos μ hn).trans_le (hdom V)).ne'⟩
  let U := fun m => {x | φ x < innerPatchLevel m}
  let D := fun m n => {x | φ x < iterationPatchLevel m n}
  have hsub (m n : ℕ) : D m n ⊆ region := fun _ hx => (lt_trans hx (cutoff_patch_levels m n).2.2).le
  have hUD (m n : ℕ) : U m ⊆ D m n := fun _ hx => hx.trans (cutoff_patch_levels m n).1
  have hsun (m : ℕ) : U m ⊆ region := (hUD m 0).trans (hsub m 0)
  have hDopen (m n : ℕ) : IsOpen (D m n) := isOpen_lt hφ continuous_const
  have hUopen (m : ℕ) : IsOpen (U m) := isOpen_lt hφ continuous_const
  have hreg : MeasurableSet region := (isClosed_le hφ continuous_const).measurableSet
  obtain ⟨M, hM⟩ := (hcompact.image_of_continuousOn hZ).bddAbove
  have hcap (x : X) (hx : x ∈ region) : Z x ≤ M := hM ⟨x, hx, rfl⟩
  have hi (p : ℝ) (hp : 0 ≤ p) : IntegrableOn (fun x => Real.exp (p * Z x)) region γ := by
    apply (integrableOn_const (C := Real.exp (p*M)) hfin.ne).mono' (Real.measurable_exp.comp (measurable_const.mul hZmeas)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem hreg] with x hx
    change ‖Real.exp (p * Z x)‖ ≤ Real.exp (p * M)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hcap x hx) hp)
  have hgeoγ := (withDensity_absolutelyContinuous μ W).ae_le hgeom
  have hresult := hupper γ Z U D hUopen (fun m => hZ.mono (hsun m))
    (fun m => (measure_mono (hsun m)).trans_lt hfin) hUD
    (fun m x hx => by change φ x < innerPatchLevel (m+1); rwa [← (cutoff_patch_levels m 0).2.1])
    (fun m n => (hDopen m n).measurableSet)
    ⟨M, fun m x hx => hcap x (hsun m hx)⟩
    (fun m => (hi 2 (by norm_num)).mono_set (hsub m 0))
    (fun m => (setIntegral_mono_set (hi 2 (by norm_num)) (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Eventually.of_forall (fun x hx => hsub m 0 hx))).trans hbase)
    (fun m n => (hi _ (by positivity : 0 ≤ 2 * (k₀ * (3:ℝ)^n))).mono_set (hsub m n))
  intro x hx
  have hU0 : innerPatchLevel 0 = 1/2 := by norm_num [innerPatchLevel]
  have hxu : x ∈ U 0 := by change φ x < innerPatchLevel 0; rwa [hU0]
  apply hresult _ x hxu
  · intro m n
    let η := fun x => iterationCutoff m n (φ x)
    let dη := fun x i => deriv (iterationCutoff m n) (φ x) * dφ x i
    let k := k₀*(3:ℝ)^n
    have hk' : k₀ ≤ k := by
      have h := mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n := n)) (zero_le_one.trans hk₀)
      simpa only [mul_one] using h
    have hlarge : 5*(scale+2)^2 ≤ k*δ := (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hk')
    obtain ⟨hw, hzero, hcost, hmeas, hv, h₆, he, hms⟩ := htests m n
    obtain ⟨hie, henergy⟩ := hcacc μ K j s k η dη ρ P₀ P₁ hpath (hk₀.trans hk') hlarge hq hgeom hw hzero hcost hmeas
    have hpoint : ∀ᵐ x ∂γ, (∀ i ≠ (0 : SpatialIndex), (j x).2.2.1 i = 0) ∧
        0 ≤ quadratic 1 (K x) scale hs (j x) ∧ (H x)^2 ≤ A*(1+quadratic 1 (K x) scale hs (j x)) := by
      filter_upwards [hgeoγ, hback] with x hh hh'
      refine ⟨hh.2.1, ?_, hh'.2⟩
      apply le_trans _ (orthonormal_axial_quadratic_controls_height (K x) scale hs (j x) hh.2.1 hh.2.2.1 hh.2.2.2.1)
      have hd := inv_pos.mpr (denominator_pos 1 scale hs (j x))
      positivity
    have hpow := graph_power_gain_from_first_order γ j K η H dη scale k A C S hs (hk₀.trans hk') hA hS
      hpoint hv h₆ he hie hcost henergy hms
    refine ⟨η, fun x => axialPair 1 (dη x) (dη x), ?_, ?_, h₆, hcost, hpow⟩
    · filter_upwards [ae_restrict_mem (hDopen m (n+1)).measurableSet, ae_restrict_of_ae hback] with x hx hh
      exact (hcut m n (φ x) (dφ x) hh.1).1 hx
    · filter_upwards [hback] with x hx
      have hh := (hcut m n (φ x) (dφ x) hx.1).2
      split_ifs with h
      · exact hh.1 h
      · exact hh.2 (le_of_not_gt h)

end JSPPenrose.FixedProfileJet

