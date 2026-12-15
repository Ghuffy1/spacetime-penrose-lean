import PhysicalPowerFlux

/-! Transfer the starting integral in physical volume to a compact set in an
interior chart. The same density and chart apply to both starting moments. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet
open MeasureTheory Set Filter Manifold SmoothCoordinateChart
open scoped Topology ContDiff Manifold
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]
local instance compactMassMeas : MeasurableSpace M := borel M
local instance compactMassBorel : BorelSpace M := ⟨rfl⟩

theorem integral_on_compact_chart_image (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hint : ∀ q∈c.chart.source, (𝓡∂ 3).IsInteriorPoint q) (K : Set SpatialPoint)
    (hK : IsCompact K) (ht : K⊆c.chart.target) (f : SpatialPoint → ℝ) (F : M → ℝ)
    (hf : ContinuousOn f K) (matchF : ∀ y∈K, F (c.chart.symm y)=f y) :
    (∫ q in c.chart.symm '' K, F q ∂data.volume) = ∫ y in K, c.volumeDensity data y*f y := by
  classical
  let patch := c.chart.symm '' K
  have hpatch : IsCompact patch := hK.image_of_continuousOn (c.chart.continuousOn_symm.mono ht)
  have inside : patch⊆c.chart.source := by
    rintro _ ⟨y,hy,rfl⟩
    exact c.chart.map_target (ht hy)
  have hmeas : AEStronglyMeasurable (K.indicator f) (c.coordinateVolume data) :=
    (aestronglyMeasurable_indicator_iff hK.measurableSet).mpr (hf.aestronglyMeasurable hK.measurableSet)
  have onSource (q : M) (hq : q∈c.chart.source) : patch.indicator F q=K.indicator f (c.chart q) := by
    by_cases h : c.chart q∈K
    · have mem : q∈patch := ⟨c.chart q,h,c.chart.left_inv hq⟩
      rw [indicator_of_mem mem,indicator_of_mem h,← matchF _ h,c.chart.left_inv hq]
    · have out : q∉patch := by
        rintro ⟨y,hy,rfl⟩
        exact h ((c.chart.right_inv (ht hy)).symm ▸ hy)
      rw [indicator_of_notMem out,indicator_of_notMem h]
  calc
    _ = ∫ q in c.chart.source, patch.indicator F q ∂data.volume := by
      rw [setIntegral_indicator hpatch.measurableSet,inter_eq_right.mpr inside]
    _ = ∫ q in c.chart.source, K.indicator f (c.chart q) ∂data.volume :=
      setIntegral_congr_fun c.chart.open_source.measurableSet onSource
    _ = ∫ y in c.chart.target, c.volumeDensity data y*K.indicator f y := c.integral_volumeDensity data hint _ hmeas
    _ = ∫ y in c.chart.target, K.indicator (fun p => c.volumeDensity data p*f p) y := by
      apply setIntegral_congr_fun c.chart.open_target.measurableSet
      intro y _
      by_cases h : y∈K <;> simp [h]
    _ = _ := by rw [setIntegral_indicator hK.measurableSet,inter_eq_right.mpr ht]

/-- A lower Jacobian bound converts a single physical bound into the two
Euclidean integrals required for the Sobolev gain and its iteration. -/
theorem compact_chart_starting_integrals (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hint : ∀ q∈c.chart.source, (𝓡∂ 3).IsInteriorPoint q) (K : Set SpatialPoint)
    (hK : IsCompact K) (ht : K⊆c.chart.target) (X z : SpatialPoint → ℝ) (F : M → ℝ)
    (hX : ContinuousOn X K) (hz : ContinuousOn z K) (pos : ∀ y∈K, 0≤X y)
    (jac : ∀ y∈K, 1/2≤c.volumeDensity data y)
    (matchF : ∀ y∈K, F (c.chart.symm y)=X y^2+X y*Real.exp (2*z y)) (B : ℝ)
    (mass : (∫ q in c.chart.symm '' K, F q ∂data.volume)≤B) :
    (∫ y in K, X y^2)≤2*B ∧ (∫ y in K, X y*Real.exp (2*z y))≤2*B := by
  let g := fun y => X y^2+X y*Real.exp (2*z y)
  have hc : ContinuousOn (fun y => X y*Real.exp (2*z y)) K :=
    hX.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hz))
  have hg : ContinuousOn g K := (hX.pow 2).add hc
  have hj := (c.volumeDensity_continuousOn data).mono ht
  have hw := (integral_on_compact_chart_image c data hint K hK ht g F hg matchF).symm.trans_le mass
  have bound : (∫ y in K, g y)≤2*B := by
    have p := setIntegral_mono_on (μ:=volume) (hg.integrableOn_compact hK)
      ((continuousOn_const.mul (hj.mul hg)).integrableOn_compact hK) hK.measurableSet (fun y hy => by
        have nn : 0≤g y := add_nonneg (sq_nonneg _) (mul_nonneg (pos y hy) (Real.exp_pos _).le)
        exact show g y≤2*(c.volumeDensity data y*g y) by nlinarith only [mul_nonneg (sub_nonneg.mpr (jac y hy)) nn])
    change (∫ y in K, g y)≤∫ y in K, 2*(c.volumeDensity data y*g y) at p
    rw [integral_const_mul] at p
    exact p.trans (by linarith only [hw])
  exact ⟨(setIntegral_mono_on ((hX.pow 2).integrableOn_compact hK) (hg.integrableOn_compact hK) hK.measurableSet
      fun y hy => le_add_of_nonneg_right (mul_nonneg (pos y hy) (Real.exp_pos _).le)).trans bound,
    (setIntegral_mono_on (hc.integrableOn_compact hK) (hg.integrableOn_compact hK) hK.measurableSet
      fun y _ => le_add_of_nonneg_left (sq_nonneg (X y))).trans bound⟩

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.compact_chart_starting_integrals
