import JSPPenrose.ExhaustionPhysicalBulk

/-! Testing the intrinsic source limit in any smooth chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison
variable [T2Space M]
variable (P : ExhaustionData data)

open CompactFlatHessian IntrinsicFixedProfileSecondMap PreparedHolderProblem


def chartBulk (c : SmoothCoordinateChart M) (F Z : M → ℝ) :=
  canonicalCoordinateBulk c data P.n 0 P.δ P.τ P.ε P.size P.positive
    (F ∘ c.chart.symm) (Z ∘ c.chart.symm) (c.tensorInCoordinates data)
    (P.ρ ∘ c.chart.symm) (P.weight 4 ∘ c.chart.symm) (P.weight (2*P.β) ∘ c.chart.symm) P.penalty

omit [T2Space M] in
theorem chartBulk_eq (c : SmoothCoordinateChart M) {K : Set SpatialPoint}
    (ht : K ⊆ c.chart.target) (F Z : M → ℝ)
    (hf : ∀ x ∈ K, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm x))
    (hz : ∀ x ∈ K, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z (c.chart.symm x)) :
    ContinuousOn (P.chartBulk c F Z) K ∧ ∀ x ∈ K,
      P.chartBulk c F Z x = c.volumeDensity data x * P.bulk F Z (c.chart.symm x) := by
  have eq (x) (hx : x ∈ K) : P.chartBulk c F Z x =
      c.volumeDensity data x * P.bulk F Z (c.chart.symm x) :=
    original_chart_scalar_bulk c data F Z P.n 0 P.δ P.τ P.ε P.size P.positive
      P.ρ (P.weight 4) (P.weight (2*P.β)) P.penalty x (ht hx) (hf x hx) (hz x hx)
  have cont : ContinuousOn (P.bulk F Z ∘ c.chart.symm) K := fun x hx =>
    (P.bulk_continuousAt F Z (hf x hx) (hz x hx)).comp_continuousWithinAt
      (c.chart.continuousOn_symm.mono ht x hx)
  exact ⟨(((c.volumeDensity_continuousOn data).mono ht).mul cont).congr eq,eq⟩

local instance ExhaustionBulkTestMeas : MeasurableSpace M := borel M
local instance ExhaustionBulkTestBorel : BorelSpace M := ⟨rfl⟩
variable {P}

theorem LocalLimit.bulk_test (G : P.LocalLimit) (c : SmoothCoordinateChart M)
    {K : Set SpatialPoint} (hc : IsCompact K) (ht : K ⊆ c.chart.target)
    (φ : SpatialPoint → ℝ) (hφ : Continuous φ) :
    Tendsto (fun n => ∫ x in interior K, -P.chartBulk c (G.u n).F (G.u n).Z x * φ x) atTop
      (𝓝 (∫ x in interior K, -P.chartBulk c G.F G.Z x * φ x)) := by
  let W := c.chart.symm '' K
  let V := interior K
  have hv : V ⊆ K := interior_subset
  have symm := c.chart.continuousOn_symm.mono ht
  have hw : IsCompact W := hc.image_of_continuousOn symm
  obtain ⟨ct,eq⟩ := P.chartBulk_eq c ht G.F G.Z (fun x _ => G.first_equation.1 _)
    (fun x _ => G.regular.2 _)
  obtain ⟨A,ha⟩ := hc.exists_bound_of_continuousOn hφ.continuousOn
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have lim : Tendsto (fun n => A * ∫ x in W, G.bulkError n x ∂data.volume) atTop (𝓝 0) := by
    simpa only [mul_zero] using (G.bulk_limit hw).const_mul A
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ lim
  filter_upwards [G.inside hw,G.bulk_reg hw] with n hn hreg
  have nb (x) (hx : x ∈ K) := mem_interior_iff_mem_nhds.mp (hn (mem_image_of_mem _ hx))
  obtain ⟨ct',eq'⟩ := P.chartBulk_eq c ht (G.u n).F (G.u n).Z
    (fun x hx => (G.u n).equations.first_regular.contMDiffAt (nb x hx))
    (fun x hx => (G.u n).equations.second_regular.contMDiffAt (nb x hx))
  let a := P.chartBulk c (G.u n).F (G.u n).Z
  let b := P.chartBulk c G.F G.Z
  have it := ((ct'.neg.mul hφ.continuousOn).integrableOn_compact hc (μ:=volume)).mono_set hv
  have jt := ((ct.neg.mul hφ.continuousOn).integrableOn_compact hc (μ:=volume)).mono_set hv
  have cont := hreg.1.comp symm (fun _ hx => mem_image_of_mem _ hx)
  have tr := response_chart_integral c data (fun y _ => P.geom.interior y) V isOpen_interior
    (hv.trans ht) _ (cont.mono hv)
  have aux : (∫ x in V, |a x - b x|) ≤ ∫ x in W, G.bulkError n x ∂data.volume := by
    refine le_trans ?_ (setIntegral_mono_set hreg.2 (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall (show c.chart.symm '' V ⊆ W from image_mono hv)))
    rw [tr]
    apply le_of_eq
    apply setIntegral_congr_fun isOpen_interior.measurableSet
    intro x hx
    dsimp only [a,b]
    rw [eq' _ (hv hx),eq _ (hv hx),← mul_sub,abs_mul,abs_of_nonneg (c.volumeDensity_nonneg data x)]
    rfl
  erw [← integral_sub it jt]
  calc
    _ ≤ ∫ x in V, ‖-a x * φ x - -b x * φ x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in V, A * |a x - b x| := by
      refine setIntegral_mono_on (it.sub jt).norm
        (((ct'.sub ct).abs.integrableOn_compact hc).mono_set hv |>.integrable.const_mul A)
        isOpen_interior.measurableSet ?_
      intro x hx
      rw [← sub_mul,norm_mul,neg_sub_neg,norm_sub_rev,Real.norm_eq_abs,mul_comm]
      exact mul_le_mul_of_nonneg_right (ha x (hv hx)) (abs_nonneg _)
    _ ≤ _ := by
      rw [integral_const_mul]
      rcases K.eq_empty_or_nonempty with h|⟨x,hx⟩
      · simp [W,V,h]
      exact mul_le_mul_of_nonneg_left aux ((norm_nonneg _).trans (ha x hx))

end JSPPenrose.FixedProfileJet.ExhaustionData
