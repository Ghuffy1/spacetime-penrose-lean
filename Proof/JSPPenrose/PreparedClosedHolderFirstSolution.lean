import JSPPenrose.PreparedHolderFirstClosed
import JSPPenrose.PreparedClosedC1PrescriptionFirst

/-! C² regularity of the first solution for input data intrinsic to the closed cut. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace JSPPenrose.ChartComparison
open Bundle Set Filter MeasureTheory Manifold Metric FixedProfileJet OuterAtlas ManifoldMixedGraph IntrinsicH1
open EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
local instance closedHolderSolMeas : MeasurableSpace M := borel M
local instance closedHolderSolBorel : BorelSpace M := ⟨rfl⟩

theorem prepared_closed_holder_first_solution (seed data : SmoothInitialData M) (c b : SmoothCoordinateChart M)
    (r₁ r₂ rate : ℝ) (geometry : PreparedHeightGeometry seed c b r₁ r₂ rate)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T) (largeR : r₁ ≤ R) (largeT : r₂ ≤ T) :
    let D := twoEndTruncation c b R T
    ∃ hc : IsCompact (closure (interior D)), ∃ hd : UniqueMDiffOn (𝓡∂ 3) D,
    ∃ hi : closure (interior D) ⊆ D,
    ∀ (Z : M → ℝ) (hZ : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z D) (n τ : ℝ) (hn : 4 ≤ n), 0 < τ →
    CutChartGradientHolder D Z →
    (∃ Y : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Y ∧ EqOn Y Z D) ∧
    ∃ u : IntrinsicH1 data (interior D) hc, ∃ F : M → ℝ, Continuous F ∧
      (∀ x ∉ interior D, F x = 0) ∧ F =ᵐ[data.volume.restrict (interior D)] valueMap data hc u ∧
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F D ∧
      (∃ L ≥ (0 : ℝ), ∀ x ∈ D, data.tangentNorm x (data.gradientWithin D F x) ≤ L) ∧
      (∀ (Y : M → ℝ) (hY : Continuous Y), EqOn Y Z D → ∀ v,
        profileFluxFunctional data hc n (by linarith only [hn]) Y hY u v +
          τ * inner ℝ (valueMap data hc u) (valueMap data hc v) =
          inner ℝ (profileSourceWithin data hc D hd hi n (by linarith only [hn]) Z hZ u) (valueMap data hc v)) := by
  intro D
  have compact : IsCompact D := isCompact_twoEndTruncation_of_one_cut c b geometry.initial
    geometry.first_exterior geometry.second_exterior
  obtain ⟨hc,hd,hi,E,hE,_,family⟩ := prepared_holder_first_closed seed data c b
    r₁ r₂ rate geometry R T hR hT largeR largeT
  refine ⟨hc,hd,hi,?_⟩
  intro Z hZ n τ hn hτ holder
  have npos : 0 < n := by linarith only [hn]
  obtain ⟨Y,hY,agree,_⟩ := exists_C1_extension_on_prepared_two_end_cut seed data c b r₁ r₂ rate geometry
    R T hR hT largeR largeT Z hZ
  refine ⟨⟨Y,hY,agree⟩,?_⟩
  have univDiff : UniqueMDiffOn (𝓡∂ 3) (univ : Set M) := uniqueMDiffOn_univ
  have gCont : Continuous (fun x => data.tangentNorm x (data.gradient Y x)) := by
    apply continuousOn_univ.mp
    apply (data.gradientWithin_norm_continuousOn univDiff hY.contMDiffOn).congr
    intro x hx
    change data.tangentNorm x (data.gradient Y x) = data.tangentNorm x (data.gradientWithin univ Y x)
    rw [data.gradientWithin_eq_gradient_of_uniqueMDiffAt (univDiff x hx) (hY.mdifferentiableAt one_ne_zero)]
  obtain ⟨V,vals⟩ := compact.exists_bound_of_continuousOn hY.continuous.continuousOn
  obtain ⟨G,grads⟩ := hE.exists_bound_of_continuousOn gCont.continuousOn
  obtain ⟨L,hL,solve⟩ := family n τ (max V 0) (max G 0) hn hτ (le_max_right _ _) (le_max_right _ _)
  obtain ⟨u,F,cont,off,rep,reg,pointwise,weak⟩ := solve Y hY
    (fun x hx => by simpa only [Real.norm_eq_abs] using (vals x hx).trans (le_max_left _ _))
    (fun x hx => by
      have bound := grads x hx
      rw [Real.norm_eq_abs,abs_of_nonneg (data.tangentNorm_nonneg _ _)] at bound
      exact bound.trans (le_max_left _ _))
    (holder.congr agree)
  refine ⟨u,F,cont,off,rep,reg,⟨L,hL,pointwise⟩,?_⟩
  intro Y' hY' agree' v
  have fluxBound := profileFluxFunctional_prescribed_sub_bound data hc n npos Y' Y hY' hY.continuous
    0 le_rfl (fun x hx => by rw [agree' (hi hx),agree (hi hx),sub_self,abs_zero]) u
  have sameFlux : profileFluxFunctional data hc n npos Y' hY' u = profileFluxFunctional data hc n npos Y hY.continuous u :=
    sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [mul_zero,zero_mul] using fluxBound))
  rw [sameFlux, ← profileSourceWithin_congr_prescribed data hc D hd hi n npos Y hY.contMDiffOn hZ agree u]
  exact weak v

end JSPPenrose.ChartComparison
