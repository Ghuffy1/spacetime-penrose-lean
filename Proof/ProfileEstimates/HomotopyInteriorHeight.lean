module

public import ProfileEstimates.InteriorTensorHeight
public import ProfileEstimates.AdaptedNormalCoordinates
public import ProfileEstimates.FixedPointFieldEquation
public import JSPPenrose.ProfileTensorHomotopy

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open SmoothCoordinateChart CoupledWarp ClosedFloorEstimates Filter Set Matrix Manifold
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The tensor in the scalar weak equation is the same scaled tensor that
appears in the first trace on the canonical path. -/
theorem coordinate_tensor_of_homotopy (data : SmoothInitialData M) (s : ℝ) (c : SmoothCoordinateChart M) :
    c.tensorInCoordinates (ProfileHomotopy.dataAt data s) =
      fun y => ProfileHomotopy.tensorFactor s • c.tensorInCoordinates data y := by
  funext y
  ext i k
  unfold tensorInCoordinates
  rw [ProfileHomotopy.dataAt_tensor]
  rfl

/-- Local weak scalar balance on the canonical path expressed with
the actual coordinate flux and the pulled-back source weights. -/
def InteriorScalarBalance (D : Set M) (data : SmoothInitialData M) (F Z : M → ℝ)
    (scale s δ τ ε size : ℝ) (hs : 0 < scale) (ρ P₀ P₁ : M → ℝ) (penalty : ℝ → ℝ) : Prop :=
  ∀ (c : SmoothCoordinateChart M), c.chart.source ⊆ (𝓡∂ 3).interior M →
    ∀ U : Set SpatialPoint, IsOpen U → U ⊆ c.chart.target →
    (∀ y ∈ U, c.chart.symm y ∈ interior D ∩ (𝓡∂ 3).interior M) →
    CanonicalWeakBalanceOn c data scale s δ τ ε size hs U (F ∘ c.chart.symm) (Z ∘ c.chart.symm)
      (c.tensorInCoordinates data) (ρ ∘ c.chart.symm) (P₀ ∘ c.chart.symm) (P₁ ∘ c.chart.symm) penalty

/-- Strict height at an arbitrary manifold interior point on the entire
nonterminal canonical homotopy. The proof constructs the aligned normal
chart, and proves the first field is zero on the late interval. -/
theorem strict_intrinsic_height_on_homotopy [T2Space M] (D : Set M) (data : SmoothInitialData M)
    (F Z : M → ℝ) (scale s δ τ ε size : ℝ) (hs : 0 < scale) (hs₀ : 0 ≤ s) (hs₄ : s < 4)
    (hδ : δ ≤ 1/8) (hτ : 0 < τ) (hD : IsCompact D)
    (hF : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F D) (hZ : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z D)
    (hDir : ∀ p ∈ D, p ∉ interior D ∩ (𝓡∂ 3).interior M → F p = 0)
    (ρ P₀ P₁ : M → ℝ) (penalty : ℝ → ℝ)
    (hρ : Continuous ρ) (h₀ : Continuous P₀) (h₁ : Continuous P₁) (hp : Continuous penalty) (hp₀ : penalty 0 = 1) :
    let d := ProfileHomotopy.dataAt data s
    EqOn (intrinsicFirstTrace d F Z 1 scale hs) (fun p => τ*F p) (interior D) →
    InteriorScalarBalance D d F Z scale s δ τ ε size hs ρ P₀ P₁ penalty →
    let t := fun p => profileHeight (V := ℝ) scale hs (Z p,data.tangentNorm p (data.gradient F p))
    (∀ p ∈ interior D ∩ (𝓡∂ 3).interior M, -ε ≤ t p) →
    ∀ p ∈ interior D ∩ (𝓡∂ 3).interior M,
    (∀ (c : SmoothCoordinateChart M) (x : SpatialPoint), x ∈ c.chart.target → c.chart.symm x = p →
      c.metricInCoordinates data x = 1 → fderiv ℝ (c.metricInCoordinates data) x = 0 →
      ∃ N : ℝ, (∀ k i m, |partialDerivative k (fun y => c.tensorInCoordinates d y i m) x| ≤ N) ∧
        ρ p+(27+2*profileSlope scale (-ε))*tensorNormSq 1 (c.tensorInCoordinates d x)+6*N < size*P₀ p ∧
        profileSlope scale (-ε)*(τ*F p)^2/8-coordinateRicci (c.metricInCoordinates data) x 0 0 ≤ size*P₁ p) →
    -ε < t p := by
  intro d htrace hweak t hfloor p hpD hmargins
  have hfirst := solves_first_trace_of_intrinsic_equation D d F Z 1 scale τ hs hF htrace
  have hFreg (y : M) (hy : y ∈ interior D) :=
    (hF y (interior_subset hy)).contMDiffAt (mem_interior_iff_mem_nhds.mp hy)
  obtain ⟨c,hsrc,hxt,hcenter,_,_,hg,hgn,haxis⟩ :=
    exists_slope_aligned_normal_chart data F p hpD.2 ((hFreg p hpD.1).mdifferentiableAt (by norm_num))
  let U := c.chart.target ∩ c.chart.symm ⁻¹' interior D
  have ho : IsOpen U := c.chart.continuousOn_symm.isOpen_inter_preimage c.chart.open_target isOpen_interior
  have hu : U ⊆ c.chart.target := inter_subset_left
  have hx : (0 : SpatialPoint) ∈ U := ⟨hxt,by simpa only [mem_preimage,hcenter] using hpD.1⟩
  have hreg (y : SpatialPoint) (hy : y ∈ U) : c.chart.symm y ∈ interior D ∩ (𝓡∂ 3).interior M :=
    ⟨hy.2,hsrc (c.chart.map_target hy.1)⟩
  let f := F ∘ c.chart.symm
  let z := Z ∘ c.chart.symm
  let K := c.tensorInCoordinates d
  have hz : ContDiffOn ℝ 1 z U := by
    intro y hy
    have h := (hZ _ (interior_subset hy.2)).contMDiffAt (mem_interior_iff_mem_nhds.mp hy.2)
    exact (h.comp y ((c.inverse_smooth.contMDiffAt (c.chart.open_target.mem_nhds hy.1)).of_le (by simp))).contDiffAt.contDiffWithinAt
  have hscalar := hweak c hsrc U ho hu hreg
  let tc := c.profileHeightInChart d scale hs z f
  have ht (y : SpatialPoint) (hy : y ∈ U) : tc y = t (c.chart.symm y) :=
    c.profileHeightInChart_eq_intrinsic_height d scale hs Z F hy.1 ((hFreg _ hy.2).mdifferentiableAt (by norm_num))
  have htc (y : SpatialPoint) (hy : y ∈ U) : -ε ≤ tc y := (ht y hy).symm ▸ hfloor _ (hreg y hy)
  have hgoal : tc 0 = t p := (ht 0 hx).trans (congrArg t hcenter)
  rw [← hgoal]
  obtain ⟨N,hN,hcharge,hcurv⟩ := hmargins c 0 hxt hcenter hg hgn
  let R := ρ ∘ c.chart.symm
  let B₀ := P₀ ∘ c.chart.symm
  let B₁ := P₁ ∘ c.chart.symm

  have hcont (W : M → ℝ) (hW : Continuous W) : ContinuousOn (W ∘ c.chart.symm) U :=
    hW.comp_continuousOn (c.chart.continuousOn_symm.mono hu)
  have hcharge' : R 0+(27+2*profileSlope scale (-ε))*tensorNormSq 1 (K 0)+6*N < size*B₀ 0 := by
    simpa only [R,B₀,Function.comp_apply,hcenter,K] using hcharge
  by_cases hstage : s ≤ 3
  · have hy := strict_height_in_normal_interior D d F Z 1 1 scale s δ τ ε size N (by norm_num) hs hs₀ hstage hδ
      hτ.le (by simpa only [mul_one] using hfirst) c hsrc ho hu hreg 0 hx hg hgn R B₀ B₁ penalty
      (hcont ρ hρ) (hcont P₀ h₀) (hcont P₁ h₁) hp hp₀
    simp only [one_smul] at hy
    apply hy hz haxis hscalar htc hN hcharge'
    simpa only [show c.metricInCoordinates d = c.metricInCoordinates data from rfl,B₁,Function.comp_apply,hcenter] using hcurv
  · have hk (y : SpatialPoint) : K y = 0 := by
      ext i j
      change d.secondFundamentalForm _ _ _ = (0 : ℝ)
      rw [ProfileHomotopy.dataAt_tensor_eq_zero_of_three_le data (le_of_not_ge hstage)]; rfl
    have hzero : SolvesFirstTrace D d F Z 0 scale τ hs := by
      intro ch y hy hyD
      obtain ⟨h₂,heq⟩ := hfirst ch y hy hyD
      refine ⟨h₂,?_⟩
      have hK : ch.tensorInCoordinates d y = 0 := by
        ext i j
        change d.secondFundamentalForm _ _ _ = (0 : ℝ)
        rw [ProfileHomotopy.dataAt_tensor_eq_zero_of_three_le data (le_of_not_ge hstage)]; rfl
      simpa only [hK,smul_zero] using heq
    have hvan := classical_first_profile_eq_zero D d F Z scale τ hs hτ hD hF.continuousOn hDir hzero
    have hfzero : f =ᶠ[𝓝 (0 : SpatialPoint)] (fun _ => 0) := by
      filter_upwards [ho.mem_nhds hx] with y hy using hvan (interior_subset hy.2)
    have hdf : fderiv ℝ f 0 = 0 := by rw [hfzero.fderiv_eq]; simp
    apply strict_height_at_stationary_first_profile D d F Z 0 scale s δ τ ε size hs hs₀ hs₄ hδ hzero
      c hsrc ho hu hreg 0 hx hg R B₀ B₁ penalty (hcont ρ hρ) (hcont P₀ h₀) (hcont P₁ h₁) hp hp₀ hz hdf hscalar htc
    have hN₀ := (abs_nonneg _).trans (hN 0 0 0)
    change R 0+tensorNormSq 1 (K 0) < size*B₀ 0
    rw [hk 0] at hcharge' ⊢
    simp only [tensorNormSq_one,Matrix.zero_apply,zero_pow (by decide : 2≠0),Finset.sum_const_zero,
      mul_zero,add_zero] at hcharge' ⊢
    linarith only [hcharge',hN₀]

end JSPPenrose.FixedProfileJet
