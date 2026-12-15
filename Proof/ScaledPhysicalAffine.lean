module
public import NormalizedGeometry
@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.ScaledSlope
open MeasureTheory Filter Set Metric NormedSpace Manifold SmoothCoordinateChart FixedProfileJet
open GradientDrop GradientPhase GradientAffine CompactFlatHessian EllipticPdes.Embedding
open scoped Manifold Topology ContDiff ENNReal Matrix.Norms.Elementwise
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- Gradient drop or a physical nonzero affine start at arbitrary positive spatial and
slope scales. All thresholds precede the scales. The Bochner flux and the smallness of
the cutoff Hessian energy follow from the chart equation. -/
theorem scaled_drop_or_affine_with_margin [T2Space M] (κ Λ α G ν ε : ℝ)
    (hκ : 0<κ) (hΛ : 0≤Λ) (hα : 0<α) (hG : 0≤G) (hν : 0<ν) (hε : 0<ε) :
    ∃ δ > (0:ℝ), ∃ γ > (0:ℝ), γ≤1/2 ∧
    ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M),
      (∀ x∈c.chart.source, (𝓡∂ 3).IsInteriorPoint x) →
    ∀ (U : Set SpatialPoint) (_ : IsOpen U) (_ : U⊆c.chart.target)
      (center : SpatialPoint) (r m : ℝ) (_ : 0<r) (_ : 0<m) (_ : closedBall center r ⊆ U)
      (F : M → ℝ) (scale τ a : ℝ) (hscale : 0<scale) (Z : SpatialPoint → ℝ) (K : TensorField),
      (∀ y∈U, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 F (c.chart.symm y)) →
      let f := F ∘ c.chart.symm
      let g := c.metricInCoordinates data
      let q := c.profileSlopeSquareInChart data f
      let A := chartDeficitPrincipal c data scale hscale f Z
      let B := chartDeficitDrift c data scale τ a hscale f Z K
      let E := fun y => c.volumeDensity data y*data.intrinsicTensorNormSq (data.hessianTensor F) (c.chart.symm y)
      let O := ball center r
      (∀ y∈O, ChartTraceEquation c data scale τ a hscale Z f K y) →
      ContinuousOn B (closedBall center r) → (∀ y∈O, q y≤m^2) →
      (∀ y∈O, ‖A y‖≤Λ) → (∀ y∈O, ∀ v, κ*‖v‖^2 ≤ inner ℝ (A y v) v) →
      (∀ y∈O, r*‖B y‖≤δ*m^2) →
      (∀ y∈O, α*(r^2*E y)-δ*m^2 ≤ r^2*c.bochnerDivergenceDensity data f y) →
      (∀ y∈O, ‖Elliptic.matrixCLM (g y)⁻¹-1‖≤1/16) →
      (∀ y∈O, ν≤c.volumeDensity data y) → (∀ y∈O, ∀ i, g y i i≤G) →
      (∀ y∈O, ∀ k i j, r*|coordinateChristoffel g y k i j|≤δ) →
      (∀ y∈ball center (r/4), q y≤(1-γ)*m^2) ∨
      ∃ p : SpatialPoint →L[ℝ] ℝ, ∃ b : ℝ, (5/8)*m≤‖p‖ ∧ ‖p‖≤2*m ∧
        ∀ y∈closedBall center (r/16), |f y-(p y+b)|≤ε*m*r := by
  let β := α*ν/(18*G^2+1)
  have hβ : 0<β := div_pos (mul_pos hα hν) (by positivity)
  have hβid : β*(18*G^2+1)=α*ν := div_mul_cancel₀ _ (by positivity)
  have hbudget : β*(18*G^2)≤α*ν := by nlinarith only [hβid,hβ]
  obtain ⟨d,hd,γ,hγ,hγhalf,hstep⟩ := scaled_drop_or_affine_of_normalized_jets (M:=M) κ Λ β ε hκ hΛ hβ hε
  let δ := min 1 (d/(108*β+1))
  have hδ : 0<δ := lt_min one_pos (div_pos hd (by positivity))
  have hcost : δ*(108*β+1)≤d := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have herr : β*108*δ^2+δ≤d := by
    have hh := mul_nonneg (mul_nonneg hβ.le hδ.le) (sub_nonneg.mpr (show δ≤1 from min_le_left _ _))
    nlinarith only [hcost,hh]
  have hδd : δ≤d := by nlinarith only [herr,mul_nonneg hβ.le (sq_nonneg δ)]
  refine ⟨δ,hδ,γ,hγ,hγhalf,?_⟩
  intro c data hint U hU htarget center r m hr hm hclose F scale τ a hscale Z K hreg f g q A B E O
    htrace hB hq hA hκA hdr hboch hg hρ hdiag hΓ
  let T := positiveAffineEquiv center hr
  let V := ball (0:SpatialPoint) 1
  have him : T '' V=O := by simpa [O,T,V] using positiveAffineEquiv_image_ball center hr 1
  have hmap : MapsTo T V O := fun x hx => him ▸ mem_image_of_mem T hx
  have hOU : O ⊆ U := ball_subset_closedBall.trans hclose
  have hf : ContDiffOn ℝ 2 f U := fun y hy =>
    (c.scalar_contDiffAt_of_contMDiffAt_two F (htarget hy) (hreg y hy)).contDiffWithinAt
  let fn := slopeNormalize f center r m
  have hfn : ContDiffOn ℝ 2 fn V := fun x hx => (contDiffAt_const.smul
    (gradientRescale_contDiffAt f center r x (hf.contDiffAt (hU.mem_nhds (hOU (hmap hx)))))).contDiffWithinAt
  have hload (x) (hx : x∈V) : β*hessianSquare fn x-d ≤ r^2/m^2*c.bochnerDivergenceDensity data f (T x) := by
    have hy := hmap hx
    have hU' := hOU hy
    have hi := normalized_flat_coercivity c data F center hr hm hα hβ hG hδ.le hbudget x
      (htarget hU') (hreg _ hU') (hq _ hy) (hg _ hy) (hρ _ hy) (hdiag _ hy) (hΓ _ hy)
    change β*hessianSquare fn x ≤ α*(r^2/m^2)*E (T x)+β*108*δ^2 at hi
    have hb : α*(r^2/m^2)*E (T x)-δ ≤ r^2/m^2*c.bochnerDivergenceDensity data f (T x) := by
      have := hboch (T x) hy
      field_simp [hm.ne']
      linarith only [this]
    linarith only [hi,hb,herr]
  rcases hstep c data hint U hU htarget center r m hr hm hclose scale τ a hscale f Z K hf htrace hB hq hA hκA
    (fun y hy => (hdr y hy).trans (mul_le_mul_of_nonneg_right hδd (sq_nonneg _))) fn hfn
    (fun x hx => normalized_slope_relative c data f center hr hm x (hg _ (hmap hx))) hload with hd'|ha
  · exact Or.inl hd'
  right
  obtain ⟨p,b,hp,hp',ha⟩ := ha
  refine ⟨m • p,m*r*b-(m • p) center,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hm,mul_comm (5/8:ℝ)]; exact mul_le_mul_of_nonneg_left hp hm.le
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hm,mul_comm (2:ℝ)]; exact mul_le_mul_of_nonneg_left hp' hm.le
  intro y hy
  have him16 : (fun x : SpatialPoint => center+r • x) '' closedBall (0:SpatialPoint) (1/16)=closedBall center (r/16) := by
    simpa only [mul_one_div] using image_closedBall_affine_rescale center hr (1/16)
  obtain ⟨x,hx,rfl⟩ := him16.symm ▸ hy
  have hval := ha x hx
  have he : f (center+r • x)-((m • p) (center+r • x)+(m*r*b-(m • p) center)) =
      (m*r)*(fn x-(p x+b)) := by
    simp only [fn,slopeNormalize,gradientRescale,Pi.smul_apply,ContinuousLinearMap.smul_apply,map_add,map_smul,smul_eq_mul]
    field_simp
    <;> ring
  rw [he,abs_mul,abs_of_pos (mul_pos hm hr)]
  calc _ ≤ (m*r)*ε := mul_le_mul_of_nonneg_left hval (mul_nonneg hm.le hr.le)
       _ = _ := by ring

end JSPPenrose.ScaledSlope
#print axioms JSPPenrose.ScaledSlope.scaled_drop_or_affine_with_margin
