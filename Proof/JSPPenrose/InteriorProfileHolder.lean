module

public import InteriorTraceRegularity
public import JSPPenrose.LocalizedNaturalGrowthHolder

/-! Interior Hölder regularity of the first derivative and physical source growth. -/
@[expose] public section
noncomputable section
namespace JSPPenrose.FixedAxisFreezing

open EllipticPdes EllipticPdes.Sobolev EllipticPdes.Regularity
open scoped RealInnerProductSpace
open Filter MeasureTheory Metric Set Manifold SmoothCoordinateChart FixedProfileJet CoupledWarp
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise ENNReal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

/-- The physical first trace equation supplies the Hessian forcing mass for the second
equation's local Hölder estimate. The matrix, drift, and weak source identity are
the second equation inputs. The exponent and constant are common to the profiles. -/
theorem interior_holder_of_first_trace_and_second_weak_equation
    (scale floor ceiling M₀ G ν Vmax h : ℝ) (hs : 0 < scale) (hM : 0 ≤ M₀)
    (hG : 0 ≤ G) (hν : 0 < ν) (hVmax : 0 ≤ Vmax) (hh : 0 < h)
    (ellipticity coefficientBound driftBound sourceBound bound k : ℝ)
    (hell : 0 < ellipticity) (hcoeff : 0 ≤ coefficientBound) (hDr : 0 ≤ driftBound)
    (hS : 0 ≤ sourceBound) (hB : 0 ≤ bound) (hk : 0 ≤ k) :
    ∃ r₀ > (0 : ℝ), ∀ R, 0 < R → R ≤ r₀ →
    ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (V : Set SpatialPoint),
      IsCompact V → V ⊆ c.chart.target →
    ∃ e > (0 : ℝ), ∃ γ > (0 : ℝ), ∃ C ≥ (0 : ℝ),
    ∀ (D : Set M) (F Z : M → ℝ) (a τ : ℝ) (U : Set SpatialPoint) (center : SpatialPoint),
      let f := F ∘ c.chart.symm
      let z := Z ∘ c.chart.symm
      let density := fun y => c.volumeDensity data y *
        data.intrinsicTensorNormSq (data.hessianTensor F) (c.chart.symm y)
      let ball₀ := ball center (R/16)
      (∀ x ∈ c.chart.source, (𝓡∂ 3).IsInteriorPoint x) →
      IsOpen U → U ⊆ c.chart.target →
      (∀ y ∈ U, c.chart.symm y ∈ interior D ∩ (𝓡∂ 3).interior M) →
      (∀ y ∈ U, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm y)) →
      ContDiffOn ℝ 1 z U → |a| ≤ 1 → SolvesFirstTrace D data F Z a scale τ hs →
      (∀ y ∈ U, interiorTraceBoundsAt c data scale floor ceiling M₀ G ν Vmax h e τ hs z f y) →
      closedBall center (2*R) ⊆ U → closedBall center (2*R) ⊆ V →
      Integrable density (volume.restrict ball₀) →
      Measurable (ball₀.indicator density) →
    ∀ (A : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
      (drift : Lp SpatialPoint 2 (volume.restrict ball₀)) (source : SpatialPoint → ℝ),
      AEStronglyMeasurable A (volume.restrict ball₀) →
      (∀ᵐ x ∂volume.restrict ball₀, ‖A x‖ ≤ coefficientBound) →
      (∀ᵐ x ∂volume.restrict ball₀, ∀ v, ellipticity * ‖v‖^2 ≤ inner ℝ (A x v) v) →
      MemLp (gradient z) 2 (volume.restrict ball₀) → Integrable source (volume.restrict ball₀) →
      HasWeakFDerivOn ⟨ball₀, isOpen_ball⟩ z (fun x => innerSL ℝ (gradient z x)) volume →
      (∀ test : testFunctions ball₀,
        (∫ x in ball₀, inner ℝ (A x (gradient z x) + drift x) (gradient (test : SpatialPoint → ℝ) x)) =
          ∫ x in ball₀, -source x * (test : SpatialPoint → ℝ) x) →
      (∀ᵐ x ∂volume.restrict ball₀, |z x| ≤ bound) →
      (∀ᵐ x ∂volume.restrict ball₀, |source x| ≤ sourceBound*(1+‖gradient z x‖^2) + k*density x) →
      (∀ᵐ x ∂volume.restrict ball₀, ‖drift x‖ ≤ driftBound) →
      ∀ x ∈ ball center ((R/16)/2), ∀ y ∈ ball center ((R/16)/2),
        |z y-z x| ≤ C*dist y x^γ := by
  obtain ⟨α,hα,hα1,r₀,hr₀,hgeom⟩ := interior_first_trace_regularities (M:=M)
    scale floor ceiling M₀ G ν Vmax h hs hM hG hν hVmax hh
  refine ⟨min r₀ 1, lt_min hr₀ one_pos, ?_⟩
  intro R hR hRs c data V hV hVt
  obtain ⟨e,he,H,hH,E,hE,P,hP,hinterior⟩ := hgeom R hR (hRs.trans (min_le_left _ _)) c data V hV hVt
  have hR1 := hRs.trans (min_le_right _ _)
  obtain ⟨γ,hγ,C,hC,hhold⟩ := exists_uniform_holder_from_local_hessian_mass
    (R/4) (k*E) (2*α) ellipticity coefficientBound driftBound sourceBound bound (R/16)
    (by positivity) (by linarith) (mul_nonneg hk hE) (by positivity) (by linarith)
    hell hcoeff hDr hS hB (by positivity) (by linarith)
  refine ⟨e,he,γ,hγ,C,hC,?_⟩
  intro D F Z a τ U center f z density ball₀ hint hU ht hdom hF hz ha htrace hgeomBounds hOU hOV
    hdi hdm A drift src hA hAn hAc hgrad hsrc hw heq hzB hsrcB hdr
  obtain ⟨_,hmass⟩ := hinterior D F Z a τ U hint hU ht hdom hF hz ha htrace hgeomBounds
  have hsmall : ball₀ ⊆ U := (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (show R/16 ≤ 2*R by linarith))).trans hOU
  have hmeas : Measurable (ball₀.indicator (fun x => k*density x)) := by
    convert (measurable_const (a:=k)).mul hdm using 1
    funext x
    by_cases hx : x ∈ ball₀ <;> simp [hx]
  apply hhold center A hA hAn hAc drift z (gradient z) src (fun x => k*density x)
    hw (hz.continuousOn.mono hsmall) hgrad hsrc (hdi.const_mul k) hmeas
    (Eventually.of_forall (fun x => mul_nonneg hk (mul_nonneg (c.volumeDensity_nonneg data x)
      (data.intrinsicTensorNormSq_nonneg _ _)))) heq hzB hsrcB hdr
  intro x hx s hpos hsize
  have hball : closedBall x R ⊆ closedBall center (2*R) := by
    apply closedBall_subset_closedBall'
    have hdist : dist x center < R/16 := hx
    linarith
  have hm := (hmass x (hball.trans hOU) (hball.trans hOV) s hpos (by linarith)).1
  simp_rw [ENNReal.ofReal_mul hk]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    _ ≤ ENNReal.ofReal k * ENNReal.ofReal (E * s^(1+2*α)) := mul_le_mul_right hm _
    _ = _ := by rw [← ENNReal.ofReal_mul hk]; congr 1; ring

end JSPPenrose.FixedAxisFreezing
