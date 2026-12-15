import JSPPenrose.BrayHalfRise
import JSPPenrose.BrayHalfDefect

/-! Uniform square control of the part missing on the positive half. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {Ω : Set M} {f : M → ℝ}

local instance BrayHalfMissingMeas : MeasurableSpace M := borel M
local instance BrayHalfMissingBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}


variable {g : M → ℝ}

omit [T2Space M] in
theorem speed_product (D : SmoothInitialData M) (hf : Transition Ω f) (hg : Transition Ω g)
    (x : M) : speed D (fun z => (1-f z)*g z) x ≤ speed D f x + speed D g x := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨D.metric.toRiemannianMetric⟩
  have hf' := hf.smooth.mdifferentiable (by simp) x
  have hg' := hg.smooth.mdifferentiable (by simp) x
  have ha : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) (fun y => 1-f y) x := mdifferentiableAt_const.sub hf'
  have he : D.gradient (fun z => (1-f z)*g z) x =
      (-g x) • D.gradient f x + (1-f x) • D.gradient g x := by
    unfold SmoothInitialData.gradient
    rw [mvfderiv_fun_mul ha hg',mvfderiv_fun_sub mdifferentiableAt_const hf']
    simp only [mvfderiv_const,zero_sub,map_neg,map_add,map_smul,smul_neg,neg_smul]
    abel
  unfold speed
  rw [he]
  refine (tangent_add_le D _ _).trans ?_
  rw [D.tangentNorm_smul,D.tangentNorm_smul,abs_neg,abs_of_nonneg (hg.bounds x).1,
    abs_of_nonneg (sub_nonneg.mpr (hf.bounds x).2)]
  exact add_le_add (mul_le_of_le_one_left (D.tangentNorm_nonneg _ _) (hg.bounds x).2)
    (mul_le_of_le_one_left (D.tangentNorm_nonneg _ _) (sub_le_self _ (hf.bounds x).1))

theorem speed_integrable (D : SmoothInitialData M) (hf : Transition Ω f) :
    Integrable (speed D f) D.volume := by
  simpa only [one_mul] using integrable_speed D hf (w:=fun _ => 1) continuous_const

theorem speed_product_integral (D : SmoothInitialData M) (hf : Transition Ω f) (hg : Transition Ω g) :
    (∫⁻ x, ENNReal.ofReal (speed D (fun z => (1-f z)*g z) x) ∂D.volume) ≤
      ENNReal.ofReal (cost D (fun _ => 1) f + cost D (fun _ => 1) g) := by
  simp only [cost,one_pow,one_mul]
  rw [← integral_add (speed_integrable D hf) (speed_integrable D hg),
    ofReal_integral_eq_lintegral_ofReal (show Integrable (fun x => speed D f x + speed D g x) D.volume from
      (speed_integrable D hf).add (speed_integrable D hg))
      (Eventually.of_forall (fun _ => add_nonneg (speed_nonneg _ _ _) (speed_nonneg _ _ _)))]
  exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (speed_product D hf hg x)

def MissingBound (D : SmoothInitialData M) (Ω : Set M) (A B : ℝ) : Prop :=
  ∀ f, Transition Ω f → cost D (fun _ => 1) f ≤ A →
    ∃ w : M → ℝ, Integrable w D.volume ∧ (∫ x, w x ∂D.volume) ≤ B ∧
      (∀ x, 0 ≤ w x) ∧ ∀ x ∈ closure Ω, (1-f x)^2 ≤ w x

theorem tail_mass_bound (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (h : ∀ z : SpatialPoint, R < ‖z‖ → Distortion D c 2 z)
    (hg : Transition Ω g) (hs : tsupport g ⊆ chartOuterTail c R) (A : ℝ) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ f, Transition Ω f → cost D (fun _ => 1) f ≤ A →
      (∫⁻ x, ENNReal.ofReal (((1-f x)*g x)^2) ∂D.volume) ≤ B := by
  obtain ⟨B,hB,hb⟩ := euclidean_defect_bound (2*(A + cost D (fun _ => 1) g))
  refine ⟨ENNReal.ofReal 2 * B,ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB,fun f hf hA => ?_⟩
  let w := fun x => (1-f x)*g x
  have hw : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ w :=
    (contMDiff_const.sub hf.smooth).mul hg.smooth
  have hkw : HasCompactSupport w := compact_defect hf (fun x hx =>
    hg.zero x (fun hm => hx (subset_closure hm)))
  have hsw : tsupport w ⊆ chartOuterTail c R := by
    refine Subset.trans (closure_mono ?_) hs
    exact fun x hx h0 => hx (mul_eq_zero_of_right _ h0)
  have hw' : ∀ x, w x ∈ Icc (0:ℝ) 1 := by
    intro x
    exact ⟨mul_nonneg (sub_nonneg.mpr (hf.bounds x).2) (hg.bounds x).1,
      (mul_le_of_le_one_right (sub_nonneg.mpr (hf.bounds x).2) (hg.bounds x).2).trans
        (sub_le_self _ (hf.bounds x).1)⟩
  have hsub : tsupport w ⊆ c.chart.source := fun _ hx => (hsw hx).1
  have hvar := chartLift_variation (by norm_num : (0:ℝ) ≤ 2) hi h hw hkw hsw
  have hl := hb (chartLift c w) ((chartLift_smooth c hw hkw hsub).of_le (by simp))
    (chartLift_compact c hkw hsub) (chartLift_bound c hw') (hvar.trans (by
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
      exact mul_le_mul_right ((speed_product_integral D hf hg).trans
        (ENNReal.ofReal_le_ofReal (add_le_add_left hA _))) _))
  exact (chartLift_mass hi h hw hkw hsw).trans (mul_le_mul_right hl _)

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem extend_square {μ : Measure M} [IsLocallyFiniteMeasure μ] {K : Set M}
    {B : ℝ≥0∞} (hB : B < ⊤) (hg : Transition Ω g)
    (hgK : ∀ x ∈ closure Ω, x ∉ K → g x = 1) (hf : Transition Ω f)
    (hm : (∫⁻ x, ENNReal.ofReal (((1-f x)*g x)^2) ∂μ) ≤ B)
    (hη : Integrable (K.indicator (fun _ => (1:ℝ))) μ)
    (hη' : ∀ x, 0 ≤ (K.indicator (fun _ => (1:ℝ))) x) :
    ∃ w : M → ℝ, Integrable w μ ∧
      (∫ x, w x ∂μ) ≤ (∫ x, (K.indicator (fun _ => (1:ℝ))) x ∂μ) + B.toReal ∧
      (∀ x, 0 ≤ w x) ∧ ∀ x ∈ closure Ω, (1-f x)^2 ≤ w x := by
  let w := fun x => (1-f x)*g x
  have hw : Continuous w :=
    (continuous_const.sub hf.smooth.continuous).mul hg.smooth.continuous
  have hkw : HasCompactSupport w := compact_defect hf (fun x hx =>
    hg.zero x (fun hm => hx (subset_closure hm)))
  have hiw : Integrable (fun x => w x ^ 2) μ := by
    simp_rw [sq]
    exact (hw.mul hw).integrable_of_hasCompactSupport hkw.mul_left
  refine ⟨fun x => (K.indicator (fun _ => (1:ℝ))) x + w x ^ 2,hη.add hiw,?_,fun x => add_nonneg (hη' x) (sq_nonneg _),
    fun x hx => ?_⟩
  · rw [integral_add hη hiw]
    refine add_le_add_right ?_ _
    rw [integral_eq_lintegral_of_nonneg_ae (f:=fun x => w x ^ 2)
      (Eventually.of_forall fun _ => sq_nonneg _) hiw.aestronglyMeasurable]
    exact ENNReal.toReal_mono hB.ne hm
  dsimp only
  by_cases hxK : x ∈ K
  · rw [show (K.indicator (fun _ => (1:ℝ))) x = 1 from indicator_of_mem hxK _]
    exact (pow_le_one₀ (sub_nonneg.mpr (hf.bounds x).2)
      (sub_le_self _ (hf.bounds x).1)).trans (le_add_of_nonneg_right (sq_nonneg _))
  rw [show w x = 1-f x by simp [w,hgK x hx hxK]]
  exact le_add_of_nonneg_left (hη' x)

theorem missing_of_tail (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (h : ∀ z : SpatialPoint, R < ‖z‖ → Distortion D c 2 z)
    (hg : Transition Ω g) (hs : tsupport g ⊆ chartOuterTail c R) (A : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ MissingBound D Ω A B := by
  let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
  obtain ⟨K,hK,hgK⟩ := hg.tail
  let η := K.indicator (fun _ => (1:ℝ))
  have hη : Integrable η D.volume :=
    (integrable_indicator_iff hK.isClosed.measurableSet).mpr
      (integrableOn_const hK.measure_lt_top.ne)
  have hη' : ∀ x, 0 ≤ η x := fun _ => indicator_nonneg (fun _ _ => zero_le_one) _
  obtain ⟨B,hB,hb⟩ := tail_mass_bound hi h hg hs A
  refine ⟨(∫ x, η x ∂D.volume) + B.toReal,
    add_nonneg (integral_nonneg hη') ENNReal.toReal_nonneg,fun f hf hA => ?_⟩
  exact extend_square hB hg hgK hf (hb f hf hA) hη hη'

theorem missing (h : EndOfHalf Ω c) (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (hq : 0 < q) (hg : TensorDecay 2 q (fun y => c.metricInCoordinates D y - 1)) (A : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ MissingBound D Ω A B := by
  obtain ⟨R,hR,hd,ho,hout⟩ := distortion_tail h hq hg (by norm_num : (1:ℝ) < 2)
  have hr : R < R+1 := lt_add_one _
  exact missing_of_tail hi hd (radialTest_transition h ho hout hR hr zero_lt_one)
    (radialTest_support hr zero_lt_one hout) A
end Diffuse

end JSPPenrose.BrayHalf

