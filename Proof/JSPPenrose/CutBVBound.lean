import JSPPenrose.CutTotal
import JSPPenrose.IntrinsicCoordinateEnergy

/-! A fixed compact coordinate patch transfers the intrinsic total variation estimate to Lebesgue measure. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts
open AMOuter.Minimum
open scoped RealInnerProductSpace
variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {E K : Set X} {f g u v : X → ℝ} {x : X} {t a b ε : ℝ}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

variable {η : X → ℝ}

open SmoothPositivePartApproximation

variable {G H : Set X} {F Q : ℕ → X → ℝ}
    {κ : ℕ → ℝ}


open BrayHalf.Slice
open scoped Matrix.Norms.Elementwise
local notation "V" => SpatialPoint
variable {c : SmoothCoordinateChart X} {B : Set V} {z : V} {χ : V → ℝ}


omit [T2Space X] in
lemma point_bound (D : SmoothInitialData X) (hB : IsCompact B)
    (hne : B.Nonempty) (hs : B ⊆ c.chart.target) :
    ∃ A : ℝ, 0 < A ∧ ∀ f : X → ℝ, C∞ f → ∀ z ∈ B,
      ‖fderiv ℝ (f ∘ c.chart.symm) z‖ ≤
        A * (c.volumeDensity D z * speed D f (c.chart.symm z)) := by
  obtain ⟨a,ha,hg⟩ := c.exists_uniform_coordinate_gradient_square_comparison D B hB hne hs
  obtain ⟨p,hp,hmin⟩ := hB.exists_isMinOn hne ((c.volumeDensity_continuousOn D).mono hs)
  have hpos := c.volumeDensity_pos D (hs hp)
  refine ⟨Real.sqrt a / c.volumeDensity D p,by positivity,?_⟩
  intro f hf z hz
  have hn : 0 ≤ speed D f (c.chart.symm z) := D.tangentNorm_nonneg _ _
  have hi := hg f hf z hz
  have he : ‖_root_.gradient (f ∘ c.chart.symm) z‖ = ‖fderiv ℝ (f ∘ c.chart.symm) z‖ :=
    (InnerProductSpace.toDual ℝ SpatialPoint).symm.norm_map _
  rw [he] at hi
  have hl : ‖fderiv ℝ (f ∘ c.chart.symm) z‖ ≤ Real.sqrt a * speed D f (c.chart.symm z) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt ha.le]
    exact hi
  refine hl.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (by rw [div_mul_eq_mul_div,le_div_iff₀ hpos]
        exact mul_le_mul_of_nonneg_left (hmin hz) (Real.sqrt_nonneg _)) hn

lemma coordinate_bound (D : SmoothInitialData X) (hB : IsCompact B)
    (hne : B.Nonempty) (hs : B ⊆ c.chart.target)
    (hi : c.chart.source ⊆ (𝓡∂ 3).interior X) :
    ∃ A : ℝ, 0 < A ∧ ∀ f : X → ℝ, Admissible f →
      (∫ z in B, ‖fderiv ℝ (f ∘ c.chart.symm) z‖) ≤ A * total D f := by
  let K := c.chart.symm '' B
  have hk : IsCompact K := hB.image_of_continuousOn (c.chart.symm.continuousOn.mono hs)
  have hsub : K ⊆ c.chart.source := image_subset_iff.mpr fun _ hz => c.chart.map_target (hs hz)
  have he : c.chart '' K = B := c.chart.image_symm_image_of_subset_target hs
  obtain ⟨A,hA,hp⟩ := point_bound D hB hne hs
  refine ⟨A,hA,?_⟩
  intro f hf
  have hn (x : X) : 0 ≤ speed D f x := D.tangentNorm_nonneg _ _
  have ht : 0 ≤ total D f := integral_nonneg hn
  have hc : ContinuousOn (fun z => ‖fderiv ℝ (f ∘ c.chart.symm) z‖) B :=
    fun z hz => ((c.scalar_contDiffAt f hf.unit.1 (hs hz)).continuousAt_fderiv
      (by simp)).norm.continuousWithinAt
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA.le ht)).mp
  rw [ENNReal.ofReal_mul hA.le,total,
    ofReal_integral_eq_lintegral_ofReal (int_speed D hf.unit.1 hf.compact)
      (Eventually.of_forall hn),
    ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_compact hB)
      (Eventually.of_forall (fun _ => norm_nonneg _))]
  refine le_trans ?_ (mul_le_mul_right (setLIntegral_le_lintegral K _ ) _)
  rw [volume_chart_lintegral (g:=fun x => ENNReal.ofReal (speed D f x)) D (fun _ hx => hi hx) hk.measurableSet hsub
    (ENNReal.continuous_ofReal.comp (speed_cont D hf.unit.1)),he,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hB.measurableSet ?_
  intro z hz
  rw [← ENNReal.ofReal_mul (c.volumeDensity_nonneg _ _),← ENNReal.ofReal_mul hA.le]
  exact ENNReal.ofReal_le_ofReal (hp f hf.unit.1 z hz)


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
