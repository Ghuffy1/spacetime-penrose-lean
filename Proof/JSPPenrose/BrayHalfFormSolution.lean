import JSPPenrose.BrayHalfFormCoercive

/-! Solve the conformal Laplacian equation weakly and use truncation for the sign. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Spectrum
open Filter MeasureTheory Metric Set
open scoped Topology ContDiff NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open InteriorSobolevAlgebra
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Function TopologicalSpace
open scoped Manifold
open ManifoldMixedGraph ManifoldMixedGraph.IntrinsicLocalPDE

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {f g u q s : M → ℝ}

local instance BrayHalfFormSolutionMeas : MeasurableSpace M := borel M
local instance BrayHalfFormSolutionBorel : BorelSpace M := ⟨rfl⟩

open ManifoldMixedGraph.IntrinsicH1 Diffuse Diffuse.Capacity
variable [CompactSpace M]


variable {A : Multiplier D}

def gen (D : SmoothInitialData M) (f : M → ℝ) (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) :
    Gen D := (⟨f,hf,subset_univ _⟩ : smoothGenerators (univ : Set M))

theorem gen_val (D : SmoothInitialData M) (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) :
    (valMap D (gen D f hf) : M → ℝ) =ᵐ[D.volume] f := gen_ae _ _

theorem solution_sign (ha : PotentialMap D A) (hc : IsCoercive (form D A))
    (U : Sob D) (S : Lp ℝ 2 D.volume) (hs : ∀ᵐ x ∂D.volume, S x = 1)
    (he : ∀ T, form D A U T = inner ℝ S (valMap D T)) :
    ∀ᵐ x ∂D.volume, 0 ≤ valMap D U x := by
  let T : Sob D := positivePart D (top_compact M) 0 le_rfl (-U)
  have ht : ∀ᵐ x ∂D.volume, valMap D T x = max (valMap D (-U) x) 0 := by
    filter_upwards [positivePart_value_ae D (top_compact M) 0 le_rfl (-U)] with x hx
    rw [sub_zero] at hx
    exact hx
  have h₁ : form D A (-U) T = form D A T T := by
    rw [form_apply,form_apply,dirForm,dirichletForm_positivePart, L2.inner_def,L2.inner_def]
    congr 1
    apply integral_congr_ae
    filter_upwards [ha (valMap D (-U)),ha (valMap D T),ht] with x hx hy hz
    rw [Real.inner_apply,Real.inner_apply,hx,hy,hz]
    rcases le_total (valMap D (-U) x) 0 with h | h
    · rw [max_eq_right h,mul_zero,mul_zero]
    · rw [max_eq_left h]
  have h₂ : 0 ≤ form D A U T := by
    rw [he,L2.inner_def]
    apply integral_nonneg_of_ae
    filter_upwards [hs,ht] with x hx hy
    rw [Real.inner_apply,hx,hy,one_mul]
    exact le_max_right _ _
  have hzero : T = 0 := by
    rw [map_neg,neg_apply] at h₁
    obtain ⟨β,hβ,hb⟩ := hc
    by_contra hne
    have hn := norm_pos_iff.mpr hne
    have hpos : 0 < β * ‖T‖ * ‖T‖ := by positivity
    exact (not_lt_of_ge (h₁ ▸ neg_nonpos.mpr h₂ : form D A T T ≤ 0)) (hpos.trans_le (hb T))
  rw [hzero,map_zero,map_neg] at ht
  filter_upwards [ht,Lp.coeFn_zero ℝ 2 D.volume,Lp.coeFn_neg (valMap D U)] with x hx hy hz
  rw [hy,hz,Pi.zero_apply,Pi.neg_apply] at hx
  exact neg_nonpos.mp ((le_max_left _ _).trans hx.ge)

theorem Positive.weak (h : Positive D) :
    ∃ U : Sob D, WeakEquation D (top_compact M) (potential D) (fun _ => 1) U ∧
      ∀ᵐ x ∂D.volume, 0 ≤ valMap D U x := by
  obtain ⟨A,ha⟩ := exists_multiplier D
  have hc := h.coercive ha
  let S := valMap D (gen D (fun _ => 1) contMDiff_const)
  have hs : ∀ᵐ x ∂D.volume, S x = 1 := gen_val D contMDiff_const
  let U := ClosedGraphVariational.variationalResolvent (form D A) hc (valMap D) S
  have he : ∀ T, form D A U T = inner ℝ S (valMap D T) :=
    ClosedGraphVariational.variationalResolvent_equation _ hc _ S
  exact ⟨U,⟨A (valMap D U),S,ha _,hs,he⟩,solution_sign ha hc U S hs he⟩

omit [CompactSpace M] in
theorem nonneg_of_ae (D : SmoothInitialData M) (hf : Continuous f)
    (ha : ∀ᵐ x ∂D.volume, 0 ≤ f x) : ∀ x, 0 ≤ f x := by
  let : Measure.IsOpenPosMeasure D.volume := D.volume_isOpenPosMeasure
  have he : (fun x => max (f x) 0) =ᵐ[D.volume] f :=
    ha.mono fun _ hx => max_eq_left hx
  have h := Measure.eq_of_ae_eq he (hf.max continuous_const) hf
  exact fun x => (le_max_right _ _).trans (congrFun h x).le

end JSPPenrose.BrayHalf.Spectrum
