import JSPPenrose.BrayHalfOverlay
import JSPPenrose.BrayHalfRegularDomain

/-! Barriers for the variational problem. The upper barrier is written with a
minus sign so that both corrections use subharmonic functions. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {Ω : Set M} {f : M → ℝ}

local instance BrayHalfBracketMeas : MeasurableSpace M := borel M
local instance BrayHalfBracketBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}

namespace Capacity
open SmoothPositivePartApproximation

variable {W K L : Set M} {g h : M → ℝ} {a t δ : ℝ}


structure Lower (D : SmoothInitialData M) (W : Set M) (g : M → ℝ) : Prop where
  smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g
  bound : ∀ x, g x ≤ 1
  outside : ∀ x ∉ W, g x ≤ 0
  sign : ∀ x ∈ W, 0 < g x → 0 ≤ D.laplacian g x

structure Upper (D : SmoothInitialData M) (W : Set M) (h : M → ℝ) : Prop where
  smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ h
  bound : ∀ x ∈ W, h x ≤ 0
  boundary : ∀ x ∈ frontier W, h x = 0
  tail : ∃ K, IsCompact K ∧ ∀ x ∈ W, x ∉ K → h x ≤ -1
  sign : ∀ x ∈ W, -1 < h x → 0 ≤ D.laplacian h x

theorem Lower.correction (hl : Lower D W g) (ho : IsOpen W)
    (hf : Datum W f) (hb : ∀ x, f x ∈ Icc (0:ℝ) 1) (ha : 0 < a) :
    Test W (overlay W a g f) := by
  obtain ⟨K,hK,h₁⟩ := hf.tail
  have hc : IsClosed {x | a ≤ g x} := isClosed_le continuous_const hl.smooth.continuous
  apply overlay_test ho ha hf.smooth hl.smooth (hK.inter_right hc)
  · exact fun x hx => Classical.byContradiction fun hn => ha.not_ge (hx.2.trans (hl.outside _ hn))
  intro x hx he
  refine ⟨?_,show a ≤ g x by linarith only [he,(hb x).1]⟩
  by_contra hn
  rw [h₁ _ (subset_closure hx) hn] at he
  linarith only [ha,he,hl.bound x]

theorem Upper.correction (hu : Upper D W h) (ho : IsOpen W)
    (hf : Datum W f) (hb : ∀ x, f x ∈ Icc (0:ℝ) 1) (ha : 0 < a) :
    Test W (overlay W a h (-f)) := by
  obtain ⟨K,hK,h₁⟩ := hu.tail
  apply overlay_test ho ha hf.smooth.neg hu.smooth (hK.inter_right (isClosed_tsupport f))
    (inter_subset_right.trans hf.inside)
  intro x hx he
  rw [sub_neg_eq_add] at he
  refine ⟨?_,?_⟩
  · by_contra hn
    linarith only [ha,he,h₁ _ hx hn,(hb x).2]
  exact subset_tsupport _ (show x ∈ support f from
    (show 0 < f x by linarith only [ha,he,hu.bound _ hx]).ne')

omit [TopologicalSpace M] [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] [ChartedSpace (EuclideanHalfSpace 3) M] in
theorem overlay_values (hx : p ∈ W) (ha : 0 < a) (g f : M → ℝ) :
    f p ≤ f p + overlay W a g f p ∧ g p - 2*a ≤ f p + overlay W a g f p ∧
      f p + overlay W a g f p ≤ max (f p) (g p) := by
  rw [overlay_inside hx]
  refine ⟨le_add_of_nonneg_right (approximation_nonneg ha _),?_,?_⟩
  · linarith only [positivePart_sub_width_le_approximation (level:=a) ha (g p - f p),
      le_max_left (g p - f p - a) (0:ℝ)]
  rw [← le_sub_iff_add_le']
  exact (approximation_le_positivePart ha _).trans
    (max_le (by linarith only [ha,le_max_right (f p) (g p)])
      (sub_nonneg.mpr (le_max_left _ _)))

omit [T2Space M] in
theorem speed_neg (D : SmoothInitialData M)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (x : M) :
    speed D (-f) x = speed D f x := by
  have h : D.gradient (-f) x = (-1:ℝ) • D.gradient f x := by
    simpa only [zero_add,neg_one_mul,Pi.neg_def] using D.gradient_affine
      (hf.mdifferentiable (by simp) x) 0 (-1)
  rw [speed,speed,h,D.tangentNorm_smul]
  norm_num

theorem energy_neg (D : SmoothInitialData M)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) :
    energy D (-f) = energy D f := by
  unfold energy
  simp_rw [speed_neg D hf]

theorem Lower.improve [SigmaCompactSpace M]
    (hl : Lower D W g) (ho : IsOpen W)
    (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p)
    (hf : Datum W f) (hb : ∀ x, f x ∈ Icc (0:ℝ) 1) (ha : 0 < a) :
    ∃ v, Datum W v ∧ (∀ x, v x ∈ Icc (0:ℝ) 1) ∧ (∀ x ∈ W, g x - 2*a ≤ v x) ∧
      energy D v ≤ energy D f := by
  have hw := hl.correction ho hf hb ha
  refine ⟨_,hf.vary hw 1,fun x => ?_,fun x hx => ?_,
    overlay_energy D hi ho ha hf.smooth (hf.finite ho D) hl.smooth hw
      (fun x hx h => hl.sign x hx ((hb x).1.trans_lt h))⟩
  · rw [advance,one_mul]
    by_cases hx : x ∈ W
    · obtain ⟨h₁,_,h₂⟩ := overlay_values hx ha g f
      exact ⟨(hb x).1.trans h₁,h₂.trans (max_le (hb x).2 (hl.bound x))⟩
    rw [overlay_outside hx,add_zero]
    exact hb x
  rw [advance,one_mul]
  exact (overlay_values hx ha g f).2.1

theorem Upper.improve [SigmaCompactSpace M]
    (hu : Upper D W h) (ho : IsOpen W)
    (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p)
    (hf : Datum W f) (hb : ∀ x, f x ∈ Icc (0:ℝ) 1) (ha : 0 < a)
    (hl : ∀ x ∈ W, g x - 2*a ≤ f x) (horder : ∀ x ∈ W, g x ≤ -h x) :
    ∃ v, Datum W v ∧ (∀ x, v x ∈ Icc (0:ℝ) 1) ∧ (∀ x ∈ W, g x - 2*a ≤ v x) ∧
      (∀ x ∈ W, v x ≤ -h x + 2*a) ∧ energy D v ≤ energy D f := by
  let w := overlay W a h (-f)
  have hw : Test W w := hu.correction ho hf hb ha
  have he (x : M) : advance f (-1) w x = -((-f) x + w x) := by
    simp [advance,add_comm]
  refine ⟨_,hf.vary hw (-1),fun x => ?_,fun x hx => ?_,fun x hx => ?_,?_⟩
  · by_cases hx : x ∈ W
    · obtain ⟨h₁,_,h₂⟩ := overlay_values hx ha h (-f)
      rw [he]
      exact ⟨neg_nonneg.mpr (h₂.trans (max_le (neg_nonpos.mpr (hb x).1) (hu.bound _ hx))),
        (neg_le_neg h₁).trans (by simpa using (hb x).2)⟩
    simp only [advance,w,overlay_outside hx,mul_zero,add_zero]
    exact hb x
  · rw [he,← neg_le_neg_iff,neg_neg]
    refine (overlay_values hx ha h (-f)).2.2.trans (max_le ?_ ?_)
    · exact neg_le_neg (hl _ hx)
    linarith only [ha,horder x hx]
  · rw [he]
    exact (neg_le_neg (overlay_values hx ha h (-f)).2.1).trans_eq (by ring)
  have he' : -(advance f (-1) w) = advance (-f) 1 w := by
    ext x
    rw [Pi.neg_apply,he,neg_neg,advance,one_mul]
  have hfin : FiniteEnergy D (-f) := by
    unfold FiniteEnergy
    simp_rw [speed_neg D hf.smooth]
    exact hf.finite ho D
  rw [← energy_neg D (hf.vary hw (-1)).smooth,he',← energy_neg D hf.smooth]
  exact overlay_energy D hi ho ha hf.smooth.neg hfin hu.smooth hw
    (fun x hx hgt => hu.sign x hx ((neg_le_neg (hb x).2).trans_lt hgt))

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

