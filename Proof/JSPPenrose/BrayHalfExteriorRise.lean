import JSPPenrose.BrayHalfOuterDatum

/-! A smooth function with zero trace on the cut can be tested in the
spectral inequality by truncating only its small values. -/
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

local instance BrayHalfExteriorRiseMeas : MeasurableSpace M := borel M
local instance BrayHalfExteriorRiseBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}

namespace Capacity
open SmoothPositivePartApproximation

variable {W K L : Set M} {g h : M → ℝ} {a t δ : ℝ}


variable {H O : Set M} {k E : ℝ}

variable {u v : M → ℝ} {m B : ℝ}


omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem outside_open (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g) : IsOpen (outside g) :=
  isOpen_lt continuous_const hg.continuous

omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem outside_closure (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g) :
    closure (outside g) ⊆ {x | 0 ≤ g x} :=
  closure_minimal (fun y hy => (show 0 < g y from hy).le)
    (isClosed_le continuous_const hg.continuous)

open Classical in
def exteriorRise (g u : M → ℝ) (a : ℝ) := (outside g).indicator (rise a ∘ u)

omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem exteriorRise_inside (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g) (hx : p ∈ outside g)
    (u : M → ℝ) (a : ℝ) : exteriorRise g u a =ᶠ[𝓝 p] rise a ∘ u := by
  filter_upwards [(outside_open hg).mem_nhds hx] with x h
  exact indicator_of_mem h _

omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem exteriorRise_support (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g)
    (hu : Continuous u) (hz : ∀ x, g x = 0 → u x = 0) (ha : 0 < a) :
    tsupport (exteriorRise g u a) ⊆ outside g := by
  have hs : support (exteriorRise g u a) ⊆ outside g ∩ {x | a ≤ u x} := by
    intro x hx
    have hm : x ∈ outside g := by
      by_contra hn
      exact hx (indicator_of_notMem hn _)
    refine ⟨hm,show a ≤ u x from le_of_not_gt fun hl => hx ?_⟩
    exact ((exteriorRise_inside hg hm u a).eq_of_nhds).trans (rise_low ha hl.le)
  have hc := closure_mono hs
  intro x hx
  have hm := hc hx
  have h₁ : 0 ≤ g x := outside_closure hg (closure_mono inter_subset_left hm)
  have h₂ : a ≤ u x :=
    closure_minimal inter_subset_right (isClosed_le continuous_const hu) hm
  refine lt_of_le_of_ne h₁ ?_
  intro he
  rw [hz x he.symm] at h₂
  exact ha.not_ge h₂

theorem OuterCut.rise_datum (h : OuterCut D Ω H k g) (hH : IsCompact H)
    (hu : EndValue (outside g) u 1) (hz : ∀ x, g x = 0 → u x = 0)
    (ha : a ∈ Ioo (0:ℝ) (1/2)) :
    Datum Ω (exteriorRise g u a) ∧ Disjoint (tsupport (exteriorRise g u a)) (obstacle D) := by
  have hs := exteriorRise_support h.smooth hu.smooth.continuous hz ha.1
  have ht := hs.trans ((subset_closure.trans (outside_closure h.smooth)).trans h.inside)
  obtain ⟨K,hK,h₁⟩ := hu.tail
  refine ⟨⟨fun x => ?_,ht.trans sdiff_subset,H ∪ K,hH.union hK,fun x hx hn => ?_⟩,
    Set.disjoint_left.mpr fun _ hx => (ht hx).2⟩
  · by_cases hx : x ∈ outside g
    · exact (((rise_smooth a).contMDiff.comp hu.smooth).contMDiffAt (x:=x)).congr_of_eventuallyEq
        (exteriorRise_inside h.smooth hx u a)
    apply (show ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (fun _ : M => (0:ℝ)) x from
      contMDiffAt_const).congr_of_eventuallyEq
    exact notMem_tsupport_iff_eventuallyEq.mp (fun hh => hx (hs hh))
  have hw := h.far (show x ∈ closure Ω \ H from ⟨hx,fun hh => hn (Or.inl hh)⟩)
  rw [(exteriorRise_inside h.smooth hw u a).eq_of_nhds,comp_apply,
    h₁ x hw (fun hh => hn (Or.inr hh)),rise_one ha]

theorem exteriorRise_density (hp : ∀ x, 0 < D.scalarCurvature x)
    (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g)
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ u) (ha : a ∈ Ioo (0:ℝ) (1/2))
    (hx : p ∈ outside g) :
    normalizer a ^ 2 * density D (exteriorRise g u a) p ≤ density D u p := by
  have he := exteriorRise_inside hg hx u a
  have hh := normalizer_pos ha
  have hs : normalizer a * speed D (exteriorRise g u a) p ≤ speed D u p := by
    unfold speed
    rw [D.gradient_eq_of_eventuallyEq he,D.gradient_smooth_scalar_comp (rise_smooth a) hu,
      (rise_deriv a (u p)).deriv,D.tangentNorm_smul,abs_of_nonneg
        (div_nonneg (SmoothPositivePartApproximation.slope_nonneg _ _ _) hh.le),
      ← mul_assoc,mul_div_cancel₀ _ hh.ne']
    exact mul_le_of_le_one_left (D.tangentNorm_nonneg _ _) (slope_le_one _ _ _)
  have hv : normalizer a * exteriorRise g u a p ≤ |u p| := by
    rw [he.eq_of_nhds,comp_apply,rise,mul_div_cancel₀ _ hh.ne']
    exact (approximation_le_positivePart ha.1 _).trans
      (max_le ((sub_le_self _ ha.1.le).trans (le_abs_self _)) (abs_nonneg _))
  have h₁ := pow_le_pow_left₀ (mul_nonneg hh.le (speed_nonneg _ _ _)) hs 2
  have h₂ := pow_le_pow_left₀ (mul_nonneg hh.le (show 0 ≤ exteriorRise g u a p by
    rw [he.eq_of_nhds]; exact rise_nonneg ha _)) hv 2
  rw [sq_abs] at h₂
  unfold density
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (hp p).le]

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

