import JSPPenrose.BrayHalfOuterLevel

/-! A defining function for the positive side, negative on the entire opposite side. -/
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

local instance BrayHalfOuterCutMeas : MeasurableSpace M := borel M
local instance BrayHalfOuterCutBorel : BorelSpace M := ⟨rfl⟩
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


def outside (g : M → ℝ) := {x | 0 < g x}

structure OuterCut (D : SmoothInitialData M) (Ω H : Set M) (k : ℝ) (g : M → ℝ) : Prop where
  smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g
  regular : ∀ x, g x = 0 → mvfderiv (I:=𝓡∂ 3) g x ≠ 0
  wall : {x | g x = 0} ⊆ H
  inside : {x | 0 ≤ g x} ⊆ Ω \ obstacle D
  far : closure Ω \ H ⊆ outside g
  curvature : ∀ x, g x = 0 → D.levelMeanCurvature g x ≤ k
  control : ∀ w : M → ℝ, Continuous w → HasCompactSupport w → tsupport w ⊆ outside g →
    Controlled D (outside g) (fun _ => 1) w

theorem OuterLevel.define [SigmaCompactSpace M] (hf : OuterLevel D Ω H k f)
    (hΩ : IsOpen Ω) (hs : frontier Ω ⊆ obstacle D) :
    ∃ g, OuterCut D Ω H k g := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  let K := closure Ω ∩ {x | 0 ≤ f x}
  have h₁ : obstacle D ⊆ {x | f x < 0} := by
    rw [← hf.cut.inside D]
    exact hf.inside
  have h₂ : K ⊆ Ω \ obstacle D := by
    intro x hx
    have hn : x ∉ obstacle D := fun ht => (show 0 ≤ f x from hx.2).not_gt (h₁ ht)
    refine ⟨?_,hn⟩
    by_contra hu
    exact hn (hs ⟨hx.1,fun hi => hu (interior_subset hi)⟩)
  have hc : IsClosed K := isClosed_closure.inter (isClosed_le continuous_const hf.cut.smooth.continuous)
  have hi : K ⊆ interior Ω := (h₂.trans sdiff_subset).trans hΩ.interior_eq.ge
  obtain ⟨η,hη,hz,hb⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡∂ 3)
    hc hi (n:=(⊤ : ℕ∞))
  let g := fun x => η x * f x - (1 - η x)
  have hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g :=
    (η.contMDiff.mul hf.cut.smooth).sub (contMDiff_const.sub η.contMDiff)
  have he (x : M) (hx : x ∈ K) : g =ᶠ[𝓝 x] f := by
    filter_upwards [hη.filter_mono (nhds_le_nhdsSet hx)] with y hy
    simp only [g,hy,one_mul,sub_self,sub_zero]
  have hn (x : M) (hx : 0 ≤ g x) : x ∈ K := by
    have ho : x ∈ Ω := by
      by_contra hh
      norm_num [g,hz x hh] at hx
    refine ⟨subset_closure ho,?_⟩
    change 0 ≤ f x
    by_contra! ha
    obtain ⟨hl,hu⟩ := hb x
    change 0 ≤ η x * f x - (1 - η x) at hx
    rcases hl.eq_or_lt with h | h
    · rw [← h] at hx; norm_num at hx
    exact (not_lt.mpr hx) (sub_neg.mpr ((mul_neg_of_pos_of_neg h ha).trans_le (sub_nonneg.mpr hu)))
  have hout : outside g = Ω \ SmoothWindow.body f := by
    ext x
    constructor
    · intro hx
      have hk := hn x (le_of_lt hx)
      change 0 < g x at hx
      rw [(he x hk).eq_of_nhds] at hx
      exact ⟨(h₂ hk).1,not_le.mpr hx⟩
    intro hx
    have hpos : 0 < f x := not_le.mp hx.2
    exact hpos.trans_eq ((he x ⟨subset_closure hx.1,hpos.le⟩).eq_of_nhds.symm)
  refine ⟨g,hg,fun x hx => ?_,fun x hx => ?_,fun x hx => h₂ (hn x hx),
    fun x hx => ?_,fun x hx => ?_,?_⟩
  · have hh := he x (hn x hx.ge)
    exact (mvfderiv_eq_of_eventuallyEq hh).trans_ne (hf.cut.regular x (hh.eq_of_nhds.symm.trans hx))
  · change g x = 0 at hx
    exact hf.confined (((he x (hn x hx.ge)).eq_of_nhds.symm.trans hx).le)
  · rw [hout]
    have hw : x ∉ SmoothWindow.body f := fun ha => hx.2 (hf.confined ha)
    exact ⟨interior_subset (by by_contra hu; exact hw (interior_subset (hf.inside (hs ⟨hx.1,hu⟩)))),hw⟩
  · have hh := he x (hn x hx.ge)
    rw [mean_germ D hh (hf.cut.smooth x |>.of_le (by simp))]
    exact hf.curvature x (hh.eq_of_nhds.symm.trans hx)
  rw [hout]
  exact hf.control

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

