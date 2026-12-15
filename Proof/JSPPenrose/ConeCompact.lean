import JSPPenrose.ConeLocal

/-! Uniform dilation time on a compact subset by local uniqueness of integral curves. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.SmoothFlow

universe u
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]


open SmoothInitialData FiberBundle
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable (c : SmoothCoordinateChart M) (g : SmoothInitialData M)
  {V : SpatialVectorField M} {y : SpatialPoint} {p : M}

namespace Cone
variable (D : Cone M) {δ t : ℝ}

def reaches (t : ℝ) (x y : M) : Prop :=
  ∃ (γ : ℝ → M) (d : ℝ), |t| < d ∧ Walk D.V x d γ ∧ γ t = y

open Classical in
def advance (t : ℝ) (x : M) : M :=
  if h : ∃ y, D.reaches t x y then h.choose else x

variable [T2Space M]

lemma advance_eq {x : M} {γ : ℝ → M} (ht : |t| < δ) (h : Walk D.V x δ γ) :
    D.advance t x = γ t := by
  have hn : ∃ y, D.reaches t x y := ⟨γ t,γ,δ,ht,h,rfl⟩
  unfold advance
  split
  next hc =>
    obtain ⟨η,d,h₁,h₂,he⟩ := hc.choose_spec
    exact he.symm.trans (walk_agree D.inside D.reg h₂ h h₁ ht)
  next hc => exact False.elim (hc hn)

def Good (t : ℝ) (x : M) : Prop :=
  D.Scales (D.advance t) t x ∧ D.reaches t x (D.advance t x)

lemma collide {x y : M} (hx : D.Good t x) (hy : D.Good t y)
    (he : D.advance t x = D.advance t y) : x = y := by
  obtain ⟨γ,d,ht,h₁,hγ⟩ := hx.2
  obtain ⟨η,d',ht',h₂,hη⟩ := hy.2
  have h₀ := lt_min ht ht'
  have hb := (abs_nonneg t).trans_lt h₀
  have hu : (0:ℝ) ∈ Ioo (-(min d d')) (min d d') := ⟨neg_neg_of_pos hb,hb⟩
  have h := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff (abs_lt.mp h₀)
    (fun _ _ => D.inside _) ((show ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => TotalSpace.mk' SpatialPoint x (D.V x)) from D.reg).of_le (by simp))
    (h₁.2.mono (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)))
    (h₂.2.mono (Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)))
    (hγ.trans (he.trans hη.symm)) hu
  exact h₁.1.symm.trans (h.trans h₂.1)

lemma advance_near (p : M) :
    ∀ᶠ z : M × ℝ in 𝓝 (p,(0:ℝ)), D.Good z.2 z.1 := by
  obtain ⟨d,hd,F,hf⟩ := D.short p
  have ht : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), |t| < d :=
    continuous_abs.continuousAt.eventually (gt_mem_nhds (by simpa using hd))
  filter_upwards [continuous_fst.continuousAt.tendsto.eventually hf.eventually_nhds,
    continuous_snd.continuousAt.tendsto.eventually ht] with z hu hv
  refine ⟨?_,⟨_,d,hv,hu.self_of_nhds.1,(D.advance_eq hv hu.self_of_nhds.1).symm⟩⟩
  apply D.congr (hu.self_of_nhds.2 _ hv)
  filter_upwards [hu] with x hx
  exact D.advance_eq hv hx.1

theorem uniform {K : Set M} (hK : IsCompact K) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ K, ∀ t, |t| ≤ d → D.Good t x := by
  let S : Set (M × ℝ) := {z | D.Good z.2 z.1}
  have hc : K ×ˢ ({0}:Set ℝ) ⊆ interior S := by
    rintro ⟨x,t⟩ ⟨_,ht⟩
    have ht' : t = 0 := ht
    subst t
    exact mem_interior_iff_mem_nhds.mpr (D.advance_near x)
  obtain ⟨V,W,_,hw,hv,hz,hu⟩ := generalized_tube_lemma hK isCompact_singleton isOpen_interior hc
  obtain ⟨d,hd,hd'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hw.mem_nhds (hz (mem_singleton _)))
  refine ⟨d,hd,fun x hx t ht => ?_⟩
  have ht' : t ∈ W := hd' (mem_closedBall.mpr (by rwa [dist_zero_right,Real.norm_eq_abs]))
  exact interior_subset (hu (show (x,t) ∈ V ×ˢ W from ⟨hv hx,ht'⟩))

end Cone
end Robinson.SmoothFlow

end JSPPenrose.FixedProfileJet.ExhaustionData
