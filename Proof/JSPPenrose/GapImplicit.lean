import JSPPenrose.GapClearance

/-! Uniform bounded solvability on a compact set of parameters at a translated identity equation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


namespace SupportGap
variable {P X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

theorem near_identity {f : P × X → X} {p : P} {x : X} (ht : ∀ y, f (p,y) = y-x)
    (hs : ContDiffAt ℝ 1 f (p,x)) :
    ∀ᶠ q in 𝓝 p, ∃ y, ‖y‖ ≤ ‖x‖+1 ∧ f (q,y) = 0 := by
  let A := fderiv ℝ f (p,x)
  have hd : HasFDerivAt f A (p,x) := (hs.differentiableAt one_ne_zero).hasFDerivAt
  have hu : HasFDerivAt (fun z : X => (p,z)) (ContinuousLinearMap.inr ℝ P X) x :=
    (hasFDerivAt_const (𝕜:=ℝ) p x).prodMk (hasFDerivAt_id _)
  have he := hd.comp x hu
  rw [show f ∘ (fun z => (p,z)) = (fun z => id z-x) from funext ht] at he
  have hi := he.unique ((hasFDerivAt_id x).sub_const x)
  have hh (v : X) : A (0,v) = v := DFunLike.congr_fun hi v
  let F := fun z : P × X => (z.1,f z)
  have hF := (hasStrictFDerivAt_fst.prodMk (hs.hasStrictFDerivAt hd one_ne_zero))
  have hm : Filter.map F (𝓝 (p,x)) = 𝓝 (F (p,x)) := by
    apply hF.map_nhds_eq_of_surj
    rw [LinearMap.range_eq_top]
    rintro ⟨u,v⟩
    refine ⟨(u,0)+(0,v-A (u,0)),Prod.ext (by simp) ?_⟩
    change A ((u,0)+(0,v-A (u,0))) = v
    rw [map_add,hh]
    abel
  have hb : {z : P × X | ‖z.2‖ ≤ ‖x‖+1} ∈ 𝓝 (p,x) :=
    ((show Tendsto (fun z : P × X => ‖z.2‖) (𝓝 (p,x)) (𝓝 ‖x‖) from
      continuous_snd.norm.continuousAt).eventually_lt_const (lt_add_one ‖x‖)).mono
      (fun _ h => h.le)
  have hy := image_mem_map (m:=F) hb
  rw [hm,show F (p,x) = (p,0) from Prod.ext rfl ((ht x).trans (sub_self x))] at hy
  have hq : ContinuousAt (fun q : P => (q,(0:X))) p :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [hq.preimage_mem_nhds hy] with q h
  obtain ⟨⟨r,y⟩,hv,hh'⟩ := h
  obtain ⟨rfl,hz⟩ := Prod.mk.inj hh'
  exact ⟨y,hv,hz⟩


theorem uniform_solve {K : Set P} (hK : IsCompact K)
    (f : (P × ℝ) × X → X)
    (h : ∀ p ∈ K, ∃ x, (∀ y, f ((p,0),y) = y-x) ∧ ContDiffAt ℝ 1 f ((p,0),x)) :
    ∃ C > (0:ℝ), ∃ d > (0:ℝ), ∀ p ∈ K, ∀ t : ℝ, |t| ≤ d →
      ∃ y, ‖y‖ ≤ C ∧ f ((p,t),y) = 0 := by
  let U := fun C : ℝ => interior {q | ∃ y, ‖y‖ ≤ C ∧ f (q,y) = 0}
  have hU : Monotone U := by
    intro a b hab
    apply interior_mono
    rintro q ⟨x,hx,he⟩
    exact ⟨x,hx.trans hab,he⟩
  have hh : K ×ˢ ({0}:Set ℝ) ⊆ ⋃ C, U C := by
    rintro ⟨p,t⟩ ⟨hp,ht⟩
    have ht' : t = 0 := ht
    subst t
    obtain ⟨x,hx,hd⟩ := h p hp
    exact mem_iUnion.mpr ⟨‖x‖+1,mem_interior_iff_mem_nhds.mpr (near_identity hx hd)⟩
  obtain ⟨C,hc⟩ := (hK.prod isCompact_singleton).elim_directed_cover U
    (fun _ => isOpen_interior) hh hU.directed_le
  obtain ⟨V,W,_,hw,hv,hz,hu⟩ := generalized_tube_lemma hK isCompact_singleton isOpen_interior hc
  obtain ⟨d,hd,hd'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hw.mem_nhds (hz (mem_singleton _)))
  refine ⟨max C 1,zero_lt_one.trans_le (le_max_right _ _),d,hd,?_⟩
  intro p hp t ht
  have ht' : t ∈ W := hd' (mem_closedBall.mpr (by rwa [dist_zero_right,Real.norm_eq_abs]))
  obtain ⟨y,hy,he⟩ := interior_subset (hu (show (p,t) ∈ V ×ˢ W from ⟨hv hp,ht'⟩))
  exact ⟨y,hy.trans (le_max_left _ _),he⟩

end SupportGap


end JSPPenrose.FixedProfileJet.ExhaustionData
