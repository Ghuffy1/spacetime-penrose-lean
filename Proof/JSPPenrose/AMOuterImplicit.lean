import JSPPenrose.AMOuterDerivatives
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Operator.Banach

/-! Local smooth implicit scalar graph at a regular point. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

theorem implicit_scalar {f : SpatialPoint × ℝ → ℝ} {b : ℝ}
    (hs : ∀ᶠ z in 𝓝 ((0 : SpatialPoint), (0 : ℝ)), ContDiffAt ℝ ∞ f z)
    (hz : f (0,0) = 0) (hb : HasDerivAt (fun t => f (0,t)) b 0) (h0 : b ≠ 0) :
    ∃ g : Field, g 0 = 0 ∧ Germ g 0 ∧ ∀ᶠ z in 𝓝 0, f (z,g z) = 0 := by
  let A := fderiv ℝ f (0,0)
  have hd : HasFDerivAt f A (0,0) := (hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hu : HasFDerivAt (fun z : ℝ => ((0:SpatialPoint),z))
      (ContinuousLinearMap.inr ℝ SpatialPoint ℝ) 0 :=
    (hasFDerivAt_const (𝕜:=ℝ) (0:SpatialPoint) 0).prodMk (hasFDerivAt_id _)
  have hh (v : ℝ) : A (0,v) = v * b := by
    have he := (hd.comp 0 hu).unique hb.hasFDerivAt
    simpa [ContinuousLinearMap.smulRight_apply] using DFunLike.congr_fun he v
  let F := fun z : SpatialPoint × ℝ => (z.1,f z)
  let L := (ContinuousLinearMap.fst ℝ SpatialPoint ℝ).prod A
  have hj : L.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨u,v⟩ h
    change (u,A (u,v)) = (0,0) at h
    obtain ⟨rfl,hv⟩ := Prod.mk.inj h
    rw [hh] at hv
    exact Prod.ext rfl ((mul_eq_zero.mp hv).resolve_right h0)
  have hr : L.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨u,v⟩
    refine ⟨(u,0)+(0,(v-A (u,0))/b),Prod.ext (by simp [L]) ?_⟩
    change A ((u,0)+(0,(v-A (u,0))/b)) = v
    rw [map_add,hh,div_mul_cancel₀ _ h0]
    abel
  let B := ContinuousLinearEquiv.ofBijective L hj hr
  have hF : HasFDerivAt F (B : (SpatialPoint × ℝ) →L[ℝ] SpatialPoint × ℝ) (0,0) :=
    hasFDerivAt_fst.prodMk hd
  have hsF : ContDiffAt ℝ ∞ F (0,0) := contDiffAt_fst.prodMk hs.self_of_nhds
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let e := hsF.toOpenPartialHomeomorph F hF hn
  have ha : ((0:SpatialPoint), (0:ℝ)) ∈ e.source :=
    hsF.mem_toOpenPartialHomeomorph_source hF hn
  have hi : (fderiv ℝ F (0,0)).IsInvertible := ⟨B,hF.fderiv.symm⟩
  have he : e (0,0) = (0,0) := Prod.ext rfl hz
  have hp : (0,0) ∈ e.target := he ▸ e.map_source ha
  have hq : e.symm (0,0) = (0,0) := by rw [← he,e.left_inv ha,he]
  have hc := e.continuousAt_symm hp
  have hder : Tendsto (fun z => fderiv ℝ F (e.symm z)) (𝓝 (0,0)) (𝓝 (fderiv ℝ F (0,0))) := by
    have hx : ContinuousAt (fderiv ℝ F) (e.symm (0,0)) := by
      rw [hq]; exact (hsF.fderiv_right (m:=∞) (by simp)).continuousAt
    have h := (hx.comp hc).tendsto
    simp only [Function.comp_apply,hq] at h
    exact h
  have hev : ∀ᶠ z in 𝓝 (0,0), z ∈ e.target ∧ ContDiffAt ℝ ∞ e.symm z := by
    have ht : ∀ᶠ z in 𝓝 (0,0), ContDiffAt ℝ ∞ f (e.symm z) :=
      hc.eventually (by rw [hq]; exact hs)
    filter_upwards [e.open_target.mem_nhds hp,hder.eventually hi.eventually_nhds,ht] with z hz h k
    obtain ⟨D,hD⟩ := h
    have hk : ContDiffAt ℝ ∞ F (e.symm z) := contDiffAt_fst.prodMk k
    refine ⟨hz,e.contDiffAt_symm (f₀':=D) hz ?_ hk⟩
    rw [hD]
    exact (hk.differentiableAt (by simp)).hasFDerivAt
  let g := fun q : SpatialPoint => (e.symm (q,0)).2
  have hm : ContinuousAt (fun q : SpatialPoint => (q,(0:ℝ))) 0 :=
    continuousAt_id.prodMk continuousAt_const
  have ht := hm.tendsto.eventually hev
  refine ⟨g,congrArg Prod.snd hq,?_,?_⟩
  · filter_upwards [ht] with q h
    exact contDiffAt_snd.comp q (h.2.comp q (contDiffAt_id.prodMk contDiffAt_const))
  · filter_upwards [ht] with q h
    have heq := e.right_inv h.1
    have he₁ : (e.symm (q,0)).1 = q := congrArg Prod.fst heq
    have he₂ : f ((e.symm (q,0)).1,(e.symm (q,0)).2) = 0 := congrArg Prod.snd heq
    rw [he₁] at he₂
    exact he₂

end JSPPenrose.AMOuter.Curvature
