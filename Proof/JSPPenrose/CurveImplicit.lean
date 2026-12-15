import JSPPenrose.StaticNoNull

/-! A smooth implicit solution near a translated identity in Banach spaces, with local uniqueness. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.SmoothFlow

variable {P X : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

lemma local_inverse_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} (hf : ContDiff ℝ ∞ f)
    (e : OpenPartialHomeomorph E E) (he : ⇑e = f) {a : E}
    (ha : a ∈ e.source) (hi : (fderiv ℝ f a).IsInvertible) :
    ∀ᶠ y in 𝓝 (f a), y ∈ e.target ∧ ContDiffAt ℝ ∞ e.symm y := by
  subst f
  have hc := e.continuousAt_symm (e.map_source ha)
  have hd : Tendsto (fun y => fderiv ℝ (⇑e) (e.symm y)) (𝓝 (e a)) (𝓝 (fderiv ℝ (⇑e) a)) := by
    have h := ((hf.continuous_fderiv (by simp)).continuousAt.comp hc).tendsto
    simp only [Function.comp_apply, e.left_inv ha] at h
    exact h
  filter_upwards [e.open_target.mem_nhds (e.map_source ha),hd.eventually hi.eventually_nhds]
    with y hy h
  obtain ⟨A,hA⟩ := h
  refine ⟨hy, e.contDiffAt_symm (f₀' := A) hy ?_ (hf.contDiffAt)⟩
  rw [hA]
  exact (hf.differentiable (by simp) _).hasFDerivAt

theorem implicit_smooth {f : P × X → X} {p : P} {x : X}
    (ht : ∀ y, f (p,y) = y-x) (hs : ContDiff ℝ ∞ f) :
    ∃ g : P → X, g p = x ∧
      (∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ g q ∧ f (q,g q) = 0) ∧
      (∀ᶠ z in 𝓝 (p,x), f z = 0 → g z.1 = z.2) := by
  let A := fderiv ℝ f (p,x)
  have hd : HasFDerivAt f A (p,x) := (hs.differentiable (by simp) _).hasFDerivAt
  have hu : HasFDerivAt (fun z : X => (p,z)) (ContinuousLinearMap.inr ℝ P X) x :=
    (hasFDerivAt_const (𝕜:=ℝ) p x).prodMk (hasFDerivAt_id _)
  have he := hd.comp x hu
  rw [show f ∘ (fun z => (p,z)) = (fun z => id z-x) from funext ht] at he
  have hi := he.unique ((hasFDerivAt_id x).sub_const x)
  have hh (v : X) : A (0,v) = v := DFunLike.congr_fun hi v
  let F := fun z : P × X => (z.1,f z)
  let L := (ContinuousLinearMap.fst ℝ P X).prod A
  have hj : L.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨u,v⟩ h
    change (u,A (u,v)) = (0,0) at h
    obtain ⟨rfl,hv⟩ := Prod.mk.inj h
    rw [hh] at hv
    exact Prod.ext rfl hv
  have hr : L.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨u,v⟩
    refine ⟨(u,0)+(0,v-A (u,0)),Prod.ext (by simp [L]) ?_⟩
    change A ((u,0)+(0,v-A (u,0))) = v
    rw [map_add,hh]
    abel
  let B := ContinuousLinearEquiv.ofBijective L hj hr
  have hF : HasFDerivAt F (B : (P × X) →L[ℝ] P × X) (p,x) :=
    hasFDerivAt_fst.prodMk hd
  have hsF : ContDiff ℝ ∞ F := contDiff_fst.prodMk hs
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let e := hsF.contDiffAt.toOpenPartialHomeomorph F hF hn
  have ha : (p,x) ∈ e.source := hsF.contDiffAt.mem_toOpenPartialHomeomorph_source hF hn
  have hb : (fderiv ℝ F (p,x)).IsInvertible := ⟨B,hF.fderiv.symm⟩
  have hv := local_inverse_smooth hsF e rfl ha hb
  have hp : F (p,x) = (p,0) := Prod.ext rfl ((ht _).trans (sub_self _))
  rw [hp] at hv
  let g := fun q : P => (e.symm (q,0)).2
  refine ⟨g, ?_, ?_, ?_⟩
  · change (e.symm (p,0)).2 = _
    rw [← hp]
    exact congrArg Prod.snd (e.left_inv ha)
  · have hc : ContinuousAt (fun q : P => (q,(0:X))) p :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hc.tendsto.eventually hv] with q h
    have hz := e.right_inv h.1
    have hz₁ : (e.symm (q,0)).1 = q := congrArg Prod.fst hz
    have hz₂ : f (e.symm (q,0)) = 0 := congrArg Prod.snd hz
    change f ((e.symm (q,0)).1,(e.symm (q,0)).2) = 0 at hz₂
    rw [hz₁] at hz₂
    exact ⟨contDiffAt_snd.comp q (h.2.comp q (contDiffAt_id.prodMk contDiffAt_const)),hz₂⟩
  · filter_upwards [e.open_source.mem_nhds ha] with z hz
    intro hz'
    have hv : e z = (z.1,0) := Prod.ext rfl hz'
    unfold g
    rw [← hv,e.left_inv hz]

end Robinson.SmoothFlow

end JSPPenrose.FixedProfileJet.ExhaustionData
