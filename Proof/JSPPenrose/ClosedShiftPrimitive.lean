module
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue

/-! Primitives of closed real one-forms in smooth coordinates and across overlapping charts. -/
@[expose] public section
noncomputable section
namespace JSPPenrose.SchwarzschildGraph
open Set Filter
open scoped Topology
variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- A pullback of a closed one-form has symmetric derivative.
The Hessian terms of the coordinate change cancel by symmetry. -/
theorem closed_pullback {ω : E → E →L[ℝ] ℝ} {P : A → E} {a : A}
    (hω : DifferentiableAt ℝ ω (P a))
    (hc : ∀ v w, fderiv ℝ ω (P a) v w = fderiv ℝ ω (P a) w v)
    (hp : ContDiffAt ℝ 2 P a) :
    let β := fun z => (ω (P z)).comp (fderiv ℝ P z)
    DifferentiableAt ℝ β a ∧ ∀ v w, fderiv ℝ β a v w = fderiv ℝ β a w v := by
  intro β
  have hd := hp.differentiableAt (by norm_num)
  have hd₂ := (hp.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  have h := (hω.hasFDerivAt.comp a hd.hasFDerivAt).clm_comp hd₂.hasFDerivAt
  refine ⟨h.differentiableAt,?_⟩
  intro v w
  have hβ : fderiv ℝ β a = _ := h.fderiv
  rw [hβ]
  change ω (P a) (fderiv ℝ (fderiv ℝ P) a v w) +
    fderiv ℝ ω (P a) (fderiv ℝ P a v) (fderiv ℝ P a w) = _
  change _ = ω (P a) (fderiv ℝ (fderiv ℝ P) a w v) +
    fderiv ℝ ω (P a) (fderiv ℝ P a w) (fderiv ℝ P a v)
  rw [hp.isSymmSndFDerivAt (by simp) v w,hc]

/-- Integrate on the convex parameter domain and transport the primitive back
by the actual inverse chart. Only the closedness of the one-form is assumed. -/
theorem primitive_from_convex_chart (ω : E → E →L[ℝ] ℝ) (P : A → E) (Q : E → A)
    (V : Set A) (U O : Set E) (hv : IsOpen V) (hconv : Convex ℝ V) (hu : IsOpen U)
    (hP : ∀ a∈V, ContDiffAt ℝ 2 P a) (hQ : ∀ x∈U, DifferentiableAt ℝ Q x)
    (hpo : MapsTo P V O) (hqv : MapsTo Q U V) (hinv : ∀ x∈U, P (Q x)=x)
    (hω : ∀ x∈O, DifferentiableAt ℝ ω x)
    (hclosed : ∀ x∈O, ∀ v w, fderiv ℝ ω x v w = fderiv ℝ ω x w v) :
    ∃ f : E → ℝ, ∀ x∈U, HasFDerivAt f (ω x) x := by
  let β := fun z => (ω (P z)).comp (fderiv ℝ P z)
  have pulled (a : A) (ha : a∈V) := closed_pullback (hω _ (hpo ha)) (hclosed _ (hpo ha)) (hP a ha)
  obtain ⟨F,hF⟩ := hconv.exists_forall_hasFDerivAt_of_fderiv_symmetric (ω:=β) hv
    (fun a ha => (pulled a ha).1.differentiableWithinAt) (fun a ha => (pulled a ha).2)
  refine ⟨F ∘ Q,?_⟩
  intro x hx
  have hq := (hQ x hx).hasFDerivAt
  have hp := ((hP _ (hqv hx)).differentiableAt (by norm_num)).hasFDerivAt
  have hnear : (P ∘ Q) =ᶠ[𝓝 x] id := by
    filter_upwards [hu.mem_nhds hx] with y hy using hinv y hy
  have hlin := ((hp.comp x hq).congr_of_eventuallyEq hnear.symm).unique (hasFDerivAt_id x)
  have eq : (β (Q x)).comp (fderiv ℝ Q x) = ω x := by
    ext v
    have hv := congrArg (fun L : E →L[ℝ] E => L v) hlin
    change fderiv ℝ P (Q x) (fderiv ℝ Q x v) = v at hv
    change ω (P (Q x)) (fderiv ℝ P (Q x) (fderiv ℝ Q x v)) = ω x v
    rw [hinv x hx,hv]
  exact eq ▸ ((hF _ (hqv hx)).comp x hq)

/-- Two local primitives of the same form glue when the overlap is connected. -/
theorem glue_shift_primitives (ω : E → E →L[ℝ] ℝ) (U V : Set E) (hu : IsOpen U) (hv : IsOpen V)
    (hc : IsPreconnected (U∩V))
    (pU : ∃ f : E → ℝ, ∀ x∈U, HasFDerivAt f (ω x) x)
    (pV : ∃ g : E → ℝ, ∀ x∈V, HasFDerivAt g (ω x) x) :
    ∃ H : E → ℝ, ∀ x∈U∪V, HasFDerivAt H (ω x) x := by
  classical
  obtain ⟨f,hf⟩ := pU
  obtain ⟨g,hg⟩ := pV
  obtain ⟨c,hcst⟩ := (hu.inter hv).exists_eq_add_of_fderiv_eq hc
    (fun x hx => (hf x hx.1).differentiableAt.differentiableWithinAt)
    (fun x hx => (hg x hx.2).differentiableAt.differentiableWithinAt)
    (fun x hx => (hf x hx.1).fderiv.trans (hg x hx.2).fderiv.symm)
  let H := U.piecewise f (fun x => g x+c)
  refine ⟨H,?_⟩
  intro x hx
  rcases hx with h | h
  · apply (hf x h).congr_of_eventuallyEq
    filter_upwards [hu.mem_nhds h] with y hy using piecewise_eq_of_mem U f _ hy
  · apply ((hg x h).add_const c).congr_of_eventuallyEq
    filter_upwards [hv.mem_nhds h] with y hy
    by_cases hyU : y∈U
    · exact (piecewise_eq_of_mem U f _ hyU).trans (hcst ⟨hyU,hy⟩)
    · exact piecewise_eq_of_notMem U f _ hyU

end JSPPenrose.SchwarzschildGraph
