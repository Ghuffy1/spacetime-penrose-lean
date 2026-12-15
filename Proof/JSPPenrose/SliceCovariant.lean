import JSPPenrose.SliceConnection

/-! Covariant differentiation of sums and scalar multiples in the moving frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

local notation "V" => World
local notation "∂ᵥ" => spacePart

variable {F : SliceFrame} {x : E}

theorem SliceBasis.separate (h : SliceBasis F x) {v w : V}
    (e : ∀ u, lor v u = lor w u) : v = w := by
  have he : F.coordinates x v = F.coordinates x w := by
    ext i
    · exact congrArg Neg.neg (e _)
    · change F.component x v i = F.component x w i
      simp only [SliceFrame.component,e]
  exact (h.recover v).symm.trans ((congrArg (F.assemble x) he).trans (h.recover w))

theorem SliceCompatible.spin_linear (h : SliceCompatible F x) (i : I) :
    ∃ L : V →ₗ[ℝ] V, ∀ u, F.spin i x u = L u := by
  have ha (v w : V) : F.spin i x (v+w) = F.spin i x v + F.spin i x w := by
    apply h.toSliceBasis.separate
    intro u
    have he := h.skew i (v+w) u
    rw [lor_add] at he
    rw [lor_add]
    linarith only [he,h.skew i v u,h.skew i w u]
  have hs (c : ℝ) (v : V) : F.spin i x (c • v) = c • F.spin i x v := by
    apply h.toSliceBasis.separate
    intro u
    have he := h.skew i (c • v) u
    rw [lor_smul] at he
    rw [lor_smul]
    linear_combination he - c * h.skew i v u
  exact ⟨⟨⟨F.spin i x,ha⟩,hs⟩,fun _ => rfl⟩

variable {X Y : E → V} {f : E → ℝ}

theorem cov_agree (F : SliceFrame) (h : X =ᶠ[𝓝 x] Y) (i : I) :
    F.cov i X x = F.cov i Y x := by
  rw [SliceFrame.cov,SliceFrame.cov,spacePart,spacePart,h.eq_of_nhds,h.fderiv_eq]

theorem SliceCompatible.cov_add (h : SliceCompatible F x)
    (hx : DifferentiableAt ℝ X x) (hy : DifferentiableAt ℝ Y x) (i : I) :
    F.cov i (fun z => X z + Y z) x = F.cov i X x + F.cov i Y x := by
  obtain ⟨L,he⟩ := h.spin_linear i
  simp only [SliceFrame.cov,spacePart,fderiv_fun_add hx hy,he,map_add,
    add_apply]
  abel

theorem SliceCompatible.cov_smul (h : SliceCompatible F x)
    (hf : DifferentiableAt ℝ f x) (hx : DifferentiableAt ℝ X x) (i : I) :
    F.cov i (fun z => f z • X z) x =
      ∂ₑ i f x • X x + f x • F.cov i X x := by
  obtain ⟨L,he⟩ := h.spin_linear i
  simp only [SliceFrame.cov,spacePart,partialDerivative,fderiv_fun_smul hf hx,he,map_smul,
    add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,smul_add]
  abel

theorem SliceCompatible.cov_sum (h : SliceCompatible F x)
    {U : I → E → V} (hu : ∀ j, DifferentiableAt ℝ (U j) x) (i : I) :
    F.cov i (fun z => ∑ j, U j z) x = ∑ j, F.cov i (U j) x := by
  obtain ⟨L,he⟩ := h.spin_linear i
  simp only [SliceFrame.cov,spacePart,fderiv_fun_sum (A := U) (fun j _ => hu j),he,map_sum,
    sum_apply,Finset.sum_add_distrib]

end JSPPenrose.RestCorrection
