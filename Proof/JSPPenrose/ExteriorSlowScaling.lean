import JSPPenrose.ExteriorSlowJet

/-! Radially scaled first jets. The value and each spatial derivative are measured independently of the center parameter. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian Bornology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {d : SpatialPoint → ℝ} {p q : ℝ}
variable {f : SpatialPoint → E} {g : SpatialPoint → F}
  {a : E} {b : F}

def SlowRate (d : SpatialPoint → ℝ) (p : ℝ) (f : SpatialPoint → E) : Prop :=
  SlowJet d (fun x y => ‖x‖^p • f y) 0

theorem SlowRate.jet (h : SlowRate d p f) :
    SlowJet d (fun x y => ‖x‖^p • f y) 0 := h

theorem SlowRate.value (h : SlowRate d p f) : EndSmall p f := h.jet.value

theorem SlowRate.of_slope
    (hv : EndSmall p f) (hd : ∀ᶠ x in cocompact SpatialPoint, DifferentiableAt ℝ f x)
    (hs : ∀ i, EndSmall p (fun x => d x • fderiv ℝ f x (spatialDirection i))) : SlowRate d p f := by
  refine ⟨hv,hd.mono fun x hx => hx.const_smul _,?_⟩
  intro i
  apply (show Tendsto _ _ _ from hs i).congr'
  filter_upwards [hd] with x hx
  rw [fderiv_fun_const_smul hx (‖x‖^p),smul_apply,smul_comm]

theorem SlowRate.slope (h : SlowRate d p f)
    (hd : ∀ᶠ x in cocompact SpatialPoint, DifferentiableAt ℝ f x) (i : SpatialIndex) :
    EndSmall p (fun x => d x • fderiv ℝ f x (spatialDirection i)) := by
  apply (h.jet.slope i).congr'
  filter_upwards [hd] with x hx
  rw [fderiv_fun_const_smul hx (‖x‖^p),smul_apply,smul_comm]

theorem far_nhds {P : SpatialPoint → Prop}
    (h : ∀ᶠ x in cocompact SpatialPoint, P x) :
    ∀ᶠ x in cocompact SpatialPoint, ∀ᶠ y in 𝓝 x, P y := by
  obtain ⟨K,hK,hs⟩ := mem_cocompact.mp h
  filter_upwards [hK.compl_mem_cocompact] with x hx
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy using hs hy

theorem SlowRate.congr {u : SpatialPoint → E} (h : SlowRate d p f)
    (he : f =ᶠ[cocompact SpatialPoint] u) : SlowRate d p u := by
  apply h.jet.congr
  filter_upwards [far_nhds he] with x hx
  exact hx.mono fun _ hy => congrArg (‖x‖^p • ·) hy

theorem SlowRate.zero_rate : SlowRate d 0 f ↔ SlowJet d (fun _ => f) 0 := by
  simp only [SlowRate,Real.rpow_zero,one_smul]

theorem SlowRate.prod (h : SlowRate d p f) (k : SlowRate d p g) :
    SlowRate d p (fun x => (f x,g x)) := h.jet.prod k.jet

theorem SlowRate.map (h : SlowRate d p f) (T : E →L[ℝ] F) :
    SlowRate d p (fun x => T (f x)) := by
  have k := h.jet.map (T.contDiff (n:=1)).contDiffAt
  rw [map_zero] at k
  simpa only [SlowRate,map_smul] using k

theorem SlowRate.chain (h : SlowJet d (fun _ => f) a)
    (hd : ∀ᶠ x in cocompact SpatialPoint, DifferentiableAt ℝ f x)
    {i : SpatialIndex} (k : SlowRate d p (fun x => fderiv ℝ f x (spatialDirection i)))
    {T : E → F} (ht : ContDiffAt ℝ 2 T a) :
    SlowRate d p (fun x => fderiv ℝ (T ∘ f) x (spatialDirection i)) := by
  have hh := h.map (ht.fderiv_right (m:=1) (by norm_num))
  have hc : ContDiff ℝ 1 (fun z : (E →L[ℝ] F) × E => z.1 z.2) :=
    contDiff_fst.clm_apply contDiff_snd
  have l := (hh.prod k.jet).map hc.contDiffAt
  change SlowJet d (fun x y => fderiv ℝ T (f y) (‖x‖^p • fderiv ℝ f y (spatialDirection i)))
    (fderiv ℝ T a 0) at l
  rw [map_zero] at l
  simp only [map_smul] at l
  refine SlowRate.congr (f:=fun y => fderiv ℝ T (f y) (fderiv ℝ f y (spatialDirection i))) l ?_
  filter_upwards [hd,h.value.eventually (ht.eventually (by norm_num))] with x hx htx
  rw [fderiv_comp x (htx.differentiableAt (by norm_num)) hx,ContinuousLinearMap.comp_apply]

end JSPPenrose.FixedProfileJet.Exterior
