import JSPPenrose.BrayHalfKinetic
noncomputable section
namespace JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold TopologicalSpace
open scoped ContDiff Manifold Matrix.Norms.Elementwise
open OuterAtlas SheetDouble
open JSPPenrose.BrayHalf JSPPenrose.BrayHalf.Diffuse JSPPenrose.BrayHalf.Diffuse.Capacity
open JSPPenrose.BrayHalf.Transport

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {data : SmoothInitialData M} {U V W O K L : Set M} {p : M}
  {s t : Bool} {f g : M → ℝ}

local instance BrayHalfRayMeas : MeasurableSpace M := borel M
local instance BrayHalfRayBorel : BorelSpace M := ⟨rfl⟩

variable (A : BrayFold data U) {z : A.Double} {u : A.Double → ℝ}

local instance BrayHalfRayDoubleMeas : MeasurableSpace A.Double := borel A.Double
local instance BrayHalfRayDoubleBorel : BorelSpace A.Double := ⟨rfl⟩

variable {B : BrayFold data V} {C : BrayFold data W}
local notation "I₃" => (𝓡∂ 3)

open FixedProfileJet.Exterior
variable {c : SmoothCoordinateChart M} {r R T S a : ℝ} {θ : M → ℝ} {x : SpatialPoint} {i : Fin 3}

variable {A} [T2Space M]


theorem stationary (hf : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ f) (how : IsOpen W)
    (hi : IntegrableOn (fun x => speed data f x ^ 2) W data.volume)
    (hh : kinetic data W f = 0) (hp : p ∈ W) : mvfderiv (I:=I₃) f p = 0 := by
  let : Measure.IsOpenPosMeasure data.volume := data.volume_isOpenPosMeasure
  have h₀ : (fun x => speed data f x ^ 2) =ᵐ[data.volume.restrict W] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp hh
  have he := Measure.eqOn_open_of_ae_eq h₀ how
    (speed_sq_continuous data hf).continuousOn continuousOn_const hp
  exact (data.gradient_eq_zero_iff _ _).mp ((data.tangentNorm_eq_zero_iff _ _).mp
    (sq_eq_zero_iff.mp he))

omit [T2Space M] in
theorem ray_const (hf : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ f) (ht : a < 1)
    (hc : ∀ t ∈ Icc a 1, t • x ∈ c.chart.target)
    (hh : ∀ t ∈ Ioo a 1, mvfderiv (I:=I₃) f (c.chart.symm (t • x)) = 0) :
    f (c.chart.symm x) = f (c.chart.symm (a • x)) := by
  let g := f ∘ c.chart.symm
  let h : ℝ → SpatialPoint := fun t => t • x
  have hd : Continuous h := by unfold h; fun_prop
  have hg : ContinuousOn (g ∘ h) (Icc a 1) := by
    intro t hh'
    have hw : ContinuousAt g (h t) :=
      hf.continuous.continuousAt.comp (c.chart.continuousAt_symm (hc t hh'))
    exact (hw.comp hd.continuousAt).continuousWithinAt
  have he : ∀ t ∈ Ioo a 1, HasDerivAt (g ∘ h) 0 t := by
    intro t hti
    have hc' := hc t (Ioo_subset_Icc_self hti)
    have hm := mvfderiv_comp (t • x) (hf.mdifferentiable (by simp) _)
      (c.chart_differentiable.mdifferentiableAt_symm hc')
    rw [hh _ hti,ContinuousLinearMap.zero_comp,mvfderiv_eq_fderiv] at hm
    have hh' : fderiv ℝ g (h t) = 0 := by
      ext v
      exact DFunLike.congr_fun hm v
    have hf' : DifferentiableAt ℝ g (h t) :=
      (c.scalar_contDiffAt f hf hc').differentiableAt (by simp)
    have hl : HasDerivAt h x t := by
      simpa using (hasDerivAt_id' t).smul_const x
    have hv := hf'.hasFDerivAt.comp_hasDerivAt t hl
    rwa [hh',zero_apply] at hv
  obtain ⟨_,_,hl⟩ := exists_hasDerivAt_eq_slope (g ∘ h) (fun _ => 0) ht hg he
  have hv := sub_eq_zero.mp ((div_eq_zero_iff.mp hl.symm).resolve_right (sub_pos.mpr ht).ne')
  simpa only [g,h,comp_apply,one_smul] using hv

omit [T2Space M] in
theorem inward (he : Tail U c R) (hr : R < r)
    (hp : p ∈ chartOuterTail c r) (hf : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ f)
    (hc : ∀ p ∈ U \ chartOuterTail c r, f p = 0)
    (hh : ∀ t : ℝ, 0 < t → t < 1 → r < ‖t • c.chart p‖ →
      mvfderiv (I:=I₃) f (c.chart.symm (t • c.chart p)) = 0) : f p = 0 := by
  let x := c.chart p
  let a := r / ‖x‖
  have hx : r < ‖x‖ := hp.2
  have h₀ := he.positive.trans hr
  have h₁ := h₀.trans hx
  have ha : a < 1 := (div_lt_one h₁).mpr hx
  have hb : 0 < a := div_pos h₀ h₁
  have hn : ‖a • x‖ = r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hb]
    exact div_mul_cancel₀ _ h₁.ne'
  have hq (t : ℝ) (ht : t ∈ Icc a 1) : t • x ∈ c.chart.target := by
    apply he.target
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hb.trans_le ht.1)]
    exact hr.trans_le ((div_le_iff₀ h₁).mp ht.1)
  have hy := hq a ⟨le_rfl,ha.le⟩
  have hm : c.chart.symm (a • x) ∈ U := by
    apply he.inside
    exact ⟨c.chart.map_target hy,by
      change R < ‖c.chart (c.chart.symm (a • x))‖
      rwa [c.chart.right_inv hy,hn]⟩
  have ht : f (c.chart.symm (a • x)) = 0 := by
    apply hc
    refine ⟨hm,fun h => ?_⟩
    have ht' : r < ‖c.chart (c.chart.symm (a • x))‖ := h.2
    rw [c.chart.right_inv hy,hn] at ht'
    exact lt_irrefl _ ht'
  have hg := ray_const hf ha hq (fun t hti => hh t (hb.trans hti.1) hti.2 (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hb.trans hti.1)]
    exact (div_lt_iff₀ h₁).mp hti.1))
  rwa [ht,show c.chart.symm x = p from c.chart.left_inv hp.1] at hg

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
