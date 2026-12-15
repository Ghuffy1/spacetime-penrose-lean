module

public import JSPPenrose.LocalSmoothInverse
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
A jointly smooth scalar implicit height on an open neighborhood. A local
inverse of the residual graph supplies local uniqueness, exact residual
values and an explicit first derivative.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Set
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private def scalarGraphLinearEquiv (horizontal : E →L[ℝ] ℝ)
    (vertical : ℝ) (hnonzero : vertical ≠ 0) : (E × ℝ) ≃L[ℝ] (E × ℝ) where
  toFun := fun pair => (pair.1, horizontal pair.1 + vertical * pair.2)
  invFun := fun pair => (pair.1, (pair.2 - horizontal pair.1) / vertical)
  left_inv := by
    intro pair
    apply Prod.ext
    · rfl
    · dsimp only
      field_simp [hnonzero] <;> ring
  right_inv := by
    intro pair
    apply Prod.ext
    · rfl
    · dsimp only
      field_simp [hnonzero] <;> ring
  map_add' := by
    intro first second
    apply Prod.ext
    · rfl
    · simp only [Prod.fst_add, Prod.snd_add, map_add]
      ring
  map_smul' := by
    intro scalar pair
    apply Prod.ext
    · rfl
    · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, RingHom.id_apply]
      ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem exists_smooth_implicit_height (residual : E × ℝ → ℝ)
    (domain : Set (E × ℝ)) (hopen : IsOpen domain)
    (hsmooth : ContDiffOn ℝ ∞ residual domain)
    (base : E × ℝ) (hbase : base ∈ domain)
    (hvertical : fderiv ℝ residual base (0, 1) ≠ 0) :
    ∃ height : E → ℝ, ∃ horizontal : Set E, ∃ neighborhood : Set (E × ℝ),
      IsOpen horizontal ∧ base.1 ∈ horizontal ∧
      IsOpen neighborhood ∧ base ∈ neighborhood ∧ neighborhood ⊆ domain ∧
      ContDiffOn ℝ ∞ height horizontal ∧ height base.1 = base.2 ∧
      (∀ point ∈ horizontal, (point, height point) ∈ neighborhood ∧
        residual (point, height point) = residual base) ∧
      (∀ point value, (point, value) ∈ neighborhood → residual (point, value) = residual base →
        height point = value) ∧
      HasFDerivAt height
        (-(fderiv ℝ residual base (0, 1))⁻¹ •
          (fderiv ℝ residual base).comp (ContinuousLinearMap.inl ℝ E ℝ)) base.1 := by
  let derivative := fderiv ℝ residual base
  let horizontalDerivative := derivative.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let verticalDerivative := derivative (0, 1)
  let linear := scalarGraphLinearEquiv horizontalDerivative verticalDerivative hvertical
  let graphMap : E × ℝ → E × ℝ := fun pair => (pair.1, residual pair)
  have hbaseSmooth := (hsmooth base hbase).contDiffAt (hopen.mem_nhds hbase)
  have hderivative : HasFDerivAt graphMap (linear : (E × ℝ) →L[ℝ] (E × ℝ)) base := by
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := base)).prodMk
      (hbaseSmooth.differentiableAt (by simp)).hasFDerivAt
    have hlinear : (linear : (E × ℝ) →L[ℝ] (E × ℝ)) =
        (ContinuousLinearMap.fst ℝ E ℝ).prod derivative := by
      apply ContinuousLinearMap.ext
      intro pair
      apply Prod.ext
      · rfl
      · have hsplit : pair = (pair.1, 0) + pair.2 • ((0 : E), (1 : ℝ)) := by
          apply Prod.ext <;> simp
        change horizontalDerivative pair.1 + verticalDerivative * pair.2 = derivative pair
        conv_rhs => rw [hsplit, map_add, map_smul]
        change derivative (pair.1, 0) + verticalDerivative * pair.2 =
          derivative (pair.1, 0) + pair.2 * verticalDerivative
        ring
    exact h.congr_fderiv hlinear.symm
  have hgraphSmooth : ContDiffOn ℝ ∞ graphMap domain :=
    contDiffOn_fst.prodMk hsmooth
  obtain ⟨chart, hchartBase, hchartDomain, hchartFormula, hchartSmooth, hinverseSmooth⟩ :=
    exists_smooth_local_inverse hopen hgraphSmooth hbase linear hderivative
  have hbaseImage : chart base = (base.1, residual base) := by
    rw [hchartFormula]
  have hbaseTarget : (base.1, residual base) ∈ chart.target := by
    rw [← hbaseImage]
    exact chart.map_source hchartBase
  have hbaseInverse : chart.symm (base.1, residual base) = base := by
    rw [← hbaseImage, chart.left_inv hchartBase]
  let embedding : E → E × ℝ := fun point => (point, residual base)
  let horizontal : Set E := embedding ⁻¹' chart.target
  let height : E → ℝ := fun point => (chart.symm (embedding point)).2
  have hhorizontalOpen : IsOpen horizontal :=
    chart.open_target.preimage (continuous_id.prodMk continuous_const)
  have hhorizontalBase : base.1 ∈ horizontal := hbaseTarget
  have hheightSmooth : ContDiffOn ℝ ∞ height horizontal := by
    exact (hinverseSmooth.comp
      (contDiffOn_id.prodMk contDiffOn_const) (fun _ hpoint => hpoint)).snd
  have hgraph {point : E} (hpoint : point ∈ horizontal) :
      (point, height point) = chart.symm (embedding point) := by
    have hright := chart.right_inv hpoint
    rw [hchartFormula] at hright
    have hfirst := congrArg Prod.fst hright
    apply Prod.ext
    · exact hfirst.symm
    · rfl
  have hchartDerivative : HasFDerivAt chart (linear : (E × ℝ) →L[ℝ] (E × ℝ))
      (chart.symm (base.1, residual base)) := by
    rw [hbaseInverse, hchartFormula]
    exact hderivative
  have hinverseDerivative := chart.hasFDerivAt_symm hbaseTarget hchartDerivative
  have hembedding : HasFDerivAt embedding
      ((ContinuousLinearMap.id ℝ E).prod 0) base.1 :=
    (hasFDerivAt_id (𝕜 := ℝ) base.1).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) (residual base) base.1)
  have hheightDerivative := (hinverseDerivative.comp base.1 hembedding).snd
  refine ⟨height, horizontal, chart.source, hhorizontalOpen, hhorizontalBase,
    chart.open_source, hchartBase, hchartDomain, hheightSmooth, ?_, ?_, ?_, ?_⟩
  · change (chart.symm (base.1, residual base)).2 = base.2
    rw [hbaseInverse]
  · intro point hpoint
    have hsource := chart.map_target hpoint
    refine ⟨?_, ?_⟩
    · rwa [hgraph hpoint]
    · have hright := chart.right_inv hpoint
      rw [hchartFormula] at hright
      have hsecond := congrArg Prod.snd hright
      change residual (chart.symm (embedding point)) = residual base at hsecond
      rwa [← hgraph hpoint] at hsecond
  · intro point value hpoint hequal
    have hleft := chart.left_inv hpoint
    rw [hchartFormula] at hleft
    change chart.symm (point, residual (point, value)) = (point, value) at hleft
    rw [hequal] at hleft
    exact congrArg Prod.snd hleft
  · apply hheightDerivative.congr_fderiv
    ext vector
    change ((linear.symm (vector, 0)).2) =
      -(verticalDerivative)⁻¹ * horizontalDerivative vector
    change (0 - horizontalDerivative vector) / verticalDerivative =
      -(verticalDerivative)⁻¹ * horizontalDerivative vector
    rw [div_eq_mul_inv]
    ring

end

end JSPPenrose
