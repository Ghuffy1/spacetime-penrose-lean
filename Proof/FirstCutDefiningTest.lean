import FirstCutOrderBarriers
import TwoEndDefiningFunction
import JSPPenrose.IntrinsicScalarComposition
import JSPPenrose.SmoothPositivePartApproximation

/-! The positive side of a smooth defining function is an actual zero-trace
energy test on the original domain. Its compactly supported approximants
converge strongly, and their gradients agree eventually at each interior point. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1
open Set Filter MeasureTheory Manifold SmoothPositivePartApproximation
open scoped Topology ContDiff Manifold
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]
local instance cutDefMeas : MeasurableSpace M := borel M
local instance cutDefBorel : BorelSpace M := ⟨rfl⟩

private def width (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)
private theorem width_pos (i : ℕ) : 0 < width i := by unfold width; positivity
private theorem width_limit : Tendsto width atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem value_limit (z : ℝ) :
    Tendsto (fun i => approximation (width i) (width i) z) atTop (𝓝 (max z 0)) := by
  have h := ((tendsto_const_nhds (x := z)).sub width_limit).max (tendsto_const_nhds (x := (0:ℝ)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using h.sub width_limit) (by simpa using h)
    (fun i => positivePart_sub_width_le_approximation (width_pos i) z)
    (fun i => approximation_le_positivePart (width_pos i) z)

private theorem slope_eventually (z : ℝ) :
    (fun i => slope (width i) (width i) z) =ᶠ[atTop] fun _ => if 0 < z then (1 : ℝ) else 0 := by
  split_ifs with hz
  · have small : ∀ᶠ i in atTop, width i + width i < z :=
      (width_limit.add width_limit).eventually_lt_const (by simpa using hz)
    exact small.mono fun i h => slope_one_of_add_le (width_pos i) h.le
  · exact Eventually.of_forall fun i => slope_zero_of_le (width_pos i) ((le_of_not_gt hz).trans (width_pos i).le)

private theorem lp_value_of_pointwise {μ : Measure M} (u : ℕ → Lp ℝ 2 μ) (v : Lp ℝ 2 μ)
    (limit : Tendsto u atTop (𝓝 v)) (a : ℕ → M → ℝ) (t : M → ℝ)
    (rep : ∀ i, (u i : M → ℝ) =ᵐ[μ] a i) (pointwise : ∀ q, Tendsto (fun i => a i q) atTop (𝓝 (t q))) :
    (v : M → ℝ) =ᵐ[μ] t := by
  obtain ⟨φ, hφ, ha⟩ := (tendstoInMeasure_of_tendsto_Lp limit).exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.mpr rep, ha] with q hq hlim
  exact tendsto_nhds_unique hlim (((pointwise q).comp hφ.tendsto_atTop).congr (fun i => (hq (φ i)).symm))

theorem defining_positive_dirichlet_test (data : SmoothInitialData M) (Ω : Set M)
    (hc : IsCompact (closure Ω)) (d : M → ℝ) (hd : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ d)
    (region : ∀ q, q ∈ Ω ↔ 0 < d q) :
    ∃ u : IntrinsicH1 data Ω hc,
      ((valueMap data hc u : M → ℝ) =ᵐ[data.volume] (fun q => max (d q) 0)) ∧
      ((gradientMagnitude data hc u : M → ℝ) =ᵐ[data.volume]
        (fun q => if 0 < d q then data.tangentNorm q (data.gradient d q) else 0)) ∧
      ∃ gen : ℕ → EnergyGenerator data Ω hc, Tendsto (fun i => (gen i : IntrinsicH1 data Ω hc)) atTop (𝓝 u) ∧
        ∀ P : Set M, IsCompact P → P ⊆ Ω → ∀ᶠ i in atTop, ∀ q ∈ P,
          data.gradient (EnergyGenerator.toSmooth data hc (gen i)) q = data.gradient d q := by
  classical
  let A (i : ℕ) := approximation (width i) (width i)
  let m (i : ℕ) := slope (width i) (width i)
  let F (i : ℕ) := A i ∘ d
  have smooth (i) : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (F i) := (approximation_contDiff _ _).comp_contMDiff hd
  have support (i) : tsupport (F i) ⊆ Ω := by
    have sub : tsupport (F i) ⊆ {q | width i ≤ d q} := by
      apply closure_minimal _ (isClosed_le continuous_const hd.continuous)
      intro q hq
      change width i ≤ d q
      apply le_of_not_gt
      exact fun h => hq (approximation_zero_of_le (width_pos i) h.le)
    exact fun q hq => (region q).mpr ((width_pos i).trans_le (sub hq))
  let gen (i : ℕ) : EnergyGenerator data Ω hc := ⟨F i, smooth i, support i⟩
  have gradient (i q) : data.gradient (F i) q = m i (d q) • data.gradient d q := by
    rw [show F i = A i ∘ d from rfl, data.gradient_scalar_composition d (A i)
      ((hd q).mdifferentiableAt (by simp)) ((approximation_contDiff _ _).differentiable (by simp) _)]
    exact congrArg (fun t : ℝ => t • data.gradient d q) (congrFun (approximation_deriv _ _) _)
  let dens (ij : ℕ × ℕ) := data.scalarH1Density (F ij.1 - F ij.2)
  have density (i j : ℕ) (q : M) :
      dens (i,j) q = (F i q - F j q)^2 +
        (|m i (d q) - m j (d q)| * data.tangentNorm q (data.gradient d q))^2 := by
    unfold dens SmoothInitialData.scalarH1Density
    rw [show F i - F j = fun q => F i q - F j q from rfl,
      data.gradient_sub_at (F i) (F j) q (((smooth i) q).mdifferentiableAt (by simp))
        (((smooth j) q).mdifferentiableAt (by simp)), gradient, gradient, ← sub_smul, data.tangentNorm_smul]
  have bound (i j : ℕ) (q : M) : ‖dens (i,j) q‖ ≤ (closure Ω).indicator (data.scalarH1Density d) q := by
    have nn : 0 ≤ dens (i,j) q := data.scalarH1Density_nonneg _ _
    rw [Real.norm_of_nonneg nn, density i j q]
    by_cases hz : 0 < d q
    · rw [indicator_of_mem (subset_closure ((region q).mpr hz))]
      have value (k) : F k q ∈ Icc (0:ℝ) (d q) :=
        ⟨approximation_nonneg (width_pos k) _, (approximation_le_positivePart (width_pos k) _).trans
          (max_le ((sub_le_self _ (width_pos k).le)) hz.le)⟩
      have mv (k) : m k (d q) ∈ Icc (0:ℝ) 1 := ⟨slope_nonneg _ _ _, slope_le_one _ _ _⟩
      have dv : |F i q-F j q| ≤ d q := abs_le.mpr ⟨by linarith [(value i).1,(value j).2],
        by linarith [(value i).2,(value j).1]⟩
      have dm : |m i (d q)-m j (d q)| ≤ 1 := abs_le.mpr ⟨by linarith [(mv i).1,(mv j).2],
        by linarith [(mv i).2,(mv j).1]⟩
      have product := mul_le_mul_of_nonneg_right dm (data.tangentNorm_nonneg q (data.gradient d q))
      rw [one_mul] at product
      exact add_le_add (sq_le_sq.mpr ((abs_of_pos hz).symm ▸ dv))
        (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (data.tangentNorm_nonneg _ _)) product 2)
    · have vanish (k) : F k q = 0 := approximation_zero_of_le (width_pos k) ((le_of_not_gt hz).trans (width_pos k).le)
      have flat (k) : m k (d q) = 0 := slope_zero_of_le (width_pos k) ((le_of_not_gt hz).trans (width_pos k).le)
      simp only [vanish, flat, sub_self, abs_zero, zero_mul, zero_pow (by decide : 2≠0), add_zero]
      exact indicator_nonneg (fun x _ => data.scalarH1Density_nonneg d x) _
  have pointwise (q : M) : Tendsto (fun ij : ℕ × ℕ => dens ij q) atTop (𝓝 0) := by
    have pi₁ : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop :=
      tendsto_atTop.mpr fun k => eventually_atTop.mpr ⟨(k,k), fun _ h => h.1⟩
    have pi₂ : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop :=
      tendsto_atTop.mpr fun k => eventually_atTop.mpr ⟨(k,k), fun _ h => h.2⟩
    have first := (value_limit (d q)).comp pi₁
    have second := (value_limit (d q)).comp pi₂
    have val : Tendsto (fun ij : ℕ × ℕ => (F ij.1 q - F ij.2 q)^2) atTop (𝓝 0) := by
      simpa only [F, A, Function.comp_apply, sub_self,zero_pow (by decide : 2≠0)] using (first.sub second).pow 2
    apply val.congr'
    filter_upwards [pi₁.eventually (slope_eventually (d q)), pi₂.eventually (slope_eventually (d q))] with ij h₁ h₂
    rw [density, show m ij.1 (d q) = m ij.2 (d q) from h₁.trans h₂.symm]
    simp
  let : IsLocallyFiniteMeasure data.volume := data.volume_isLocallyFinite
  have integrated : Tendsto (fun ij : ℕ × ℕ => ∫ q, dens ij q ∂data.volume) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence (F := dens) (f := fun _ => (0:ℝ))
      ((closure Ω).indicator (data.scalarH1Density d))
      (Eventually.of_forall (fun ij : ℕ × ℕ => (data.scalarH1Density_continuous _ ((smooth ij.1).sub (smooth ij.2))).aestronglyMeasurable))
      (Eventually.of_forall (fun ij : ℕ × ℕ => ae_of_all _ (bound ij.1 ij.2)))
      ((integrable_indicator_iff isClosed_closure.measurableSet).mpr
        ((data.scalarH1Density_continuous d hd).continuousOn.integrableOn_compact hc))
      (ae_of_all _ pointwise)
  have cauchy : CauchySeq gen := by
    apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
    have eq (ij : ℕ × ℕ) : ∫ q, dens ij q ∂data.volume = dist (gen ij.1) (gen ij.2)^2 := by
      rw [dist_eq_norm, EnergyGenerator.norm_sq]
      rfl
    have sq := integrated.sqrt
    rw [Real.sqrt_zero] at sq
    exact sq.congr fun ij => by rw [eq, Real.sqrt_sq dist_nonneg]
  obtain ⟨u, limit⟩ := cauchySeq_tendsto_of_complete
    ((UniformSpace.Completion.uniformContinuous_coe (EnergyGenerator data Ω hc)).comp_cauchySeq cauchy)
  refine ⟨u, ?_, ?_, gen, limit, ?_⟩
  · apply lp_value_of_pointwise (fun i => valueMap data hc (gen i)) _ (((valueMap data hc).continuous.tendsto u).comp limit) F
    · intro i
      rw [valueMap_coe]
      exact EnergyGenerator.valueLp_ae data hc (gen i)
    · exact fun q => value_limit (d q)
  · apply lp_value_of_pointwise (fun i => gradientMagnitude data hc (gen i)) _ (((gradientMagnitude_continuous data hc).tendsto u).comp limit)
      (fun i q => m i (d q) * data.tangentNorm q (data.gradient d q))
    · intro i
      rw [gradientMagnitude_coe]
      filter_upwards [EnergyGenerator.gradientSizeLp_ae data hc (gen i)] with q hq
      change _ = data.tangentNorm q (data.gradient (F i) q) at hq
      rw [hq, gradient, data.tangentNorm_smul, abs_of_nonneg (slope_nonneg _ _ _)]
    · intro q
      apply tendsto_const_nhds.congr'
      filter_upwards [slope_eventually (d q)] with i hi
      change _ = slope (width i) (width i) (d q) * _
      rw [hi]
      split_ifs <;> simp
  · intro P hP sub
    obtain ⟨low, pos, lower⟩ := hP.exists_forall_le' hd.continuous.continuousOn
      (fun q hq => (region q).mp (sub hq))
    have small : ∀ᶠ i in atTop, width i + width i < low :=
      (width_limit.add width_limit).eventually_lt_const (by simpa using pos)
    filter_upwards [small] with i hi
    intro q hq
    change data.gradient (F i) q = _
    rw [gradient, show m i (d q) = 1 from slope_one_of_add_le (width_pos i) (hi.le.trans (lower q hq)), one_smul]

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
#print axioms JSPPenrose.ManifoldMixedGraph.IntrinsicH1.defining_positive_dirichlet_test
