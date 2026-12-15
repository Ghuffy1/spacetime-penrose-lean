import CompactCutRellich
import TwoEndTerminalEnergy

/-! Poincaré on the two-ended Dirichlet cut. The zero extension on a genuine
exterior region pins the constant in the compactness argument. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.ManifoldMixedGraph
open Set MeasureTheory Filter Manifold Metric
open scoped Topology ContDiff Manifold RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [SecondCountableTopology M] [ConnectedSpace M]
local instance cutPoincareMeas : MeasurableSpace M := borel M
local instance cutPoincareBorel : BorelSpace M := ⟨rfl⟩

private theorem zero_limit_on_compact_cut (data : SmoothInitialData M) (Ω O : Set M)
    (hc : IsCompact (closure Ω)) (hint : closure Ω ⊆ (𝓡∂ 3).interior M)
    (hO : IsOpen O) (hne : O.Nonempty) (hout : O ⊆ (closure Ω)ᶜ)
    (g : ℕ → smoothGenerators Ω) (l : ℕ → Lp ℝ 2 data.volume) (v : Lp ℝ 2 data.volume)
    (hclass : ∀ n, (l n : M → ℝ) =ᵐ[data.volume] (g n : M → ℝ)) (hl : Tendsto l atTop (𝓝 v))
    (he : Tendsto (fun n => ∫ x, data.tangentNorm x (data.gradient (g n) x)^2 ∂data.volume) atTop (𝓝 0)) :
    v=0 := by
  let : Measure.IsOpenPosMeasure data.volume := data.volume_isOpenPosMeasure
  have exterior (S : Set M) (hs : MeasurableSet S) (hS : S⊆(closure Ω)ᶜ) :
      (v : M → ℝ) =ᵐ[data.volume.restrict S] (0 : M → ℝ) := by
    apply lp_limit_zero_on_open_region data.volume S l v hl
    intro n
    filter_upwards [ae_restrict_of_ae (hclass n),ae_restrict_mem hs] with x eq hx
    rw [eq]
    exact image_eq_zero_of_notMem_tsupport (fun h => hS hx (subset_closure ((g n).property.2 h)))
  have localConst (x : M) (_ : x∈(univ : Set M)) : ∃ S : Set M, IsOpen S ∧ x∈S ∧ S⊆univ ∧
      ∃ a : ℝ, (v : M → ℝ) =ᵐ[data.volume.restrict S] (fun _ => a) := by
    by_cases hx : x∈closure Ω
    · obtain ⟨r,hr,a,ha⟩ := local_coordinate_constant_of_global_L2_and_gradient_energy_limit data x (hint hx)
        (fun n => (g n : M → ℝ)) (fun n => (g n).property.1) (fun n => generator_compact_support hc (g n)) l v hclass hl he
      obtain ⟨S,ho,hm,_,hS⟩ := ManifoldAEConstancy.exists_intrinsic_constant_neighborhood_of_coordinate_constant
        data x (hint hx) (v : M → ℝ) r hr a ha
      exact ⟨S,ho,hm,subset_univ _,a,hS⟩
    · exact ⟨(closure Ω)ᶜ,isClosed_closure.isOpen_compl,hx,subset_univ _,0,
        exterior _ isClosed_closure.measurableSet.compl Subset.rfl⟩
  obtain ⟨a,ha⟩ := ManifoldAEConstancy.ae_constant_of_local_ae_constants univ isPreconnected_univ (v : M → ℝ) localConst
  rw [Measure.restrict_univ] at ha
  have haz : a=0 := ManifoldAEConstancy.constants_eq_on_overlap (v : M → ℝ) hO hO
    (by simpa only [inter_self] using hne) a 0 (ae_restrict_of_ae ha) (exterior O hO.measurableSet hout)
  exact Lp.eq_zero_iff_ae_eq_zero.mpr (by simpa only [haz,Pi.zero_def] using ha)

namespace IntrinsicH1

private theorem cut_generator_poincare (data : SmoothInitialData M) (domain O : Set M)
    (hcompact : IsCompact (closure domain)) (hint : closure domain ⊆ (𝓡∂ 3).interior M)
    (hO : IsOpen O) (hne : O.Nonempty) (hout : O ⊆ (closure domain)ᶜ)
    (hcompactValue : IsCompactOperator (valueMap data (domain := domain) hcompact)) :
    ∃ constant : ℝ, 0<constant ∧ ∀ function : EnergyGenerator data domain hcompact,
      ‖EnergyGenerator.valueLp data hcompact function‖^2 ≤ constant*dirichletForm data hcompact
        (function : IntrinsicH1 data domain hcompact) function := by
  classical
  let Core := EnergyGenerator data domain hcompact
  let Completion := IntrinsicH1 data domain hcompact
  let embed : Core →L[ℝ] Completion := UniformSpace.Completion.toComplL
  have hembed (function : Core) : embed function = (function : Completion) := rfl
  have hvalueEmbed (function : Core) : valueMap data hcompact (embed function) =
      EnergyGenerator.valueLp data hcompact function := by
    rw [hembed]
    exact valueMap_coe data hcompact function
  have henergyEmbed (function : Core) : dirichletForm data hcompact (embed function) (embed function) =
      ∫ point, data.tangentNorm point
        (data.gradient (EnergyGenerator.toSmooth data hcompact function) point) ^ 2 ∂data.volume := by
    rw [hembed]
    exact dirichletForm_coe_self data hcompact function
  let values : Completion →L[ℝ] Lp ℝ 2 data.volume := valueMap data hcompact
  let energy := dirichletForm data hcompact
  by_contra! hnot
  have hexists (index : ℕ) : ∃ function : Core,
      ((index : ℝ) + 1) * energy (embed function) (embed function) <
        ‖EnergyGenerator.valueLp data hcompact function‖ ^ 2 :=
    hnot ((index : ℝ) + 1) (by positivity)
  choose functions hlarge using hexists
  let size (index : ℕ) := ‖EnergyGenerator.valueLp data hcompact (functions index)‖
  have hsize (index : ℕ) : 0 < size index := by
    have henergy := dirichletForm_nonneg data hcompact (embed (functions index))
    have hpositive : 0 < size index ^ 2 :=
      (mul_nonneg (by positivity) henergy).trans_lt (hlarge index)
    have hnonzero : size index ≠ 0 := by
      intro hzero
      rw [hzero, zero_pow two_ne_zero] at hpositive
      exact (lt_irrefl 0) hpositive
    exact lt_of_le_of_ne (norm_nonneg _) hnonzero.symm
  let normalized (index : ℕ) : Core := (size index)⁻¹ • functions index
  have hvalueNorm (index : ℕ) :
      ‖EnergyGenerator.valueLp data hcompact (normalized index)‖ = 1 := by
    change ‖EnergyGenerator.valueMap data hcompact ((size index)⁻¹ • functions index)‖ = 1
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hsize index))]
    exact inv_mul_cancel₀ (hsize index).ne'
  have henergyScale (index : ℕ) :
      energy (embed (normalized index)) (embed (normalized index)) =
        (size index)⁻¹ ^ 2 * energy (embed (functions index)) (embed (functions index)) := by
    dsimp only [normalized]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  have henergyBound (index : ℕ) :
      energy (embed (normalized index)) (embed (normalized index)) ≤ 1 / ((index : ℝ) + 1) := by
    rw [henergyScale]
    have h := (hlarge index).le
    change ((index : ℝ) + 1) * energy (embed (functions index)) (embed (functions index)) ≤
      size index ^ 2 at h
    apply (le_div_iff₀ (by positivity : 0 < (index : ℝ) + 1)).mpr
    calc
      ((size index)⁻¹ ^ 2 * energy (embed (functions index)) (embed (functions index))) *
          ((index : ℝ) + 1) =
        (size index)⁻¹ ^ 2 * (((index : ℝ) + 1) *
          energy (embed (functions index)) (embed (functions index))) := by ring
      _ ≤ (size index)⁻¹ ^ 2 * size index ^ 2 :=
        mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ (hsize index).ne', one_pow]
  have hnormalizedBound (index : ℕ) : ‖embed (normalized index)‖ ≤ 2 := by
    have henergyOne : energy (embed (normalized index)) (embed (normalized index)) ≤ 1 :=
      (henergyBound index).trans (by
        simpa only [div_one] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
          (show (1 : ℝ) ≤ (index : ℝ) + 1 from le_add_of_nonneg_left (Nat.cast_nonneg index)))
    have hnorm := generator_norm_sq data hcompact (normalized index)
    change ‖normalized index‖ ^ 2 = ‖EnergyGenerator.valueLp data hcompact (normalized index)‖ ^ 2 +
      energy (embed (normalized index)) (embed (normalized index)) at hnorm
    rw [hvalueNorm index] at hnorm
    change ‖(normalized index : IntrinsicH1 data domain hcompact)‖ ≤ 2
    rw [UniformSpace.Completion.norm_coe]
    nlinarith [norm_nonneg (normalized index)]
  have hcompactImage : IsCompact (closure (values '' closedBall (0 : Completion) 2)) :=
    hcompactValue.isCompact_closure_image_closedBall 2
  have hmember (index : ℕ) : values (embed (normalized index)) ∈
      closure (values '' closedBall (0 : Completion) 2) :=
    subset_closure (mem_image_of_mem values (mem_closedBall_zero_iff.mpr (hnormalizedBound index)))
  obtain ⟨limit, _hlimitMember, indices, hindices, hlimit⟩ := hcompactImage.tendsto_subseq hmember
  have hlimitNorm : ‖limit‖ = 1 := by
    have hnorm := (continuous_norm.tendsto limit).comp hlimit
    have hconstant : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 ‖limit‖) := by
      have hnormValue (index : ℕ) : ‖values (embed (normalized (indices index)))‖ = 1 := by
        change ‖valueMap data hcompact (embed (normalized (indices index)))‖ = 1
        rw [hvalueEmbed, hvalueNorm]
      simpa only [Function.comp_def, hnormValue] using hnorm
    exact tendsto_nhds_unique hconstant tendsto_const_nhds
  have henergyLimit : Tendsto (fun index =>
      energy (embed (normalized index)) (embed (normalized index))) atTop (𝓝 0) :=
    squeeze_zero (fun index => dirichletForm_nonneg data hcompact _)
      henergyBound tendsto_one_div_add_atTop_nhds_zero_nat
  have hclassicalEnergy : Tendsto (fun index => ∫ point,
      data.tangentNorm point (data.gradient
        (EnergyGenerator.toSmooth data hcompact (normalized (indices index))) point) ^ 2 ∂data.volume)
      atTop (𝓝 0) := by
    have h := henergyLimit.comp hindices.tendsto_atTop
    simpa only [Function.comp_def, energy, henergyEmbed] using h
  have hclasses (index : ℕ) : (values (embed (normalized (indices index))) : M → ℝ)
      =ᵐ[data.volume] (EnergyGenerator.toSmooth data hcompact (normalized (indices index)) : M → ℝ) := by
    change (valueMap data hcompact (embed (normalized (indices index))) : M → ℝ)
      =ᵐ[data.volume] (EnergyGenerator.toSmooth data hcompact (normalized (indices index)) : M → ℝ)
    rw [hvalueEmbed]
    exact EnergyGenerator.valueLp_ae data hcompact (normalized (indices index))
  have hzero := zero_limit_on_compact_cut data domain O hcompact hint hO hne hout
    (fun index => EnergyGenerator.toSmooth data hcompact (normalized (indices index)))
    (fun index => values (embed (normalized (indices index)))) limit hclasses hlimit hclassicalEnergy
  rw [hzero, norm_zero] at hlimitNorm
  exact zero_ne_one hlimitNorm

/-- The constant depends only on the physical metric and the domain. In particular it is
shared by all of the frozen profiles on this fixed cut. -/
theorem compact_cut_poincare (data : SmoothInitialData M) (Ω O : Set M) (hc : IsCompact (closure Ω))
    (hint : closure Ω⊆(𝓡∂ 3).interior M) (hO : IsOpen O) (hne : O.Nonempty) (hout : O⊆(closure Ω)ᶜ) :
    ∃ P : ℝ, 0<P ∧ ∀ v : IntrinsicH1 data Ω hc,
      ‖valueMap data hc v‖^2 ≤ P * dirichletForm data hc v v := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨P,hP,estimate⟩ := cut_generator_poincare data Ω O hc hint hO hne hout (compact_cut_value_map data Ω hc)
  refine ⟨P,hP,?_⟩
  intro v
  refine UniformSpace.Completion.induction_on v (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro g
  simpa only [valueMap_coe] using estimate g

end IntrinsicH1
end JSPPenrose.ManifoldMixedGraph
#print axioms JSPPenrose.ManifoldMixedGraph.IntrinsicH1.compact_cut_poincare
