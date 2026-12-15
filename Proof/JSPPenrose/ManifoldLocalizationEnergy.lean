module

public import JSPPenrose.ManifoldMixedGenerators
public import JSPPenrose.LocalNormalizedScalarEquation
public import JSPPenrose.GradientDecay
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
A finite smooth partition preserves the intrinsic H1 energy up to fixed
constants. The localized functions and gradients are the actual manifold
functions. The constants depend on the chosen partition and metric and
are selected before the smooth generator.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators Topology Manifold ContDiff ENNReal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

namespace SmoothInitialData

theorem gradient_product_at (data : SmoothInitialData M)
    (first second : M → ℝ) (point : M)
    (hfirst : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) first point)
    (hsecond : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) second point) :
    data.gradient (fun other => first other * second other) point =
      first point • data.gradient second point + second point • data.gradient first point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  unfold gradient
  rw [mvfderiv_fun_mul hfirst hsecond, map_add, map_smul, map_smul]

theorem gradient_finite_sum_at (data : SmoothInitialData M)
    {index : Type*} [Fintype index] (functions : index → M → ℝ) (point : M)
    (hfunctions : ∀ i, MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (functions i) point) :
    data.gradient (fun other => ∑ i, functions i other) point =
      ∑ i, data.gradient (functions i) point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have hscalar (indices : Finset index) :
      mvfderiv (I := 𝓡∂ 3) (fun other => ∑ i ∈ indices, functions i other) point =
        ∑ i ∈ indices, mvfderiv (I := 𝓡∂ 3) (functions i) point := by
    classical
    induction indices using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, mvfderiv_const]
    | @insert i indices hnotMember hinduction =>
      have hsumDifferentiable : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ)
          (fun other => ∑ j ∈ indices, functions j other) point := by
        have hsum : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ)
            (∑ j ∈ indices, functions j) point :=
          MDifferentiableAt.sum (fun j (_ : j ∈ indices) => hfunctions j)
        have hequal : (∑ j ∈ indices, functions j : M → ℝ) =
            (fun other => ∑ j ∈ indices, functions j other) := by
          funext other
          simp only [Finset.sum_apply]
        rw [← hequal]
        exact hsum
      simp only [Finset.sum_insert hnotMember]
      rw [mvfderiv_fun_add (hfunctions i) hsumDifferentiable, hinduction]
  unfold gradient
  rw [hscalar Finset.univ, map_sum]

def scalarH1Density (data : SmoothInitialData M) (function : M → ℝ) (point : M) : ℝ :=
  function point ^ 2 + data.tangentNorm point (data.gradient function point) ^ 2

theorem scalarH1Density_nonneg (data : SmoothInitialData M) (function : M → ℝ) (point : M) :
    0 ≤ data.scalarH1Density function point :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem scalarH1Density_continuous (data : SmoothInitialData M) (function : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) :
    Continuous (data.scalarH1Density function) :=
  (hfunction.continuous.pow 2).add ((data.gradientNorm_continuous function hfunction).pow 2)

theorem scalarH1Density_support (data : SmoothInitialData M) (function : M → ℝ) :
    tsupport (data.scalarH1Density function) ⊆ tsupport function := by
  apply closure_minimal
  · intro point hpoint
    by_contra houtside
    have hzero : function point = 0 := image_eq_zero_of_notMem_tsupport houtside
    have hgerm : function =ᶠ[𝓝 point] 0 := notMem_tsupport_iff_eventuallyEq.mp houtside
    have hgradient : data.gradient function point = 0 := by
      let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
      rw [data.gradient_eq_of_eventuallyEq hgerm]
      unfold gradient
      simp only [mvfderiv_zero, map_zero]
    exact hpoint (by simp only [scalarH1Density, hzero, hgradient, tangentNorm_zero,
      zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero])
  · exact isClosed_tsupport function

theorem exists_global_gradient_bound_of_compact_support (data : SmoothInitialData M)
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hsupport : HasCompactSupport function) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ point,
      data.tangentNorm point (data.gradient function point) ≤ bound := by
  obtain ⟨bound, hbound⟩ := hsupport.exists_bound_of_continuousOn
    (data.gradientNorm_continuous function hfunction).continuousOn
  refine ⟨max 0 bound, le_max_left _ _, ?_⟩
  intro point
  by_cases hpoint : point ∈ tsupport function
  · have hboundPoint : data.tangentNorm point (data.gradient function point) ≤ bound := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (data.tangentNorm_nonneg _ _)] using
        hbound point hpoint
    exact hboundPoint.trans (le_max_right _ _)
  · have hgerm : function =ᶠ[𝓝 point] 0 := notMem_tsupport_iff_eventuallyEq.mp hpoint
    have hzero : data.gradient function point = 0 := by
      let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
      rw [data.gradient_eq_of_eventuallyEq hgerm]
      unfold gradient
      simp only [mvfderiv_zero, map_zero]
    rw [hzero, data.tangentNorm_zero]
    exact le_max_left _ _

end SmoothInitialData

namespace ManifoldMixedGraph

variable {index : Type*} [Fintype index] {domain compact : Set M}

theorem localized_gradient_reconstruct (data : SmoothInitialData M)
    (partition : SmoothPartitionOfUnity index (𝓡∂ 3) M compact)
    (hdomain : domain ⊆ compact) (function : smoothGenerators domain) (point : M) :
    data.gradient (function : M → ℝ) point =
      ∑ i, data.gradient (localizedGenerator partition i function : M → ℝ) point := by
  have hsum : (function : M → ℝ) =
      (fun other => ∑ i, (localizedGenerator partition i function : M → ℝ) other) := by
    funext other
    simpa only [Finset.sum_apply] using
      (congrFun (sum_localizedGenerator partition hdomain function) other).symm
  calc
    data.gradient (function : M → ℝ) point =
        data.gradient (fun other => ∑ i, (localizedGenerator partition i function : M → ℝ) other) point :=
      congrArg (fun scalar : M → ℝ => data.gradient scalar point) hsum
    _ = ∑ i, data.gradient (localizedGenerator partition i function : M → ℝ) point :=
      data.gradient_finite_sum_at _ point
        (fun i => (localizedGenerator partition i function).property.1.mdifferentiableAt (by simp))

theorem localization_energy_lower_bound (data : SmoothInitialData M)
    (partition : SmoothPartitionOfUnity index (𝓡∂ 3) M compact)
    (hdomain : domain ⊆ compact) (function : smoothGenerators domain) (point : M) :
    data.scalarH1Density (function : M → ℝ) point ≤ (Fintype.card index : ℝ) *
      ∑ i, data.scalarH1Density (localizedGenerator partition i function) point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have hvalue : (function : M → ℝ) point = ∑ i, (localizedGenerator partition i function : M → ℝ) point := by
    simpa only [Finset.sum_apply] using
      (congrFun (sum_localizedGenerator partition hdomain function) point).symm
  have hvalueSquare : (function : M → ℝ) point ^ 2 ≤ (Fintype.card index : ℝ) *
      ∑ i, ((localizedGenerator partition i function : M → ℝ) point) ^ 2 := by
    rw [hvalue]
    simpa only [Finset.card_univ] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun i => (localizedGenerator partition i function : M → ℝ) point))
  have hnorm : data.tangentNorm point (data.gradient (function : M → ℝ) point) ≤
      ∑ i, data.tangentNorm point
        (data.gradient (localizedGenerator partition i function : M → ℝ) point) := by
    rw [localized_gradient_reconstruct data partition hdomain function point]
    simp_rw [data.tangentNorm_eq_bundle_norm]
    exact norm_sum_le _ _
  have hgradientSquare : data.tangentNorm point (data.gradient (function : M → ℝ) point) ^ 2 ≤
      (Fintype.card index : ℝ) * ∑ i, data.tangentNorm point
        (data.gradient (localizedGenerator partition i function : M → ℝ) point) ^ 2 := by
    exact ((sq_le_sq₀ (data.tangentNorm_nonneg _ _)
      (Finset.sum_nonneg fun i _ => data.tangentNorm_nonneg _ _)).mpr hnorm).trans
        (by simpa only [Finset.card_univ] using
          (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i =>
            data.tangentNorm point
              (data.gradient (localizedGenerator partition i function : M → ℝ) point))))
  simpa only [SmoothInitialData.scalarH1Density, Finset.sum_add_distrib, mul_add] using
    add_le_add hvalueSquare hgradientSquare

theorem exists_uniform_localization_energy_upper_bound (data : SmoothInitialData M)
    (partition : SmoothPartitionOfUnity index (𝓡∂ 3) M compact)
    (hsupport : ∀ i, HasCompactSupport (partition i)) :
    ∃ constant : ℝ, 0 ≤ constant ∧ ∀ function : smoothGenerators domain, ∀ point,
      (∑ i, data.scalarH1Density (localizedGenerator partition i function) point) ≤
        constant * data.scalarH1Density (function : M → ℝ) point := by
  classical
  choose bound hbound hboundGradient using fun i =>
    data.exists_global_gradient_bound_of_compact_support (partition i)
      (partition i).contMDiff (hsupport i)
  let constant : ℝ := ∑ i, (3 + 2 * bound i ^ 2)
  refine ⟨constant, Finset.sum_nonneg (fun i _ => by positivity), ?_⟩
  intro function point
  have hterm (i : index) :
      data.scalarH1Density (localizedGenerator partition i function) point ≤
        (3 + 2 * bound i ^ 2) * data.scalarH1Density (function : M → ℝ) point := by
    let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    have hvalue : ((localizedGenerator partition i function : M → ℝ) point) ^ 2 ≤ (function : M → ℝ) point ^ 2 := by
      have hpartition := partition.nonneg i point
      have hpartitionOne := partition.le_one i point
      have hsquare : partition i point ^ 2 ≤ 1 := by nlinarith
      change (partition i point * (function : M → ℝ) point) ^ 2 ≤ (function : M → ℝ) point ^ 2
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_right hsquare (sq_nonneg ((function : M → ℝ) point))).trans_eq
        (one_mul _)
    have hgradient : data.tangentNorm point
        (data.gradient (localizedGenerator partition i function : M → ℝ) point) ≤
        data.tangentNorm point (data.gradient (function : M → ℝ) point) +
          |(function : M → ℝ) point| * bound i := by
      change data.tangentNorm point (data.gradient
        (fun other => partition i other * (function : M → ℝ) other) point) ≤ _
      rw [data.gradient_product_at (partition i) (function : M → ℝ) point
        ((partition i).contMDiff.mdifferentiableAt (by simp))
        (function.property.1.mdifferentiableAt (by simp))]
      simp_rw [data.tangentNorm_eq_bundle_norm]
      calc
        ‖partition i point • data.gradient (function : M → ℝ) point +
            (function : M → ℝ) point • data.gradient (partition i) point‖ ≤
            |partition i point| * ‖data.gradient (function : M → ℝ) point‖ +
              |(function : M → ℝ) point| * ‖data.gradient (partition i) point‖ := by
          simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le
            (partition i point • data.gradient (function : M → ℝ) point)
            ((function : M → ℝ) point • data.gradient (partition i) point)
        _ ≤ ‖data.gradient (function : M → ℝ) point‖ + |(function : M → ℝ) point| * bound i := by
          apply add_le_add
          · exact (mul_le_mul_of_nonneg_right
              (by simpa only [abs_of_nonneg (partition.nonneg i point)] using partition.le_one i point)
              (norm_nonneg _)).trans_eq (one_mul _)
          · exact mul_le_mul_of_nonneg_left
              (by simpa only [data.tangentNorm_eq_bundle_norm] using hboundGradient i point)
              (abs_nonneg _)
    have hgradientSquare := (sq_le_sq₀ (data.tangentNorm_nonneg _ _)
      (add_nonneg (data.tangentNorm_nonneg _ _) (mul_nonneg (abs_nonneg _) (hbound i)))).mpr hgradient
    have hcross := sq_nonneg
      (data.tangentNorm point (data.gradient (function : M → ℝ) point) - |(function : M → ℝ) point| * bound i)
    have hextra := mul_nonneg (sq_nonneg (bound i))
      (sq_nonneg (data.tangentNorm point (data.gradient (function : M → ℝ) point)))
    dsimp only [SmoothInitialData.scalarH1Density]
    nlinarith [sq_abs ((function : M → ℝ) point), sq_nonneg ((function : M → ℝ) point),
      sq_nonneg (data.tangentNorm point (data.gradient (function : M → ℝ) point))]
  calc
    (∑ i, data.scalarH1Density (localizedGenerator partition i function) point) ≤
        ∑ i, (3 + 2 * bound i ^ 2) * data.scalarH1Density (function : M → ℝ) point :=
      Finset.sum_le_sum (fun i _ => hterm i)
    _ = constant * data.scalarH1Density (function : M → ℝ) point := by rw [Finset.sum_mul]

end ManifoldMixedGraph

section Integral

variable [T2Space M]

local instance manifoldLocalizationEnergyMeasurableSpace : MeasurableSpace M := borel M
local instance manifoldLocalizationEnergyBorelSpace : BorelSpace M := ⟨rfl⟩

namespace SmoothInitialData

theorem scalarH1Density_integrable (data : SmoothInitialData M)
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hsupport : HasCompactSupport function) :
    Integrable (data.scalarH1Density function) data.volume := by
  let : IsLocallyFiniteMeasure data.volume := data.volume_isLocallyFinite
  exact (data.scalarH1Density_continuous function hfunction).integrable_of_hasCompactSupport
    (hsupport.of_isClosed_subset (isClosed_tsupport _) (data.scalarH1Density_support function))

theorem scalarH1Density_memLp (data : SmoothInitialData M)
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hsupport : HasCompactSupport function) (exponent : ℝ≥0∞) :
    MemLp (data.scalarH1Density function) exponent data.volume := by
  let : IsLocallyFiniteMeasure data.volume := data.volume_isLocallyFinite
  exact (data.scalarH1Density_continuous function hfunction).memLp_of_hasCompactSupport
    (hsupport.of_isClosed_subset (isClosed_tsupport _) (data.scalarH1Density_support function))

def scalarH1Energy (data : SmoothInitialData M) (function : M → ℝ) : ℝ :=
  ∫ point, data.scalarH1Density function point ∂data.volume

end SmoothInitialData

namespace ManifoldMixedGraph

variable {index : Type*} [Fintype index] {domain compact : Set M}

theorem exists_uniform_integrated_localization_energy_bound (data : SmoothInitialData M)
    (partition : SmoothPartitionOfUnity index (𝓡∂ 3) M compact)
    (hsupport : ∀ i, HasCompactSupport (partition i))
    (hcompact : IsCompact (closure domain)) :
    ∃ constant : ℝ, 0 ≤ constant ∧ ∀ function : smoothGenerators domain,
      (∑ i, data.scalarH1Energy (localizedGenerator partition i function)) ≤
        constant * data.scalarH1Energy function := by
  obtain ⟨constant, hconstant, hpointwise⟩ :=
    exists_uniform_localization_energy_upper_bound data partition hsupport (domain := domain)
  refine ⟨constant, hconstant, ?_⟩
  intro function
  have hfunction := data.scalarH1Density_integrable function function.property.1
    (generator_compact_support hcompact function)
  have hlocal (i : index) := data.scalarH1Density_integrable
    (localizedGenerator partition i function) (localizedGenerator partition i function).property.1
    (generator_compact_support hcompact (localizedGenerator partition i function))
  have hsum : Integrable
      (fun point => ∑ i, data.scalarH1Density (localizedGenerator partition i function) point)
      data.volume := integrable_finsetSum _ (fun i _ => hlocal i)
  calc
    (∑ i, data.scalarH1Energy (localizedGenerator partition i function)) =
        ∫ point, ∑ i, data.scalarH1Density (localizedGenerator partition i function) point
          ∂data.volume := by
      symm
      exact integral_finsetSum _ (fun i _ => hlocal i)
    _ ≤ ∫ point, constant * data.scalarH1Density (function : M → ℝ) point ∂data.volume :=
      integral_mono hsum (hfunction.const_mul constant) (hpointwise function)
    _ = constant * data.scalarH1Energy function := integral_const_mul _ _

theorem integrated_localization_energy_lower_bound (data : SmoothInitialData M)
    (partition : SmoothPartitionOfUnity index (𝓡∂ 3) M compact)
    (hdomain : domain ⊆ compact) (hcompact : IsCompact (closure domain))
    (function : smoothGenerators domain) :
    data.scalarH1Energy function ≤ (Fintype.card index : ℝ) *
      ∑ i, data.scalarH1Energy (localizedGenerator partition i function) := by
  have hfunction := data.scalarH1Density_integrable function function.property.1
    (generator_compact_support hcompact function)
  have hlocal (i : index) := data.scalarH1Density_integrable
    (localizedGenerator partition i function) (localizedGenerator partition i function).property.1
    (generator_compact_support hcompact (localizedGenerator partition i function))
  have hsum : Integrable
      (fun point => ∑ i, data.scalarH1Density (localizedGenerator partition i function) point)
      data.volume := integrable_finsetSum _ (fun i _ => hlocal i)
  calc
    data.scalarH1Energy function ≤ ∫ point, (Fintype.card index : ℝ) *
        ∑ i, data.scalarH1Density (localizedGenerator partition i function) point ∂data.volume :=
      integral_mono hfunction (hsum.const_mul _) (localization_energy_lower_bound data
        partition hdomain function)
    _ = (Fintype.card index : ℝ) *
        ∑ i, data.scalarH1Energy (localizedGenerator partition i function) := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => hlocal i)]
      rfl

end ManifoldMixedGraph

end Integral

end

end JSPPenrose
