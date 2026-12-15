import JSPPenrose.WeakCutoffEnergy

/-! Strong local Hessian convergence for the same weak jets and their principal residuals. -/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section
set_option maxHeartbeats 1200000

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators Topology
open EllipticPdes EllipticPdes.Sobolev EllipticPdes.Embedding

theorem weak_hessian_energy_tendsto_zero_of_cordes
    {Index : Type*} (filter : Filter Index)
    (center : SpatialPoint) (inner outer defect : ℝ)
    (hinner : 0 ≤ inner) (hradii : inner < outer)
    (hdefect : 0 ≤ defect) (hdefectSmall : defect < 1)
    (function source : Index → SpatialPoint → ℝ)
    (first : Index → SpatialIndex → SpatialPoint → ℝ)
    (second : Index → SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (coefficient : Index → TensorField)
    (hfunction : ∀ index, MemLp (function index) 2 (volume.restrict (ball center outer)))
    (hsource : ∀ index, MemLp (source index) 2 (volume.restrict (ball center outer)))
    (hfirstMem : ∀ index row, MemLp (first index row) 2 (volume.restrict (ball center outer)))
    (hsecondMem : ∀ index row column,
      MemLp (second index row column) 2 (volume.restrict (ball center outer)))
    (hfirst : ∀ index, HasWeakFDerivOn ⟨ball center outer, isOpen_ball⟩
      (function index) (gradCLM (first index)) volume)
    (hsecond : ∀ index row, HasWeakFDerivOn ⟨ball center outer, isOpen_ball⟩
      (first index row) (gradCLM (second index row)) volume)
    (hcoefficient : ∀ index row column, AEStronglyMeasurable
      (fun point => coefficient index point row column) (volume.restrict (ball center outer)))
    (hclose : ∀ index, ∀ᵐ point ∂volume.restrict (ball center outer),
      (∑ row : SpatialIndex, ∑ column : SpatialIndex,
        (coefficient index point row column - (1 : CovariantTensor) row column) ^ 2) ≤ defect ^ 2)
    (hequation : ∀ index, ∀ᵐ point ∂volume.restrict (ball center outer),
      weakPrincipalValue (coefficient index) (second index) point = source index point)
    (hvalueLimit : Tendsto (fun index => ∫ point in ball center outer, function index point ^ 2)
      filter (𝓝 0))
    (hfirstLimit : Tendsto (fun index => ∫ point in ball center outer,
      weakFirstSquare (first index) point) filter (𝓝 0))
    (hsourceLimit : Tendsto (fun index => ∫ point in ball center outer, source index point ^ 2)
      filter (𝓝 0)) :
    Tendsto (fun index => ∫ point in ball center inner, weakHessianSquare (second index) point)
      filter (𝓝 0) := by
  obtain ⟨constant, _hconstant, henergy⟩ := exists_weak_local_cordes_energy_constant
  let gap := (1 - defect) ^ 2
  have hgap : 0 < gap := by dsimp only [gap]; positivity
  let majorant := fun index =>
    2 * (∫ point in ball center outer, source index point ^ 2) +
      1152 * constant ^ 2 / (outer - inner) ^ 2 *
        (∫ point in ball center outer, weakFirstSquare (first index) point) +
      6912 * constant ^ 2 / (outer - inner) ^ 4 *
        (∫ point in ball center outer, function index point ^ 2)
  have hmajorant : Tendsto majorant filter (𝓝 0) := by
    simpa only [majorant, mul_zero, zero_add] using
      ((tendsto_const_nhds.mul hsourceLimit).add
        (tendsto_const_nhds.mul hfirstLimit)).add (tendsto_const_nhds.mul hvalueLimit)
  have hbound (index : Index) :
      (∫ point in ball center inner, weakHessianSquare (second index) point) ≤ majorant index / gap := by
    apply (le_div_iff₀ hgap).mpr
    simpa only [gap, majorant, mul_comm] using
      henergy center hinner hradii (function index) (source index) (first index) (second index)
        (hfunction index) (hsource index) (hfirstMem index) (hsecondMem index)
        (hfirst index) (hsecond index) (coefficient index) (hcoefficient index)
        defect hdefect hdefectSmall (hclose index) (hequation index)
  apply squeeze_zero' (Eventually.of_forall fun index => integral_nonneg fun point =>
    Finset.sum_nonneg fun row _ => Finset.sum_nonneg fun column _ => sq_nonneg _)
    (Eventually.of_forall hbound)
  simpa only [zero_div] using hmajorant.div_const gap

theorem weak_principal_subtract
    (coefficient : TensorField)
    (first second : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (point : SpatialPoint) :
    weakPrincipalValue coefficient (fun row column other => first row column other - second row column other)
      point = weakPrincipalValue coefficient first point - weakPrincipalValue coefficient second point := by
  simp only [weakPrincipalValue, matrixContraction, mul_sub, Finset.sum_sub_distrib]
  ring

theorem gradCLM_subtract
    (first second : SpatialIndex → SpatialPoint → ℝ) :
    gradCLM (fun row point => first row point - second row point) =
      fun point => gradCLM first point - gradCLM second point := by
  funext point
  apply ContinuousLinearMap.ext
  intro vector
  simp only [gradCLM, sum_apply, smul_apply,
    sub_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]

theorem weak_hessian_difference_energy_tendsto_zero
    {Index : Type*} (filter : Filter Index)
    (center : SpatialPoint) (inner outer defect : ℝ)
    (hinner : 0 ≤ inner) (hradii : inner < outer)
    (hdefect : 0 ≤ defect) (hdefectSmall : defect < 1)
    (function : Index → SpatialPoint → ℝ) (limitFunction : SpatialPoint → ℝ)
    (first : Index → SpatialIndex → SpatialPoint → ℝ)
    (limitFirst : SpatialIndex → SpatialPoint → ℝ)
    (second : Index → SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (limitSecond : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (coefficient : Index → TensorField)
    (hfunction : ∀ index, MemLp (function index) 2 (volume.restrict (ball center outer)))
    (hlimitFunction : MemLp limitFunction 2 (volume.restrict (ball center outer)))
    (hfirstMem : ∀ index row, MemLp (first index row) 2 (volume.restrict (ball center outer)))
    (hlimitFirstMem : ∀ row, MemLp (limitFirst row) 2 (volume.restrict (ball center outer)))
    (hsecondMem : ∀ index row column,
      MemLp (second index row column) 2 (volume.restrict (ball center outer)))
    (hlimitSecondMem : ∀ row column,
      MemLp (limitSecond row column) 2 (volume.restrict (ball center outer)))
    (hfirst : ∀ index, HasWeakFDerivOn ⟨ball center outer, isOpen_ball⟩
      (function index) (gradCLM (first index)) volume)
    (hlimitFirst : HasWeakFDerivOn ⟨ball center outer, isOpen_ball⟩
      limitFunction (gradCLM limitFirst) volume)
    (hsecond : ∀ index row, HasWeakFDerivOn ⟨ball center outer, isOpen_ball⟩
      (first index row) (gradCLM (second index row)) volume)
    (hlimitSecond : ∀ row, HasWeakFDerivOn ⟨ball center outer, isOpen_ball⟩
      (limitFirst row) (gradCLM (limitSecond row)) volume)
    (hcoefficient : ∀ index row column, AEStronglyMeasurable
      (fun point => coefficient index point row column) (volume.restrict (ball center outer)))
    (hclose : ∀ index, ∀ᵐ point ∂volume.restrict (ball center outer),
      (∑ row : SpatialIndex, ∑ column : SpatialIndex,
        (coefficient index point row column - (1 : CovariantTensor) row column) ^ 2) ≤ defect ^ 2)
    (hresidualMem : ∀ index, MemLp (fun point =>
      weakPrincipalValue (coefficient index) (second index) point -
        weakPrincipalValue (coefficient index) limitSecond point) 2 (volume.restrict (ball center outer)))
    (hvalueLimit : Tendsto (fun index => ∫ point in ball center outer,
      (function index point - limitFunction point) ^ 2) filter (𝓝 0))
    (hfirstLimit : Tendsto (fun index => ∫ point in ball center outer,
      weakFirstSquare (fun row other => first index row other - limitFirst row other) point) filter (𝓝 0))
    (hresidualLimit : Tendsto (fun index => ∫ point in ball center outer,
      (weakPrincipalValue (coefficient index) (second index) point -
        weakPrincipalValue (coefficient index) limitSecond point) ^ 2) filter (𝓝 0)) :
    Tendsto (fun index => ∫ point in ball center inner,
      weakHessianSquare (fun row column other => second index row column other - limitSecond row column other)
        point) filter (𝓝 0) := by
  apply weak_hessian_energy_tendsto_zero_of_cordes filter center inner outer defect
    hinner hradii hdefect hdefectSmall
    (fun index point => function index point - limitFunction point)
    (fun index point => weakPrincipalValue (coefficient index) (second index) point -
      weakPrincipalValue (coefficient index) limitSecond point)
    (fun index row point => first index row point - limitFirst row point)
    (fun index row column point => second index row column point - limitSecond row column point)
    coefficient
    (fun index => (hfunction index).sub hlimitFunction) hresidualMem
    (fun index row => (hfirstMem index row).sub (hlimitFirstMem row))
    (fun index row column => (hsecondMem index row column).sub (hlimitSecondMem row column))
    ?_ ?_ hcoefficient hclose
    (fun index => Eventually.of_forall fun point => weak_principal_subtract _ _ _ point)
    hvalueLimit hfirstLimit hresidualLimit
  · intro index
    rw [gradCLM_subtract]
    exact (hfirst index).sub hlimitFirst
  · intro index row
    rw [gradCLM_subtract]
    exact (hsecond index row).sub (hlimitSecond row)

end

end JSPPenrose.CompactFlatHessian
