module

public import JSPPenrose.WeakHessianMollification
public import JSPPenrose.ScalarMollifierL2
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.Order.LiminfLimsup

/-! Compactly supported W22 functions satisfy the flat Hessian energy bound. -/

@[expose] public section

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators Convolution ENNReal Topology
open EllipticPdes EllipticPdes.Sobolev EllipticPdes.Embedding

def weakHessianSquare (second : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (point : SpatialPoint) : ℝ :=
  ∑ row, ∑ column, second row column point ^ 2

def weakHessianTrace (second : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (point : SpatialPoint) : ℝ :=
  ∑ row, second row row point

theorem weakHessianMollification_trace
    (function : SpatialPoint → ℝ) (first : SpatialIndex → SpatialPoint → ℝ)
    (second : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (hfunction : MemLp function 2 volume) (hfirstMem : ∀ row, MemLp (first row) 2 volume)
    (hsecondMem : ∀ row column, MemLp (second row column) 2 volume)
    (hfirst : HasWeakFDerivOn (⊤ : Opens SpatialPoint) function (gradCLM first) volume)
    (hsecond : ∀ row, HasWeakFDerivOn (⊤ : Opens SpatialPoint)
      (first row) (gradCLM (second row)) volume)
    (index : ℕ) :
    euclideanLaplacian (weakHessianMollification function index) =
      weakHessianMollification (weakHessianTrace second) index := by
  funext point
  simp only [euclideanLaplacian, ← partialD_eq_partialDerivative,
    weakHessianMollification_second function first second hfunction hfirstMem hfirst hsecond]
  let bump : ContDiffBump (0 : SpatialPoint) :=
    EllipticPdes.mollifier (by norm_num : (0 : ℝ) < 1) index
  have hintegrable (row : SpatialIndex) : Integrable
      (fun other => second row row other * bump.normed volume (point - other)) volume := by
    simpa only [ConvolutionExistsAt, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
      (bump.hasCompactSupport_normed (μ := volume)).convolutionExists_right
        (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
        ((hsecondMem row row).locallyIntegrable (by norm_num))
        (bump.continuous_normed (μ := volume)) point
  simp only [weakHessianMollification, convolution_def, weakHessianTrace,
    ContinuousLinearMap.lsmul_apply, smul_eq_mul, Finset.sum_mul]
  exact (integral_finsetSum Finset.univ (fun row _ => hintegrable row)).symm

theorem weak_hessian_energy_le_trace_energy
    (function : SpatialPoint → ℝ) (first : SpatialIndex → SpatialPoint → ℝ)
    (second : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (hfunction : MemLp function 2 volume) (hsupport : HasCompactSupport function)
    (hfirstMem : ∀ row, MemLp (first row) 2 volume)
    (hsecondMem : ∀ row column, MemLp (second row column) 2 volume)
    (hfirst : HasWeakFDerivOn (⊤ : Opens SpatialPoint) function (gradCLM first) volume)
    (hsecond : ∀ row, HasWeakFDerivOn (⊤ : Opens SpatialPoint)
      (first row) (gradCLM (second row)) volume) :
    (∫ point, weakHessianSquare second point) ≤
      ∫ point, weakHessianTrace second point ^ 2 := by
  have htraceMem : MemLp (weakHessianTrace second) 2 volume := by
    change MemLp (∑ row : SpatialIndex, second row row) 2 volume
    exact memLp_finsetSum' Finset.univ (fun row _ => hsecondMem row row)
  have happroximateEnergy (index : ℕ) :
      (∫ point, hessianSquare (weakHessianMollification function index) point) ≤
        ∫ point, weakHessianTrace second point ^ 2 := by
    rw [hessian_energy_eq_laplacian_energy
      (weakHessianMollification_smooth function hfunction index)
      (weakHessianMollification_compact function hsupport index),
      weakHessianMollification_trace function first second hfunction hfirstMem hsecondMem hfirst hsecond]
    exact (right_normed_mollifier_memLp_and_integral_square_le
      (EllipticPdes.mollifier (by norm_num : (0 : ℝ) < 1) index)
      (weakHessianTrace second) htraceMem).2
  have happroximateIntegrable (index : ℕ) :
      Integrable (hessianSquare (weakHessianMollification function index)) volume := by
    change Integrable (fun point => ∑ row : SpatialIndex, ∑ column : SpatialIndex,
      (partialD row (partialD column (weakHessianMollification function index)) point) ^ 2) volume
    apply integrable_finsetSum
    intro row _
    apply integrable_finsetSum
    intro column _
    rw [weakHessianMollification_second function first second hfunction hfirstMem hfirst hsecond]
    exact (right_normed_mollifier_memLp_and_integral_square_le
      (EllipticPdes.mollifier (by norm_num : (0 : ℝ) < 1) index)
      (second column row) (hsecondMem column row)).1.integrable_sq
  have hlimit : ∀ᵐ point ∂volume, Tendsto
      (fun index => hessianSquare (weakHessianMollification function index) point) atTop
      (𝓝 (weakHessianSquare second point)) := by
    have hentries := ae_all_iff.mpr fun row => ae_all_iff.mpr fun column =>
      weakHessianMollification_tendsto_ae (second row column) (hsecondMem row column)
    filter_upwards [hentries] with point hpoint
    simp only [hessianSquare,
      weakHessianMollification_second function first second hfunction hfirstMem hfirst hsecond]
    rw [show weakHessianSquare second point =
      ∑ row : SpatialIndex, ∑ column : SpatialIndex, second column row point ^ 2 by
        unfold weakHessianSquare
        rw [Finset.sum_comm]]
    exact tendsto_finsetSum Finset.univ fun row _ =>
      tendsto_finsetSum Finset.univ fun column _ => (hpoint column row).pow 2
  have hfatou : (∫⁻ point, ENNReal.ofReal (weakHessianSquare second point)) ≤
      liminf (fun index => ∫⁻ point,
        ENNReal.ofReal (hessianSquare (weakHessianMollification function index) point)) atTop := by
    calc
      _ = ∫⁻ point, liminf
          (fun index => ENNReal.ofReal
            (hessianSquare (weakHessianMollification function index) point)) atTop := by
        apply lintegral_congr_ae
        exact hlimit.mono fun point hpoint => (ENNReal.continuous_ofReal.tendsto _ |>.comp hpoint).liminf_eq.symm
      _ ≤ _ := lintegral_liminf_le' fun index =>
        (happroximateIntegrable index).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hbound : (∫⁻ point, ENNReal.ofReal (weakHessianSquare second point)) ≤
      ENNReal.ofReal (∫ point, weakHessianTrace second point ^ 2) := by
    apply hfatou.trans
    apply liminf_le_of_frequently_le'
    apply Filter.Eventually.frequently
    apply Eventually.of_forall
    intro index
    rw [← ofReal_integral_eq_lintegral_ofReal (happroximateIntegrable index)
      (Eventually.of_forall fun point => Finset.sum_nonneg fun row _ =>
        Finset.sum_nonneg fun column _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (happroximateEnergy index)
  have hintegrable : Integrable (weakHessianSquare second) volume := by
    change Integrable (fun point => ∑ row : SpatialIndex, ∑ column : SpatialIndex,
      second row column point ^ 2) volume
    apply integrable_finsetSum
    intro row _
    exact integrable_finsetSum _ fun column _ => (hsecondMem row column).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hintegrable
    (Eventually.of_forall fun point => Finset.sum_nonneg fun row _ =>
      Finset.sum_nonneg fun column _ => sq_nonneg _)] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun point => sq_nonneg _)).mp hbound

end

end JSPPenrose.CompactFlatHessian
