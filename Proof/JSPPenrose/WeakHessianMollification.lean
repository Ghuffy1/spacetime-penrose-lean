module

public import JSPPenrose.CompactCordesL2
public import EllipticPdes.Analysis.Mollifier
public import EllipticPdes.Regularity.MollifyWkInfty

/-! Mollification of the actual weak second derivatives of a compactly supported scalar. -/

@[expose] public section

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators Convolution Topology
open EllipticPdes EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

def weakHessianMollification (function : SpatialPoint → ℝ) (index : ℕ) : SpatialPoint → ℝ :=
  function ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
    (EllipticPdes.mollifier (by norm_num : (0 : ℝ) < 1) index).normed volume

theorem weakLineDeriv_hasWeakPartial
    (function derivative : SpatialPoint → ℝ) (row : SpatialIndex)
    (hweak : HasWeakLineDerivOn (⊤ : Opens SpatialPoint) (spatialDirection row)
      function derivative volume) :
    HasWeakPartial row function derivative := by
  intro test htest hcompact
  have h := hweak.integral_eq htest hcompact (subset_univ _)
  simpa only [partialD, spatialDirection, smul_eq_mul, mul_comm] using h

theorem weakHessianMollification_smooth
    (function : SpatialPoint → ℝ) (hfunction : MemLp function 2 volume) (index : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (weakHessianMollification function index) := by
  exact (EllipticPdes.mollifier (by norm_num : (0 : ℝ) < 1) index).hasCompactSupport_normed
    |>.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (hfunction.locallyIntegrable (by norm_num))
      (EllipticPdes.mollifier (by norm_num : (0 : ℝ) < 1) index).contDiff_normed

theorem weakHessianMollification_compact
    (function : SpatialPoint → ℝ) (hfunction : HasCompactSupport function) (index : ℕ) :
    HasCompactSupport (weakHessianMollification function index) :=
  hfunction.convolution (ContinuousLinearMap.lsmul ℝ ℝ)
    (EllipticPdes.mollifier (by norm_num : (0 : ℝ) < 1) index).hasCompactSupport_normed

theorem weakHessianMollification_partial
    (function : SpatialPoint → ℝ) (first : SpatialIndex → SpatialPoint → ℝ)
    (hfunction : MemLp function 2 volume)
    (hfirst : HasWeakFDerivOn (⊤ : Opens SpatialPoint) function (gradCLM first) volume)
    (index : ℕ) (row : SpatialIndex) :
    partialD row (weakHessianMollification function index) =
      weakHessianMollification (first row) index := by
  have hweak : HasWeakLineDerivOn (⊤ : Opens SpatialPoint) (spatialDirection row)
      function (first row) volume := by
    simpa only [spatialDirection, gradCLM_apply_single] using hfirst (spatialDirection row)
  exact partialD_convolution_eq_of_hasWeakPartial
    (hfunction.locallyIntegrable (by norm_num))
    (weakLineDeriv_hasWeakPartial function (first row) row hweak)
    (EllipticPdes.mollifier (by norm_num : (0 : ℝ) < 1) index).contDiff_normed
    (EllipticPdes.mollifier (by norm_num : (0 : ℝ) < 1) index).hasCompactSupport_normed

theorem weakHessianMollification_second
    (function : SpatialPoint → ℝ) (first : SpatialIndex → SpatialPoint → ℝ)
    (second : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (hfunction : MemLp function 2 volume) (hfirstMem : ∀ row, MemLp (first row) 2 volume)
    (hfirst : HasWeakFDerivOn (⊤ : Opens SpatialPoint) function (gradCLM first) volume)
    (hsecond : ∀ row, HasWeakFDerivOn (⊤ : Opens SpatialPoint)
      (first row) (gradCLM (second row)) volume)
    (index : ℕ) (row column : SpatialIndex) :
    partialD column (partialD row (weakHessianMollification function index)) =
      weakHessianMollification (second row column) index := by
  rw [weakHessianMollification_partial function first hfunction hfirst index row]
  exact weakHessianMollification_partial (first row) (second row)
    (hfirstMem row) (hsecond row) index column

theorem weakHessianMollification_tendsto_ae
    (function : SpatialPoint → ℝ) (hfunction : MemLp function 2 volume) :
    ∀ᵐ point ∂volume, Tendsto (fun index => weakHessianMollification function index point)
      atTop (𝓝 (function point)) := by
  have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (EllipticPdes.tendsto_rOut_mollifier (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall fun index =>
      EllipticPdes.rOut_mollifier_le_two_mul_rIn (E := SpatialPoint)
        (by norm_num : (0 : ℝ) < 1) index)
    (hfunction.locallyIntegrable (by norm_num))
  have hflip (index : ℕ) : weakHessianMollification function index =
      (EllipticPdes.mollifier (by norm_num : (0 : ℝ) < 1) index).normed volume
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] function := by
    funext point
    rw [weakHessianMollification, convolution_eq_swap, convolution_def]
    apply integral_congr_ae
    exact Eventually.of_forall fun other => mul_comm _ _
  simpa only [← hflip] using h

end

end JSPPenrose.CompactFlatHessian
