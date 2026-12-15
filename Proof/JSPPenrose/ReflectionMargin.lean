import JSPPenrose.CommonPatchMargin

/-! Under the reflection the metric is fixed and the second fundamental form changes sign. The energy margin and absolute trace are invariant. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M} {c : SmoothCoordinateChart M}
    {f : M → ℝ} {p : M}


open SmoothCoordinateChart

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N] {base : SmoothInitialData N} {g₀ : N → ℝ}
    {e : SmoothCoordinateChart N} {q : N}

open Exterior RestCorrection
variable {altered aux : SmoothInitialData N}
    {s k b μ w a Δ δ : ℝ} {Ω L : Set M} {K H A F U C E : Set N}
    {π₀ : M → N}

variable {J : SheetReflection data}

theorem inverse_sheet_map (J : SheetReflection data) : J.map.symm = J.map := by
  ext z
  exact J.map.injective ((J.map.apply_symm_apply z).trans (J.twice z).symm)

def reflectedPatch (J : SheetReflection data) :
    CommonPatch data (data.affineSecondFundamental (-1) 0) where
  map := J.map.symm.toOpenPartialHomeomorph
  smooth := by
    change ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ J.map.symm univ
    rw [inverse_sheet_map]
    exact J.smooth.contMDiffOn
  back := J.smooth.contMDiffOn
  metric := fun z _ v w => J.metric z v w
  tensor := by
    intro z _ v w
    refine (J.tensor z v w).trans ?_
    change _ = ((-1:ℝ) • data.secondFundamentalForm z + (0:ℝ) • data.metric.inner z) v w
    simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,neg_one_mul,zero_mul,add_zero]

theorem reflected_margin (J : SheetReflection data) (p : M) (hi : (𝓡∂ 3).IsInteriorPoint p) :
    constraintMargin data (J.map p) = constraintMargin data p := by
  exact ((reflectedPatch J).margin (q:=p) (mem_univ _) hi).trans (data.signed_energy_margin .future p)

theorem reflected_trace (J : SheetReflection data) (p : M) :
    traceValue data (J.map p) = -traceValue data p := by
  have h := (reflectedPatch J).trace (q:=p) (mem_univ _)
  refine h.trans ?_
  rw [traceValue,traceValue,data.affineSecondFundamental_trace]
  ring

theorem reflected_budget (J : SheetReflection data) (p : M) (hi : (𝓡∂ 3).IsInteriorPoint p) :
    MarginTrace data a (J.map p) ↔ MarginTrace data a p := by
  change (0 < constraintMargin data (J.map p) ∧
    a * |traceValue data (J.map p)| ≤ constraintMargin data (J.map p) / 4) ↔ _
  rw [reflected_margin J p hi,reflected_trace J p,abs_neg]
  rfl

end JSPPenrose.FixedProfileJet.ExhaustionData
