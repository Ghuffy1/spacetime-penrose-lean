import JSPPenrose.SourceEstimates

/-! Separate estimates for the scalar and vector residuals in terms of their affine or Killing moments. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

variable {T : Type*} {B : T → ℝ}

variable {K : Set E} {F : T → Source} {g : Source}

variable {V : T → I → Source}

theorem weighted_test {a b : T → ℝ} (ha : Size B a) (hb : Size B b)
    (g : Source) (i : I) (n : ℕ) :
    Jet B n (fun r x => (x i * a r - b r) * g x) := by
  have hc : HasCompactSupport (fun x : E => x i * g x) := by
    apply HasCompactSupport.intro (K := tsupport g.fn) g.compact
    intro x hx
    by_contra h
    exact hx (subset_tsupport _ (right_ne_zero_of_mul h))
  have h₁ := size_mul ha ((smooth_component i).mul g.smooth) hc n
  have h₂ := size_mul hb g.smooth g.compact n
  apply (h₁.sub h₂).congr
  intro r x
  ring

theorem Source.residual_jet (g : Source) (hm : Size B (fun r => (F r).total))
    (hv : ∀ i, Size B (fun r => (F r).moment i)) (n : ℕ) :
    Jet B n (fun r => ((F r).remainder g).fn) := by
  have h (i : I) : Jet B (n+1) (fun r => (F r).flux g i) := weighted_test hm (hv i) g i _
  exact (size_mul hm g.smooth g.compact n).add
    (Jet.sum (s := Finset.univ) fun i => (h i).part i)

theorem Source.remainder_jet (g : Source) (hk : IsCompact K)
    (hs : ∀ r, tsupport (F r).fn ⊆ K) (h : Estimate B (fun r => (F r).fn)) (n : ℕ) :
    Jet B n (fun r => ((F r).remainder g).fn) :=
  residual_jet g (total_size hk hs h) (moment_size hk hs h) n

theorem vector_residual_jet (g : Source) (hm : ∀ i, Size B (fun r => (V r i).total))
    (hv : ∀ i j, Size B (fun r => rotation (V r) i j)) (i : I) (n : ℕ) :
    Jet B n (fun r => vectorResidual (V r) g i) :=
  (size_mul (hm i) g.smooth g.compact n).add
    (Jet.sum (s := Finset.univ) fun j => (weighted_test (hm i) (hv i j) g j (n+1)).part j)

end JSPPenrose.RestCorrection
