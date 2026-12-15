import JSPPenrose.AnnularLinearCorrection

/-! The absolute sum of the moments supplies one error scale that is uniform in all tests and tends to zero after multiplication by the radius. -/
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

abbrev TestIndex := (Option I) ⊕ (I × Option I)

def testValue (F : Source) (V : I → Source) : TestIndex → ℝ
  | .inl none => F.total
  | .inl (some i) => F.moment i
  | .inr (i,none) => (V i).total
  | .inr (i,some j) => rotation V i j

def errorSize (F : Source) (V : I → Source) : ℝ :=
  ∑ p, |testValue F V p|

theorem error_bound (F : Source) (V : I → Source) (p : TestIndex) :
    |testValue F V p| ≤ errorSize F V :=
  Finset.single_le_sum (f := fun i => |testValue F V i|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ p)

theorem error_controls {T : Type*} (F : T → Source) (V : T → I → Source) :
    MomentSize (fun r => errorSize (F r) (V r)) F V := by
  have h (p : TestIndex) :
      Size (fun r => errorSize (F r) (V r)) (fun r => testValue (F r) (V r) p) := by
    refine ⟨1,zero_le_one,fun r _ => ?_⟩
    rw [one_mul]
    exact (error_bound _ _ p).trans (le_abs_self _)
  exact ⟨h (.inl none),fun i => h (.inl (some i)),fun i => h (.inr (i,none)),
    fun i j => h (.inr (i,some j))⟩

theorem error_decay {F : ℝ → Source} {V : ℝ → I → Source}
    (h : ∀ p, Tendsto (fun R => R * testValue (F R) (V R) p) atTop (𝓝 0)) :
    Tendsto (fun R => R * errorSize (F R) (V R)) atTop (𝓝 0) := by
  have ht : Tendsto (fun R => ∑ p, |R * testValue (F R) (V R) p|) atTop (𝓝 0) := by
    have h' := tendsto_finsetSum Finset.univ (fun p _ => (h p).abs)
    simpa using h'
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
  simp only [errorSize,Finset.mul_sum,abs_mul,abs_of_nonneg hR]

end JSPPenrose.RestCorrection
