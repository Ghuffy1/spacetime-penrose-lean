import JSPPenrose.ScaledEnergy
import JSPPenrose.CutTestLimit

/-! The variational solutions and both load terms on one common energy space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ResponseWitnessMeas : MeasurableSpace M := borel M
local instance ResponseWitnessBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open ContinuousIntrinsicMixedLoad
variable [ConnectedSpace M]

abbrev CutEnergy := IntrinsicH1 data (interior A.cut) A.compactInterior

def cutMatrix (i : ℝ × A.Input) (e : A.ResponseEstimates i.1 i.2) :
    ContinuousIntrinsicWeightedCoefficient data (interior A.cut) :=
  { e.coefficient with weight := e.coefficient.weight }

def cutLoad (i : ℝ × A.Input) (e : A.ResponseEstimates i.1 i.2) :
    ContinuousIntrinsicMixedLoad data (interior A.cut) :=
  { A.responseLoad i.1 i.2 e with bulk := (A.responseLoad i.1 i.2 e).bulk }

structure ResponseWitness (i : ℝ × A.Input) where
  e : A.ResponseEstimates i.1 i.2
  u : A.CutEnergy
  weak : ∀ v, (A.cutMatrix i e).form A.compactInterior u v =
    (A.cutLoad i e).functional A.compactInterior v
  rep : (valueMap data A.compactInterior u : M → ℝ) =ᵐ[data.volume.restrict (interior A.cut)]
    (A.nextField i.1 i.2).val.val

def response_witness (i : ℝ × A.Input) : A.ResponseWitness i :=
  Classical.choice (show Nonempty (A.ResponseWitness i) from by
    obtain ⟨_,e,u,h,rep⟩ := (A.solve_spec i.1 (A.decode i.2)).second
    let P := A.input i.1 (A.scalar i.1 i.2).val i.2.val.val
    exact ⟨e,u,(original_cut_functional_iff (dataAt data i.1) P (interior A.cut)
      isOpen_interior (fun x _ => A.geom.interior x) A.compactInterior e u).mp h,rep⟩)

def loadChange (i j : ℝ × A.Input) (a : A.ResponseWitness i) (b : A.ResponseWitness j) :=
  difference (A.cutLoad j b.e) (A.cutLoad i a.e)
    (difference_magnitude_memLp isOpen_interior _ _)

def responseTest (i j : ℝ × A.Input) : A.Field :=
  (A.nextField j.1 j.2).val - (A.nextField i.1 i.2).val

def bulkError (i j : ℝ × A.Input) : ℝ :=
  ∫ x in interior A.cut, A.physicalError i j x * |(A.responseTest i j).val x| ∂data.volume

theorem bulk_error_nonneg (i j : ℝ × A.Input) : 0 ≤ A.bulkError i j :=
  integral_nonneg (fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))

theorem change_rep (i j : ℝ × A.Input) (a : A.ResponseWitness i) (b : A.ResponseWitness j) :
    (valueMap data A.compactInterior (b.u-a.u) : M → ℝ) =ᵐ[data.volume.restrict (interior A.cut)]
      (A.responseTest i j).val := by
  rw [map_sub]
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub (valueMap data A.compactInterior b.u)
    (valueMap data A.compactInterior a.u)),b.rep,a.rep] with x hx hb ha
  exact hx.trans (congrArg₂ (·-·) hb ha)

theorem response_bulk_change (i j : ℝ × A.Input) (a : A.ResponseWitness i) (b : A.ResponseWitness j) :
    |inner ℝ (A.loadChange i j a b).bulkLp (valueMap data A.compactInterior (b.u-a.u))| ≤
      A.bulkError i j := by
  let L := A.loadChange i j a b
  let g := valueMap data A.compactInterior (b.u-a.u)
  have bulk : (L.bulkLp : M → ℝ) =ᵐ[data.volume] L.bulk := L.bulk_memLp.coeFn_toLp
  have cmp : inner ℝ L.bulkLp g =
      ∫ x in interior A.cut, (-A.responseSource j.1 j.2 x - -A.responseSource i.1 i.2 x) *
        g x ∂data.volume := by
    rw [L2.inner_def,← integral_indicator isOpen_interior.measurableSet]
    apply integral_congr_ae
    filter_upwards [bulk] with x hx
    rw [hx,Real.inner_apply]
    let U := interior A.cut
    change (U.indicator (fun y => -A.responseSource j.1 j.2 y) x -
      U.indicator (fun y => -A.responseSource i.1 i.2 y) x) * g x = _
    by_cases hi : x ∈ interior A.cut
    · simp only [U,indicator_of_mem hi]
    simp only [U,indicator_of_notMem hi,sub_zero,zero_mul]
  rw [cmp]
  refine abs_integral_le_integral_abs.trans (le_of_eq (integral_congr_ae ?_))
  filter_upwards [A.change_rep i j a b] with x hx
  change g x = _ at hx
  rw [hx,abs_mul,neg_sub_neg,abs_sub_comm]
  rfl

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
