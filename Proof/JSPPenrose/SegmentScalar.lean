import JSPPenrose.SegmentMoment

/-! Euclidean linearized constraints in trace-reversed variables and a compact symmetric scalar inverse on a convex set. -/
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

abbrev Field := I → I → E → ℝ

def traceFlat (A : Field) (y : E) : ℝ := ∑ i, A i i y

def traceChange (c : ℝ) (A : Field) (i j : I) (y : E) : ℝ :=
  A i j y - if i = j then c * traceFlat A y else 0

def doubleDiv (A : Field) (y : E) : ℝ := ∑ i, ∑ j, ∂ₑ i (∂ₑ j (A i j)) y

def linearScalar (H : Field) : E → ℝ := doubleDiv (traceChange 1 H)

def linearMomentum (H : Field) (i : I) (y : E) : ℝ :=
  ∑ j, ∂ₑ j (traceChange 1 H i j) y

def Symmetric (A : Field) : Prop := ∀ i j, A i j = A j i

def Localized (A : Field) (K : Set E) : Prop := ∀ i j, tsupport (A i j) ⊆ K

def Regular (A : Field) : Prop := ∀ i j, ContDiff ℝ ∞ (A i j)

theorem trace_cancel (A : Field) : traceChange 1 (traceChange (1/2) A) = A := by
  funext i j y
  by_cases h : i = j
  · simp [traceChange,h,traceFlat,Fin.sum_univ_three]
    ring
  · simp [traceChange,h]

theorem Symmetric.trace {A : Field} (h : Symmetric A) (c : ℝ) :
    Symmetric (traceChange c A) := by
  intro i j
  funext y
  simp only [traceChange,h i j,eq_comm (a := i) (b := j)]

theorem Regular.trace {A : Field} (h : Regular A) (c : ℝ) :
    Regular (traceChange c A) := by
  have ht : ContDiff ℝ ∞ (traceFlat A) := ContDiff.sum fun i _ => h i i
  intro i j
  unfold traceChange
  by_cases hij : i = j
  · simp only [hij,↓reduceIte]
    exact (h j j).sub (contDiff_const.mul ht)
  · simp only [hij,↓reduceIte,sub_zero]
    exact h i j

theorem Localized.trace {A : Field} {K : Set E} (h : Localized A K) (hk : IsClosed K) (c : ℝ) :
    Localized (traceChange c A) K := by
  intro i j
  refine closure_minimal ?_ hk
  intro y hy
  by_contra hn
  have e (a b : I) : A a b y = 0 := by
    by_contra hh
    exact hn (h a b (subset_tsupport _ hh))
  apply hy
  simp [traceChange,traceFlat,e]

variable (f g : Source)

theorem Source.stress_regular : Regular (f.joint g).stress :=
  (f.joint g).stress_smooth

theorem Source.stress_symmetric : Symmetric (f.joint g).stress :=
  (f.joint g).stress_symmetric

theorem Source.stress_local {K : Set E} (hc : IsClosed K) (hk : Convex ℝ K)
    (hf : tsupport f.fn ⊆ K) (hg : tsupport g.fn ⊆ K) :
    Localized (f.joint g).stress K := fun i j =>
  closure_minimal ((f.joint g).stress_support (f.onPairs g hf hg) hk i j) hc

def Source.correction : Field := traceChange (1/2) (f.joint g).stress

theorem Source.linear_correction (h : g.total = 1) (y : E) :
    linearScalar (f.correction g) y = f y - f.remainder g y := by
  rw [linearScalar,correction,trace_cancel]
  exact f.local_inverse g h y

theorem Source.scalar_inverse {K : Set E} (hc : IsClosed K) (hk : Convex ℝ K)
    (hf : tsupport f.fn ⊆ K) (hg : tsupport g.fn ⊆ K)
    (h : g.total = 1) (hm : f.total = 0) (hv : ∀ i, f.moment i = 0) :
    Regular (f.correction g) ∧ Symmetric (f.correction g) ∧
      Localized (f.correction g) K ∧ linearScalar (f.correction g) = f.fn := by
  refine ⟨(f.stress_regular g).trace _,(f.stress_symmetric g).trace _,
    (f.stress_local g hc hk hf hg).trace hc _,?_⟩
  funext y
  rw [f.linear_correction g h,f.remainder_zero g hm hv,sub_zero]

end JSPPenrose.RestCorrection
