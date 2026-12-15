import JSPPenrose.AMOuterApproximation

/-! At a free level the nested smooth cuts exhaust the weak trapped region densely from the inside. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

variable {A V K : Set SpatialPoint} {w : SpatialPoint → ℝ}
    {x y a u : SpatialPoint} {t d R r s k l : ℝ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {c : SmoothCoordinateChart M} {D E Z : Set M} {p : M}


variable [T2Space M] {I O H : Set M} {f : M → ℝ} {ν m z ε δ L : ℝ} {n : ℕ}

namespace Approximation
variable (P : Approximation data s l k I O H)

def body (n : ℕ) := filled I O (P.f n) (P.z n)

theorem compact (n : ℕ) : IsCompact (P.body n) := (P.layer n).cut.compact

theorem lower (n : ℕ) :
    supportRegion data s (k - 8 * P.error n) H ⊆ interior (P.body n) :=
  (P.layer n).cut.contains

theorem higher (n : ℕ) :
    P.body n ⊆ supportRegion data s (k - 2 * P.error n) H :=
  (P.layer n).region (by simp)

theorem successive (n : ℕ) : P.body n ⊆ interior (P.body (n+1)) := by
  refine (P.higher n).trans ((supportRegion_mono data s H ?_).trans (P.lower (n+1)))
  rw [P.step]
  linarith [P.positive n]

theorem increasing : Monotone P.body :=
  monotone_nat_of_le_succ fun n => (P.successive n).trans interior_subset

theorem nested {i j : ℕ} (h : i < j) : P.body i ⊆ interior (P.body j) :=
  (P.successive i).trans (interior_mono (P.increasing h))

theorem inc (n : ℕ) : P.body n ⊆ supportRegion data s k H :=
  (P.higher n).trans (supportRegion_mono data s H (by linarith [P.positive n]))

theorem strict (n : ℕ) : P.body n ⊆ interior (supportRegion data s k H) :=
  (P.successive n).trans (interior_mono (P.inc _))

theorem lim_low : Tendsto (fun n => k - 8 * P.error n) atTop (𝓝 k) := by
  simpa only [mul_zero,sub_zero] using (tendsto_const_nhds (x:=k)).sub
    ((tendsto_const_nhds (x:=(8:ℝ))).mul P.vanishes)

theorem exhaust (hf : FreeLevel data s k) :
    closure (⋃ n, interior (P.body n)) = supportRegion data s k H := by
  refine Subset.antisymm (closure_minimal
    (iUnion_subset fun n => interior_subset.trans (P.inc n)) (supportRegion_closed _ _ _ _))
    ((hf _ (P.room.compact le_rfl) (P.room.wall.trans (interior_subset.trans P.room.fits))).trans
      (closure_mono ?_))
  apply iUnion₂_subset
  intro t ht
  obtain ⟨n,hn⟩ := (P.lim_low.eventually (lt_mem_nhds ht)).exists
  exact (supportRegion_mono data s H (le_of_lt hn)).trans
    ((P.lower n).trans (subset_iUnion (fun i => interior (P.body i)) n))

theorem front (n : ℕ) (hp : p ∈ frontier (P.body n)) :
    p ∈ interior (band I O) ∧ P.f n p = P.z n ∧ mvfderiv (I:=𝓡∂ 3) (P.f n) p ≠ 0 ∧
      (∀ᶠ x in 𝓝 p, x ∈ P.body n ↔ P.f n x ≤ P.z n) := by
  obtain ⟨hb,he,hside⟩ := (P.layer n).cut.front hp
  exact ⟨(P.layer n).cut.middle hb he,he,(P.layer n).cut.regular _ hb he,by rwa [he] at hside⟩

end Approximation

end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
