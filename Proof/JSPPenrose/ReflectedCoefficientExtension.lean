module

public import JSPPenrose.ReflectedScalarWeakSolution
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
Extend a coefficient from a compact upper half-ball by composing with the
metric projection onto its closed ball and the half-space folding map.
The extension preserves ellipticity, boundedness, and the mixed-entry
interface condition. Metric projection is nonexpansive.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology NNReal RealInnerProductSpace

namespace JSPPenrose.NeumannReflection

variable {dimension : ℕ}

theorem distance_le_of_variational
    (first second firstProjection secondProjection : CoordinateSpace dimension)
    (hfirst : inner ℝ (first - firstProjection) (secondProjection - firstProjection) ≤ 0)
    (hsecond : inner ℝ (second - secondProjection) (firstProjection - secondProjection) ≤ 0) :
    ‖firstProjection - secondProjection‖ ≤ ‖first - second‖ := by
  have hfirst' : 0 ≤ inner ℝ (first - firstProjection) (firstProjection - secondProjection) := by
    have hneg : secondProjection - firstProjection = -(firstProjection - secondProjection) := by abel
    rw [hneg, inner_neg_right] at hfirst
    linarith
  have hdecompose : inner ℝ (first - second) (firstProjection - secondProjection) =
      inner ℝ (first - firstProjection) (firstProjection - secondProjection) +
        ‖firstProjection - secondProjection‖ ^ 2 -
          inner ℝ (second - secondProjection) (firstProjection - secondProjection) := by
    calc
      inner ℝ (first - second) (firstProjection - secondProjection) =
          inner ℝ ((first - firstProjection) + (firstProjection - secondProjection) -
            (second - secondProjection)) (firstProjection - secondProjection) := by
        congr 1
        abel
      _ = _ := by rw [inner_sub_left, inner_add_left, real_inner_self_eq_norm_sq]
  have hbound := real_inner_le_norm (first - second) (firstProjection - secondProjection)
  have hnorm := norm_nonneg (firstProjection - secondProjection)
  by_cases hzero : ‖firstProjection - secondProjection‖ = 0
  · rw [hzero]
    exact norm_nonneg _
  · have hpositive : 0 < ‖firstProjection - secondProjection‖ := lt_of_le_of_ne hnorm (Ne.symm hzero)
    have hsquare : ‖firstProjection - secondProjection‖ ^ 2 ≤
        ‖first - second‖ * ‖firstProjection - secondProjection‖ := by linarith
    rw [pow_two] at hsquare
    exact (mul_le_mul_iff_left₀ hpositive).mp hsquare

theorem exists_ballProjection (base : CoordinateSpace dimension) (radius : ℝ)
    (hradius : 0 ≤ radius) (point : CoordinateSpace dimension) :
    ∃ projected ∈ Metric.closedBall base radius,
      ∀ other ∈ Metric.closedBall base radius,
        inner ℝ (point - projected) (other - projected) ≤ 0 := by
  obtain ⟨projected, hprojected, hmin⟩ := exists_norm_eq_iInf_of_complete_convex
    ⟨base, Metric.mem_closedBall_self hradius⟩ Metric.isClosed_closedBall.isComplete
    (convex_closedBall base radius) point
  exact ⟨projected, hprojected,
    (norm_eq_iInf_iff_real_inner_le_zero (convex_closedBall base radius) hprojected).mp hmin⟩

def closedBallProjection (base : CoordinateSpace dimension) (radius : ℝ) (hradius : 0 ≤ radius)
    (point : CoordinateSpace dimension) : CoordinateSpace dimension :=
  Classical.choose (exists_ballProjection base radius hradius point)

theorem closedBallProjection_mem (base : CoordinateSpace dimension) (radius : ℝ) (hradius : 0 ≤ radius)
    (point : CoordinateSpace dimension) :
    closedBallProjection base radius hradius point ∈ Metric.closedBall base radius :=
  (Classical.choose_spec (exists_ballProjection base radius hradius point)).1

theorem closedBallProjection_variational (base : CoordinateSpace dimension) (radius : ℝ)
    (hradius : 0 ≤ radius) (point : CoordinateSpace dimension)
    {other : CoordinateSpace dimension} (hother : other ∈ Metric.closedBall base radius) :
    inner ℝ (point - closedBallProjection base radius hradius point)
      (other - closedBallProjection base radius hradius point) ≤ 0 :=
  (Classical.choose_spec (exists_ballProjection base radius hradius point)).2 other hother

theorem closedBallProjection_lipschitzWith (base : CoordinateSpace dimension) (radius : ℝ)
    (hradius : 0 ≤ radius) : LipschitzWith 1 (closedBallProjection base radius hradius) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro first second
  simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
    distance_le_of_variational first second
      (closedBallProjection base radius hradius first) (closedBallProjection base radius hradius second)
      (closedBallProjection_variational base radius hradius first
        (closedBallProjection_mem base radius hradius second))
      (closedBallProjection_variational base radius hradius second
        (closedBallProjection_mem base radius hradius first))

theorem closedBallProjection_eq_self (base : CoordinateSpace dimension) (radius : ℝ)
    (hradius : 0 ≤ radius) {point : CoordinateSpace dimension}
    (hpoint : point ∈ Metric.closedBall base radius) :
    closedBallProjection base radius hradius point = point := by
  have h := closedBallProjection_variational base radius hradius point hpoint
  rw [real_inner_self_eq_norm_sq] at h
  have hnorm : ‖point - closedBallProjection base radius hradius point‖ = 0 := by
    nlinarith [norm_nonneg (point - closedBallProjection base radius hradius point)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm)).symm

theorem closedBallProjection_reflection (normal : Fin dimension)
    (base : CoordinateSpace dimension) (hbase : base normal = 0) (radius : ℝ) (hradius : 0 ≤ radius)
    (point : CoordinateSpace dimension) :
    closedBallProjection base radius hradius (reflection normal point) =
      reflection normal (closedBallProjection base radius hradius point) := by
  let projected := closedBallProjection base radius hradius point
  let reflectedProjected := reflection normal projected
  have hprojected : projected ∈ Metric.closedBall base radius := closedBallProjection_mem ..
  have hreflectedProjected : reflectedProjected ∈ Metric.closedBall base radius := by
    simpa only [Metric.mem_closedBall, reflectedProjected, reflection_dist_center normal base hbase] using hprojected
  have hotherProjection := closedBallProjection_mem base radius hradius (reflection normal point)
  have hvariational : ∀ other ∈ Metric.closedBall base radius,
      inner ℝ (reflection normal point - reflectedProjected) (other - reflectedProjected) ≤ 0 := by
    intro other hother
    have hreflectedOther : reflection normal other ∈ Metric.closedBall base radius := by
      simpa only [Metric.mem_closedBall, reflection_dist_center normal base hbase] using hother
    have h := closedBallProjection_variational base radius hradius point hreflectedOther
    have hequal : inner ℝ (reflection normal point - reflectedProjected) (other - reflectedProjected) =
        inner ℝ (point - projected) (reflection normal other - projected) := by
      change inner ℝ (reflection normal point - reflection normal projected)
        (other - reflection normal projected) = _
      rw [← map_sub]
      have hsecond : other - reflection normal projected =
          reflection normal (reflection normal other - projected) := by simp only [map_sub, reflection_involutive]
      rw [hsecond, (reflection normal).inner_map_map]
    rw [hequal]
    exact h
  have hbound := distance_le_of_variational (reflection normal point) (reflection normal point)
    (closedBallProjection base radius hradius (reflection normal point)) reflectedProjected
    (closedBallProjection_variational base radius hradius (reflection normal point) hreflectedProjected)
    (hvariational _ hotherProjection)
  simpa only [sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] using hbound

theorem closedBallProjection_normal_zero (normal : Fin dimension)
    (base : CoordinateSpace dimension) (hbase : base normal = 0) (radius : ℝ) (hradius : 0 ≤ radius)
    {point : CoordinateSpace dimension} (hpoint : point normal = 0) :
    closedBallProjection base radius hradius point normal = 0 := by
  have h := closedBallProjection_reflection normal base hbase radius hradius point
  rw [reflection_fix_of_normal_zero normal point hpoint] at h
  have hcoordinate := congrArg (fun vector : CoordinateSpace dimension => vector normal) h
  rw [reflection_apply_normal] at hcoordinate
  linarith

def upperHalfBallProjection (normal : Fin dimension) (base : CoordinateSpace dimension)
    (radius : ℝ) (hradius : 0 ≤ radius) : CoordinateSpace dimension → CoordinateSpace dimension :=
  foldUpper normal ∘ closedBallProjection base radius hradius

theorem upperHalfBallProjection_mem (normal : Fin dimension)
    (base : CoordinateSpace dimension) (hbase : base normal = 0) (radius : ℝ) (hradius : 0 ≤ radius)
    (point : CoordinateSpace dimension) :
    upperHalfBallProjection normal base radius hradius point ∈
      Metric.closedBall base radius ∩ {other | 0 ≤ other normal} := by
  refine ⟨?_, foldUpper_nonneg normal _⟩
  have h := closedBallProjection_mem base radius hradius point
  change foldUpper normal (closedBallProjection base radius hradius point) ∈ _
  by_cases hnonnegative : 0 ≤ closedBallProjection base radius hradius point normal
  · simpa only [foldUpper, ite_eq_left hnonnegative] using h
  · simpa only [foldUpper, ite_eq_right hnonnegative, Metric.mem_closedBall,
      reflection_dist_center normal base hbase] using h

theorem upperHalfBallProjection_lipschitzWith (normal : Fin dimension)
    (base : CoordinateSpace dimension) (radius : ℝ) (hradius : 0 ≤ radius) :
    LipschitzWith 1 (upperHalfBallProjection normal base radius hradius) := by
  simpa only [one_mul, upperHalfBallProjection] using
    (foldUpper_lipschitzWith normal).comp (closedBallProjection_lipschitzWith base radius hradius)

theorem upperHalfBallProjection_eq_self (normal : Fin dimension)
    (base : CoordinateSpace dimension) (radius : ℝ) (hradius : 0 ≤ radius)
    {point : CoordinateSpace dimension}
    (hpoint : point ∈ Metric.closedBall base radius ∩ {other | 0 ≤ other normal}) :
    upperHalfBallProjection normal base radius hradius point = point := by
  have hnonnegative : 0 ≤ point normal := hpoint.2
  simp only [upperHalfBallProjection, Function.comp_apply,
    closedBallProjection_eq_self base radius hradius hpoint.1, foldUpper, ite_eq_left hnonnegative]

theorem upperHalfBallProjection_normal_zero (normal : Fin dimension)
    (base : CoordinateSpace dimension) (hbase : base normal = 0) (radius : ℝ) (hradius : 0 ≤ radius)
    {point : CoordinateSpace dimension} (hpoint : point normal = 0) :
    upperHalfBallProjection normal base radius hradius point normal = 0 := by
  simp only [upperHalfBallProjection, Function.comp_apply, foldUpper_apply, ite_true,
    closedBallProjection_normal_zero normal base hbase radius hradius hpoint, abs_zero]

/-- A continuous coefficient on the compact half-ball extends by metric projection.
The Lipschitz assumption concerns the original entries only on that half-ball. -/
theorem exists_global_upper_coefficient_extension
    (normal : Fin dimension) (base : CoordinateSpace dimension) (hbase : base normal = 0)
    (radius : ℝ) (hradius : 0 ≤ radius)
    (matrix : CoordinateSpace dimension → Fin dimension → Fin dimension → ℝ)
    (lipschitz : ℝ≥0)
    (hregular : ∀ row column, LipschitzOnWith lipschitz (fun point => matrix point row column)
      (Metric.closedBall base radius ∩ {point | 0 ≤ point normal}))
    (ellipticity bound : ℝ)
    (hentries : ∀ point ∈ Metric.closedBall base radius ∩ {point | 0 ≤ point normal},
      ∀ row column, |matrix point row column| ≤ bound)
    (helliptic : ∀ point ∈ Metric.closedBall base radius ∩ {point | 0 ≤ point normal},
      ∀ vector : Fin dimension → ℝ, ellipticity * ∑ row, vector row ^ 2 ≤
        ∑ row, ∑ column, matrix point row column * vector row * vector column)
    (hmixed : ∀ row column, ¬(row = normal ↔ column = normal) →
      ∀ point ∈ Metric.closedBall base radius, point normal = 0 → matrix point row column = 0) :
    ∃ extension : CoordinateSpace dimension → Fin dimension → Fin dimension → ℝ,
      (∀ point ∈ Metric.closedBall base radius ∩ {point | 0 ≤ point normal},
        extension point = matrix point) ∧
      (∀ row column, LipschitzWith lipschitz (fun point => extension point row column)) ∧
      (∀ point, ∀ row column, |extension point row column| ≤ bound) ∧
      (∀ point, ∀ vector : Fin dimension → ℝ, ellipticity * ∑ row, vector row ^ 2 ≤
        ∑ row, ∑ column, extension point row column * vector row * vector column) ∧
      (∀ row column, ¬(row = normal ↔ column = normal) →
        ∀ point, point normal = 0 → extension point row column = 0) := by
  let projection := upperHalfBallProjection normal base radius hradius
  let extension := fun point => matrix (projection point)
  have hprojection (point : CoordinateSpace dimension) :
      projection point ∈ Metric.closedBall base radius ∩ {point | 0 ≤ point normal} :=
    upperHalfBallProjection_mem normal base hbase radius hradius point
  refine ⟨extension, ?_, ?_, ?_, ?_, ?_⟩
  · intro point hpoint
    change matrix (projection point) = matrix point
    rw [show projection point = point from
      upperHalfBallProjection_eq_self normal base radius hradius hpoint]
  · intro row column
    have h := (hregular row column).comp
      ((upperHalfBallProjection_lipschitzWith normal base radius hradius).lipschitzOnWith (s := Set.univ))
      (fun point _ => hprojection point)
    simpa only [mul_one, extension, projection, Function.comp_def] using lipschitzOnWith_univ.mp h
  · intro point row column
    exact hentries _ (hprojection point) row column
  · intro point vector
    exact helliptic _ (hprojection point) vector
  · intro row column hparity point hpoint
    exact hmixed row column hparity _ (hprojection point).1
      (upperHalfBallProjection_normal_zero normal base hbase radius hradius hpoint)

/-- The compact C1 regularity assumption yields a common finite entrywise
Lipschitz bound before the extension or any scalar solution is chosen. -/
theorem exists_entry_lipschitz_of_contDiffOn_halfBall
    (normal : Fin dimension) (base : CoordinateSpace dimension)
    (radius : ℝ)
    (matrix : CoordinateSpace dimension → Fin dimension → Fin dimension → ℝ)
    (hregular : ∀ row column, ContDiffOn ℝ 1 (fun point => matrix point row column)
      (Metric.closedBall base radius ∩ {point | 0 ≤ point normal})) :
    ∃ lipschitz : ℝ≥0, ∀ row column,
      LipschitzOnWith lipschitz (fun point => matrix point row column)
        (Metric.closedBall base radius ∩ {point | 0 ≤ point normal}) := by
  have hconvex : Convex ℝ (Metric.closedBall base radius ∩ {point | 0 ≤ point normal}) :=
    (convex_closedBall base radius).inter
      ((convex_Ici (0 : ℝ)).linear_preimage (EuclideanSpace.proj normal).toLinearMap)
  have hcompact : IsCompact (Metric.closedBall base radius ∩ {point | 0 ≤ point normal}) :=
    (isCompact_closedBall base radius).inter_right
      (isClosed_le continuous_const (EuclideanSpace.proj normal).continuous)
  have hbounds : ∀ pair : Fin dimension × Fin dimension, ∃ constant : ℝ≥0,
      LipschitzOnWith constant (fun point => matrix point pair.1 pair.2)
        (Metric.closedBall base radius ∩ {point | 0 ≤ point normal}) := fun pair =>
    (hregular pair.1 pair.2).exists_lipschitzOnWith one_ne_zero hconvex hcompact
  choose bound hbound using hbounds
  refine ⟨∑ pair, bound pair, fun row column => ?_⟩
  apply (hbound (row, column)).weaken
  exact Finset.single_le_sum (fun pair _ => bot_le) (Finset.mem_univ (row, column))

end JSPPenrose.NeumannReflection
