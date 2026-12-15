module

public import JSPPenrose.InteriorHigherComposition
public import EllipticPdes.Regularity.IteratedSum

/-!
Local finite-order Hk classes form an algebra and are closed under smooth
compact-range scalar composition. This packages the nested radii used by
the product and chain proofs. The source constructor expands the actual
finite quadratic expression and derives source regularity through the
positive square-root chain rule.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff NNReal ENNReal

namespace JSPPenrose.InteriorSobolevAlgebra

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding


/-- A scalar field has Hk regularity on every strictly smaller ball. -/
def LocalBallHk (base : SpatialPoint) (outerRadius : ℝ)
    (order : ℕ) (function : SpatialPoint → ℝ) : Prop :=
  ∀ radius, 0 < radius → radius < outerRadius →
    ∃ hmem : MemLp function 2 (volume.restrict (ball base radius)),
      Nonempty (HasIteratedWeakDerivOn (ball base radius) order (hmem.toLp function))

namespace LocalBallHk

variable {base : SpatialPoint} {outerRadius : ℝ} {order : ℕ}

private theorem transfer_class
    {region : Set SpatialPoint} (function : SpatialPoint → ℝ) (value : L2D region)
    (hvalue : value =ᵐ[volume.restrict region] function)
    (hregular : Nonempty (HasIteratedWeakDerivOn region order value)) :
    ∃ hmem : MemLp function 2 (volume.restrict region),
      Nonempty (HasIteratedWeakDerivOn region order (hmem.toLp function)) := by
  have hmem : MemLp function 2 (volume.restrict region) := (Lp.memLp value).ae_eq hvalue
  have hequal : value = hmem.toLp function := Lp.ext (hvalue.trans hmem.coeFn_toLp.symm)
  exact ⟨hmem, ⟨(Classical.choice hregular).congr hequal⟩⟩

theorem add {first second : SpatialPoint → ℝ}
    (hfirst : LocalBallHk base outerRadius order first)
    (hsecond : LocalBallHk base outerRadius order second) :
    LocalBallHk base outerRadius order (fun point => first point + second point) := by
  intro radius hradius houter
  obtain ⟨hfirstMem, hfirstFamily⟩ := hfirst radius hradius houter
  obtain ⟨hsecondMem, hsecondFamily⟩ := hsecond radius hradius houter
  let value := hfirstMem.toLp first + hsecondMem.toLp second
  have hvalue : value =ᵐ[volume.restrict (ball base radius)]
      (fun point => first point + second point) := by
    filter_upwards [Lp.coeFn_add (hfirstMem.toLp first) (hsecondMem.toLp second),
      hfirstMem.coeFn_toLp, hsecondMem.coeFn_toLp] with point hadd hf hs
    rw [hadd, Pi.add_apply, hf, hs]
  exact transfer_class _ value hvalue
    ⟨(Classical.choice hfirstFamily).add (Classical.choice hsecondFamily)⟩

theorem mul {first second : SpatialPoint → ℝ}
    (hfirst : LocalBallHk base outerRadius (order + 2) first)
    (hsecond : LocalBallHk base outerRadius (order + 2) second) :
    LocalBallHk base outerRadius (order + 2) (fun point => first point * second point) := by
  intro radius hradius houter
  let middle := (radius + outerRadius) / 2
  have hmiddle : radius < middle := by dsimp only [middle]; linarith
  have hmiddleOuter : middle < outerRadius := by dsimp only [middle]; linarith
  obtain ⟨hfirstMem, hfirstFamily⟩ := hfirst middle (hradius.trans hmiddle) hmiddleOuter
  obtain ⟨hsecondMem, hsecondFamily⟩ := hsecond middle (hradius.trans hmiddle) hmiddleOuter
  obtain ⟨product, hproduct, hproductRegular⟩ := product_of_ball_Hk order base hradius hmiddle
    (hfirstMem.toLp first) (hsecondMem.toLp second) (Classical.choice hfirstFamily) (Classical.choice hsecondFamily)
  have hsubset : ball base radius ⊆ ball base middle :=
    ball_subset_ball hmiddle.le
  have hvalue : product =ᵐ[volume.restrict (ball base radius)]
      (fun point => first point * second point) := by
    filter_upwards [hproduct, ae_restrict_of_ae_restrict_of_subset hsubset hfirstMem.coeFn_toLp,
      ae_restrict_of_ae_restrict_of_subset hsubset hsecondMem.coeFn_toLp] with point hp hf hs
    rw [hp, hf, hs]
  exact transfer_class _ product hvalue hproductRegular

theorem finite_sum {I : Type*} (indices : Finset I) (functions : I → SpatialPoint → ℝ)
    (hfunctions : ∀ index ∈ indices, LocalBallHk base outerRadius order (functions index)) :
    LocalBallHk base outerRadius order (fun point => ∑ index ∈ indices, functions index point) := by
  classical
  induction indices using Finset.induction_on with
  | empty =>
    intro radius hradius houter
    have hzero : MemLp (fun _ : SpatialPoint => (0 : ℝ)) 2
        (volume.restrict (ball base radius)) := MemLp.zero
    refine ⟨by simpa only [Finset.sum_empty] using hzero, ?_⟩
    let zeroFamily : HasIteratedWeakDerivOn (ball base radius) order
        (0 : L2D (ball base radius)) := {
      D := fun _ => 0
      D_nil := rfl
      D_step := fun _ _ _ => HasWeakDerivOn.zero
    }
    have hequal : (0 : L2D (ball base radius)) = hzero.toLp (fun _ => 0) :=
      Lp.ext ((Lp.coeFn_zero _ _ _).trans hzero.coeFn_toLp.symm)
    exact ⟨by simpa only [Finset.sum_empty] using zeroFamily.congr hequal⟩
  | @insert index indices hnotmem ih =>
    have hfirst := hfunctions index (Finset.mem_insert_self index indices)
    have hrest := ih (fun other hp => hfunctions other (Finset.mem_insert_of_mem hp))
    have hsum := hfirst.add hrest
    simpa only [Finset.sum_insert hnotmem] using hsum

theorem composition {function : SpatialPoint → ℝ}
    (hfunction : LocalBallHk base outerRadius (order + 2) function)
    (scalarMap : ℝ → ℝ) {lower upper : ℝ} {domain : Set ℝ}
    (hdomain : IsOpen domain) (hinterval : Icc lower upper ⊆ domain)
    (hsmooth : ContDiffOn ℝ ∞ scalarMap domain)
    (hvalues : ∀ᵐ point ∂volume.restrict (ball base outerRadius),
      function point ∈ Icc lower upper) :
    LocalBallHk base outerRadius (order + 2) (fun point => scalarMap (function point)) := by
  intro radius hradius houter
  let middle := (radius + outerRadius) / 2
  have hmiddle : radius < middle := by dsimp only [middle]; linarith
  have hmiddleOuter : middle < outerRadius := by dsimp only [middle]; linarith
  obtain ⟨hmem, hfamily⟩ := hfunction middle (hradius.trans hmiddle) hmiddleOuter
  have hsubset : ball base middle ⊆ ball base outerRadius :=
    ball_subset_ball hmiddleOuter.le
  have hvalueBound : ∀ᵐ point ∂volume.restrict (ball base middle),
      hmem.toLp function point ∈ Icc lower upper := by
    filter_upwards [hmem.coeFn_toLp, ae_restrict_of_ae_restrict_of_subset hsubset hvalues] with point hm hv
    rwa [hm]
  obtain ⟨value, hvalue, hregular⟩ := composition_of_ball_Hk order base hradius hmiddle
    (hmem.toLp function) (Classical.choice hfamily) scalarMap hdomain hinterval hsmooth hvalueBound
  have hsmall : ball base radius ⊆ ball base middle :=
    ball_subset_ball hmiddle.le
  apply transfer_class _ value ?_ hregular
  filter_upwards [hvalue, ae_restrict_of_ae_restrict_of_subset hsmall hmem.coeFn_toLp] with point hv hm
  rw [hv, hm]

end LocalBallHk

/-- The positive regularized quadratic expression has the same local weak
order as its coefficient and vector fields. -/
theorem regularized_quadratic_source_local_Hk
    (order : ℕ) (base : SpatialPoint)
    (outerRadius : ℝ) {I : Type*} [Fintype I]
    (coefficient : I → I → SpatialPoint → ℝ) (vector : I → SpatialPoint → ℝ)
    (regularizer weight forcing : SpatialPoint → ℝ)
    (hcoefficient : ∀ first second, LocalBallHk base outerRadius (order + 2) (coefficient first second))
    (hvector : ∀ index, LocalBallHk base outerRadius (order + 2) (vector index))
    (hregularizer : LocalBallHk base outerRadius (order + 2) regularizer)
    (hweight : LocalBallHk base outerRadius (order + 2) weight)
    (hforcing : LocalBallHk base outerRadius (order + 2) forcing)
    {lower upper : ℝ} (hlower : 0 < lower)
    (hvalues : ∀ᵐ point ∂volume.restrict (ball base outerRadius),
      (∑ first, ∑ second, coefficient first second point * vector first point * vector second point) +
        regularizer point ^ 2 ∈ Icc lower upper) :
    LocalBallHk base outerRadius (order + 2)
      (fun point => weight point * Real.sqrt
        ((∑ first, ∑ second, coefficient first second point * vector first point * vector second point) +
          regularizer point ^ 2) + forcing point) := by
  classical
  have hterm (first second : I) := ((hcoefficient first second).mul (hvector first)).mul (hvector second)
  have hsum := LocalBallHk.finite_sum Finset.univ
    (fun first point => ∑ second : I, coefficient first second point * vector first point * vector second point)
    (fun first _ => LocalBallHk.finite_sum Finset.univ
      (fun second point => coefficient first second point * vector first point * vector second point)
      (fun second _ => hterm first second))
  have hsquare := (hregularizer.mul hregularizer)
  have hsquare' : LocalBallHk base outerRadius (order + 2)
      (fun point => regularizer point ^ 2) := by simpa only [pow_two] using hsquare
  have hradicand := hsum.add hsquare'
  have hsqrt : LocalBallHk base outerRadius (order + 2)
      (fun point => Real.sqrt ((∑ first, ∑ second,
        coefficient first second point * vector first point * vector second point) + regularizer point ^ 2)) :=
    hradicand.composition Real.sqrt isOpen_Ioi
      (fun value hv => hlower.trans_le hv.1)
      (fun value hv => (Real.contDiffAt_sqrt hv.ne').contDiffWithinAt) hvalues
  exact (hweight.mul hsqrt).add hforcing

end JSPPenrose.InteriorSobolevAlgebra
