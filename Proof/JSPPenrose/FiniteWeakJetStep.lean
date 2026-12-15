module

public import JSPPenrose.FiniteJetForcing
public import JSPPenrose.FiniteJetHolder
public import JSPPenrose.FiniteWordRegularity
public import JSPPenrose.LinearHolderStep
public import Mathlib.Data.Fintype.Lattice

/-!
A finite regularity step preserves actual weak equations for every word.
The original scalar and principal coefficient remain fixed as the ball
shrinks and the word length increases by one.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.FiniteJetCalculus

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff NNReal Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open NonlinearEvans

structure WeakJetData (order : ℕ) (scalar : SpatialPoint → ℝ)
    (principal : Jet 1 → SpatialPoint →L[ℝ] SpatialPoint)
    (forcing : SpatialIndex → Jet 1 → SpatialPoint)
    (center : SpatialPoint) (radius : ℝ) where
  radius_pos : 0 < radius
  scalar_regular : ∀ point ∈ closedBall center radius, ContDiffAt ℝ (order + 2 : ℕ) scalar point
  exponent : ℝ≥0
  exponent_pos : 0 < exponent
  exponent_le_one : exponent ≤ 1
  rowConstant : Word (order + 1) → ℝ≥0
  row_holder : ∀ word, HolderOnWith (rowConstant word) exponent
    (gradient (wordPartial (order + 1) word scalar)) (closedBall center radius)
  graph : Word (order + 1) → H1amb (ball center radius)
  graph_mem : ∀ word, graph word ∈ W12 (ball center radius)
  graph_value : ∀ word, (graph word 0 : SpatialPoint → ℝ)
    =ᵐ[volume.restrict (ball center radius)] wordPartial (order + 1) word scalar
  source : Word (order + 1) → Lp SpatialPoint 2 (volume.restrict (ball center radius))
  flux : Word (order + 1) → Lp SpatialPoint 2 (volume.restrict (ball center radius))
  source_eq : ∀ word, (source word : SpatialPoint → SpatialPoint)
    =ᵐ[volume.restrict (ball center radius)]
      forcingLift order principal forcing word ∘ jetOf (order + 1) scalar
  flux_eq : ∀ word, (flux word : SpatialPoint → SpatialPoint)
    =ᵐ[volume.restrict (ball center radius)] fun point =>
      principal (jetOf 1 scalar point)
        (vectorOfClasses (fun index => graph word index.succ) point) - source word point
  equation : ∀ word, ∀ test : H01 (ball center radius),
    inner ℝ (flux word) (vectorOfClasses (fun index => (test : H1amb _) index.succ)) = 0

private theorem formula_comp_jet_C1
    {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    (order : ℕ) (formula : Jet order → Target) (region : Set SpatialPoint)
    (hregion : IsOpen region) (hformula : ContDiffOn ℝ ∞ formula (jetDomain order region))
    (scalar : SpatialPoint → ℝ) (point : SpatialPoint) (hpoint : point ∈ region)
    (hscalar : ContDiffAt ℝ (order + 1 : ℕ) scalar point) :
    ContDiffAt ℝ 1 (formula ∘ jetOf order scalar) point := by
  have hjet : jetOf order scalar point ∈ jetDomain order region := by
    simpa only [jetDomain, Set.mem_preimage, basePoint_jetOf] using hpoint
  have hformulaAt := hformula.contDiffAt ((jetDomain_isOpen order hregion).mem_nhds hjet)
  exact (hformulaAt.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp point
    (jetOf_contDiffAt order 1 scalar point (by simpa only [Nat.add_comm] using hscalar))

theorem WeakJetData.exists_successor (order : ℕ) (scalar : SpatialPoint → ℝ)
    (principal : Jet 1 → SpatialPoint →L[ℝ] SpatialPoint)
    (forcing : SpatialIndex → Jet 1 → SpatialPoint)
    (region : Set SpatialPoint) (hregion : IsOpen region)
    (hprincipal : ContDiffOn ℝ ∞ principal (jetDomain 1 region))
    (hforcing : ∀ direction, ContDiffOn ℝ ∞ (forcing direction) (jetDomain 1 region))
    (hsymmetric : ∀ point ∈ region,
      (principal (jetOf 1 scalar point) : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric)
    (hpositive : ∀ point ∈ region, ∀ vector : SpatialPoint, vector ≠ 0 →
      0 < inner ℝ (principal (jetOf 1 scalar point) vector) vector)
    (center : SpatialPoint) (radius : ℝ)
    (data : WeakJetData order scalar principal forcing center radius)
    (hclosed : closedBall center radius ⊆ region) :
    ∃ nextRadius > (0 : ℝ), nextRadius < radius ∧
      Nonempty (WeakJetData (order + 1) scalar principal forcing center nextRadius) := by
  classical
  let coefficient := principal ∘ jetOf 1 scalar
  let sourceField := fun word : Word (order + 1) =>
    forcingLift order principal forcing word ∘ jetOf (order + 1) scalar
  let childSource := fun word : Word (order + 2) =>
    forcingLift (order + 1) principal forcing word ∘ jetOf (order + 2) scalar
  have hcoefficient (point : SpatialPoint) (hp : point ∈ closedBall center radius) :
      ContDiffAt ℝ 1 coefficient point := by
    apply formula_comp_jet_C1 1 principal region hregion hprincipal scalar point (hclosed hp)
    exact (data.scalar_regular point hp).of_le
      (by exact_mod_cast (show 2 ≤ order + 2 by omega))
  have hsource (word : Word (order + 1)) (point : SpatialPoint)
      (hp : point ∈ closedBall center radius) : ContDiffAt ℝ 1 (sourceField word) point := by
    exact formula_comp_jet_C1 (order + 1) _ region hregion
      (forcingLift_contDiffOn order principal forcing region hregion hprincipal hforcing word)
      scalar point (hclosed hp) (data.scalar_regular point hp)
  have hcoefficientContinuous : ContinuousOn coefficient (closedBall center radius) :=
    fun point hp => (hcoefficient point hp).continuousAt.continuousWithinAt
  obtain ⟨coefficientBound, hbound⟩ :=
    (isCompact_closedBall center radius).exists_bound_of_continuousOn hcoefficientContinuous
  have hnonnegative (point : SpatialPoint) (hp : point ∈ closedBall center radius)
      (vector : SpatialPoint) : 0 * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient point vector) vector := by
    by_cases hzero : vector = 0
    · simp [hzero]
    · simpa only [zero_mul] using! (hpositive point (hclosed hp) vector hzero).le
  let fields : Jet (order + 2) →
      (SpatialPoint →L[ℝ] SpatialPoint) × (Word (order + 2) → SpatialPoint) :=
    fun jet => (principalLift (order + 1) principal jet,
      fun word => forcingLift (order + 1) principal forcing word jet)
  have hfields : ContDiffOn ℝ ∞ fields (jetDomain (order + 2) region) :=
    (principalLift_contDiffOn (order + 1) principal region hprincipal).prodMk
      (contDiffOn_pi.mpr fun word =>
        forcingLift_contDiffOn (order + 1) principal forcing region hregion hprincipal hforcing word)
  have hscalarBall : ContDiffOn ℝ (order + 2 : ℕ) scalar (ball center radius) :=
    fun point hp => (data.scalar_regular point (ball_subset_closedBall hp)).contDiffWithinAt
  have hfieldsBall : ContDiffOn ℝ ∞ fields (jetDomain (order + 2) (ball center radius)) :=
    hfields.mono (fun jet hj => hclosed (ball_subset_closedBall hj))
  obtain ⟨workingRadius, hworkingPositive, hworkingSmall, hworkingClosed, fieldsConstant, hfieldsHolder⟩ :=
    exists_smooth_jet_composition_holder_closedBall (order + 1) scalar center radius data.radius_pos
      (ball center radius) isOpen_ball (mem_ball_self data.radius_pos) hscalarBall data.rowConstant
      data.exponent data.exponent_pos data.exponent_le_one
      (fun word => (data.row_holder word).mono ball_subset_closedBall) fields hfieldsBall
  have hworkingParent : closedBall center workingRadius ⊆ closedBall center radius :=
    fun point hp => ball_subset_closedBall (hworkingClosed hp)
  have hfieldsActual (point : SpatialPoint) : fields (jetOf (order + 2) scalar point) =
      (coefficient point, fun word => childSource word point) := by
    simp only [fields, coefficient, childSource, Function.comp_apply, principalLift_jetOf]
  have hprincipalHolder : HolderOnWith fieldsConstant data.exponent coefficient
      (closedBall center workingRadius) := by
    simpa only [Real.toNNReal_coe] using
      (CompactFlatHessian.holderOnWith_of_real_distance_bound (fieldsConstant : ℝ)
        fieldsConstant.coe_nonneg data.exponent (fun first hfirst second hsecond => by
          have h := hfieldsHolder.dist_le hfirst hsecond
          change dist (fields (jetOf (order + 2) scalar first))
            (fields (jetOf (order + 2) scalar second)) ≤ _ at h
          rw [hfieldsActual first, hfieldsActual second, Prod.dist_eq] at h
          exact (le_max_left _ _).trans h))
  have hchildHolder (word : Word (order + 2)) : HolderOnWith fieldsConstant data.exponent
      (childSource word) (closedBall center workingRadius) := by
    simpa only [Real.toNNReal_coe] using
      (CompactFlatHessian.holderOnWith_of_real_distance_bound (fieldsConstant : ℝ)
        fieldsConstant.coe_nonneg data.exponent (fun first hfirst second hsecond => by
          have h := hfieldsHolder.dist_le hfirst hsecond
          change dist (fields (jetOf (order + 2) scalar first))
            (fields (jetOf (order + 2) scalar second)) ≤ _ at h
          rw [hfieldsActual first, hfieldsActual second, Prod.dist_eq] at h
          exact (dist_le_pi_dist (fun word => childSource word first)
            (fun word => childSource word second) word).trans ((le_max_right _ _).trans h)))
  have hrecurrence (word : Word (order + 1)) (direction : SpatialIndex)
      (point : SpatialPoint) (hp : point ∈ closedBall center radius) :
      childSource (Fin.cons direction word) point =
        linearDifferentiatedForcing coefficient (sourceField word)
          (wordPartial (order + 1) word scalar) direction point :=
    forcingLift_jetOf_cons order principal forcing region hregion hprincipal hforcing
      direction word scalar point (hclosed hp) (data.scalar_regular point hp)
  have hstep (word : Word (order + 1)) :
      ∃ childRadius > (0 : ℝ), childRadius < workingRadius ∧
        (∀ point ∈ closedBall center childRadius,
          ContDiffAt ℝ 2 (wordPartial (order + 1) word scalar) point) ∧
        ∃ childExponent : ℝ≥0, 0 < childExponent ∧ childExponent ≤ 1 ∧
          (∀ direction : SpatialIndex, ∃ constant : ℝ≥0,
            HolderOnWith constant childExponent
              (gradient (wordPartial (order + 2) (Fin.cons direction word) scalar))
                (closedBall center childRadius)) ∧
          ∃ childGraph : SpatialIndex → H1amb (ball center childRadius),
            (∀ direction, childGraph direction ∈ W12 (ball center childRadius) ∧
              (childGraph direction 0 : SpatialPoint → ℝ)
                =ᵐ[volume.restrict (ball center childRadius)]
                  wordPartial (order + 2) (Fin.cons direction word) scalar) ∧
            ∃ childForcing childFlux : SpatialIndex → Lp SpatialPoint 2 (volume.restrict (ball center childRadius)),
              ∀ direction,
                childForcing direction =ᵐ[volume.restrict (ball center childRadius)]
                  childSource (Fin.cons direction word) ∧
                childFlux direction =ᵐ[volume.restrict (ball center childRadius)] (fun point =>
                  coefficient point (vectorOfClasses (fun index => childGraph direction index.succ) point) -
                    childForcing direction point) ∧
                ∀ test : H01 (ball center childRadius), inner ℝ (childFlux direction)
                  (vectorOfClasses (fun index => (test : H1amb _) index.succ)) = 0 := by
    have hsubset : ball center workingRadius ⊆ ball center radius :=
      ball_subset_ball hworkingSmall.le
    obtain ⟨restrictedGraph, restrictedFlux, restrictedForcing, hgraph, hvalues,
        hforcingValue, _, _, hflux, hweak⟩ :=
      exists_restricted_elliptic_equation isOpen_ball.measurableSet isOpen_ball.measurableSet hsubset
        (data.graph word) (data.graph_mem word) coefficient (data.flux word) (data.source word)
        0 coefficientBound
        ((ae_restrict_mem isOpen_ball.measurableSet).mono fun point hp =>
          hnonnegative point (ball_subset_closedBall hp))
        ((ae_restrict_mem isOpen_ball.measurableSet).mono fun point hp =>
          hbound point (ball_subset_closedBall hp)) (data.flux_eq word) (data.equation word)
    have hvalue := (hvalues 0).trans
      (ae_restrict_of_ae_restrict_of_subset hsubset (data.graph_value word))
    have hforcingActual := hforcingValue.trans
      (ae_restrict_of_ae_restrict_of_subset hsubset (data.source_eq word))
    have hwordC1 (point : SpatialPoint) (hp : point ∈ closedBall center workingRadius) :
        ContDiffAt ℝ 1 (wordPartial (order + 1) word scalar) point :=
      wordPartial_contDiffAt (order + 1) 1 word scalar point
        (by simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          data.scalar_regular point (hworkingParent hp))
    have hlinearHolder (direction : SpatialIndex) :
        HolderOnWith fieldsConstant data.exponent
          (linearDifferentiatedForcing coefficient (sourceField word)
            (wordPartial (order + 1) word scalar) direction) (ball center workingRadius) := by
      intro first hfirst second hsecond
      rw [← hrecurrence word direction first (ball_subset_closedBall (hsubset hfirst)),
        ← hrecurrence word direction second (ball_subset_closedBall (hsubset hsecond))]
      exact hchildHolder (Fin.cons direction word)
        first (ball_subset_closedBall hfirst) second (ball_subset_closedBall hsecond)
    obtain ⟨childRadius, hchildPositive, hchildSmall, hchildRegular, childExponent,
        hchildExponent, hchildExponentOne, hchildRows, childGraph, hchildGraph,
        childForcing, childFlux, hchildEquation⟩ :=
      exists_holder_linear_derivative_step center workingRadius hworkingPositive
        (wordPartial (order + 1) word scalar) hwordC1 restrictedGraph hgraph hvalue coefficient
        (sourceField word) (fun point hp => hcoefficient point (hworkingParent hp))
        (fun point hp => hsource word point (hworkingParent hp))
        (fun point hp => hsymmetric point (hclosed (hworkingParent hp)))
        (fun point hp => hpositive point (hclosed (hworkingParent hp)))
        restrictedFlux restrictedForcing hforcingActual hflux hweak fieldsConstant
        (fun _ => fieldsConstant) data.exponent data.exponent_pos
        (hprincipalHolder.mono ball_subset_closedBall) hlinearHolder
    refine ⟨childRadius, hchildPositive, hchildSmall, hchildRegular, childExponent,
      hchildExponent, hchildExponentOne, ?_, childGraph, ?_, childForcing, childFlux, ?_⟩
    · simpa only [wordPartial_cons] using hchildRows
    · simpa only [wordPartial_cons] using hchildGraph
    · intro direction
      refine ⟨?_, (hchildEquation direction).2⟩
      filter_upwards [(hchildEquation direction).1, ae_restrict_mem isOpen_ball.measurableSet]
        with point hp hpoint
      exact hp.trans (hrecurrence word direction point
        (ball_subset_closedBall ((ball_subset_ball (hchildSmall.trans hworkingSmall).le) hpoint))).symm
  choose childRadius hchildPositive hchildSmall hchildRegular childExponent hchildExponent
    hchildExponentOne hchildRows childGraph hchildGraph childForcing childFlux hchildEquation using hstep
  obtain ⟨minimumWord, hminimum⟩ := Finite.exists_min childRadius
  let commonRadius := childRadius minimumWord
  have hcommonPositive : 0 < commonRadius := hchildPositive minimumWord
  have hcommonParent : commonRadius < radius :=
    (hchildSmall minimumWord).trans hworkingSmall
  have hcommonChild (word : Word (order + 1)) : commonRadius ≤ childRadius word := hminimum word
  have hwordC2 (word : Word (order + 1)) :
      ContDiffOn ℝ 2 (wordPartial (order + 1) word scalar) (ball center commonRadius) :=
    fun point hp => (hchildRegular word point
      ((closedBall_subset_closedBall (hcommonChild word)) (ball_subset_closedBall hp))).contDiffWithinAt
  have hscalarHigh : ContDiffOn ℝ (order + 3 : ℕ) scalar (ball center commonRadius) := by
    have hscalarLow : ContDiffOn ℝ (order + 1 : ℕ) scalar (ball center commonRadius) :=
      fun point hp => ((data.scalar_regular point
        (ball_subset_closedBall (ball_subset_ball hcommonParent.le hp))).of_le
          (by exact_mod_cast Nat.le_succ (order + 1))).contDiffWithinAt
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      contDiffOn_of_wordPartials (order + 1) 2 scalar (ball center commonRadius)
        isOpen_ball hscalarLow hwordC2
  have hchildRowHolder (word : Word (order + 2)) : ∃ constant exponent : ℝ≥0, 0 < exponent ∧
      HolderOnWith constant exponent (gradient (wordPartial (order + 2) word scalar))
        (ball center commonRadius) := by
    obtain ⟨constant, hconstant⟩ := hchildRows (Fin.tail word) (word 0)
    refine ⟨constant, childExponent (Fin.tail word), hchildExponent (Fin.tail word), ?_⟩
    simpa only [Fin.cons_self_tail] using hconstant.mono (fun point hp =>
      (closedBall_subset_closedBall (hcommonChild (Fin.tail word))) (ball_subset_closedBall hp))
  obtain ⟨holderRadius, hholderPositive, hholderSubset, nextExponent, hnextExponent,
      hnextExponentOne, nextRows⟩ := exists_common_holder_exponent_ball
    (fun word : Word (order + 2) => gradient (wordPartial (order + 2) word scalar))
    (ball center commonRadius) isOpen_ball center (mem_ball_self hcommonPositive) hchildRowHolder
  choose nextConstant hnextRows using nextRows
  let nextRadius := min (holderRadius / 2) (commonRadius / 2)
  have hnextPositive : 0 < nextRadius := lt_min (half_pos hholderPositive) (half_pos hcommonPositive)
  have hnextHolder : nextRadius ≤ holderRadius :=
    (min_le_left _ _).trans (half_le_self hholderPositive.le)
  have hnextCommon : nextRadius < commonRadius :=
    (min_le_right _ _).trans_lt (half_lt_self hcommonPositive)
  have hnextSmall : nextRadius < radius := hnextCommon.trans hcommonParent
  have hnextChild (word : Word (order + 1)) : nextRadius ≤ childRadius word :=
    hnextCommon.le.trans (hcommonChild word)
  have hfinalEquation (word : Word (order + 2)) :
      ∃ graph : H1amb (ball center nextRadius), ∃ flux source : Lp SpatialPoint 2 (volume.restrict (ball center nextRadius)),
        graph ∈ W12 (ball center nextRadius) ∧
        (graph 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball center nextRadius)]
          wordPartial (order + 2) word scalar ∧
        source =ᵐ[volume.restrict (ball center nextRadius)] childSource word ∧
        flux =ᵐ[volume.restrict (ball center nextRadius)] (fun point =>
          coefficient point (vectorOfClasses (fun index => graph index.succ) point) - source point) ∧
        ∀ test : H01 (ball center nextRadius),
          inner ℝ flux (vectorOfClasses (fun index => (test : H1amb _) index.succ)) = 0 := by
    let parent := Fin.tail word
    let direction := word 0
    have hsubset : ball center nextRadius ⊆ ball center (childRadius parent) :=
      ball_subset_ball (hnextChild parent)
    have hparentOld : ball center (childRadius parent) ⊆ closedBall center radius :=
      fun point hp => ball_subset_closedBall
        (ball_subset_ball ((hchildSmall parent).trans hworkingSmall).le hp)
    obtain ⟨graph, flux, source, hgraph, hvalues, hforcingValue, _, _, hflux, hweak⟩ :=
      exists_restricted_elliptic_equation isOpen_ball.measurableSet isOpen_ball.measurableSet hsubset
        (childGraph parent direction) (hchildGraph parent direction).1 coefficient
        (childFlux parent direction) (childForcing parent direction) 0 coefficientBound
        ((ae_restrict_mem isOpen_ball.measurableSet).mono fun point hp => hnonnegative point (hparentOld hp))
        ((ae_restrict_mem isOpen_ball.measurableSet).mono fun point hp => hbound point (hparentOld hp))
        (hchildEquation parent direction).2.1 (hchildEquation parent direction).2.2
    refine ⟨graph, flux, source, hgraph, ?_, ?_, hflux, hweak⟩
    · simpa only [parent, direction, Fin.cons_self_tail] using (hvalues 0).trans
        (ae_restrict_of_ae_restrict_of_subset hsubset (hchildGraph parent direction).2)
    · simpa only [parent, direction, Fin.cons_self_tail] using hforcingValue.trans
        (ae_restrict_of_ae_restrict_of_subset hsubset (hchildEquation parent direction).1)
  choose nextGraph nextFlux nextSource hnextGraph hnextValue hnextSource hnextFlux hnextEquation
    using hfinalEquation
  refine ⟨nextRadius, hnextPositive, hnextSmall, ⟨{
    radius_pos := hnextPositive
    scalar_regular := ?_
    exponent := nextExponent
    exponent_pos := hnextExponent
    exponent_le_one := hnextExponentOne
    rowConstant := nextConstant
    row_holder := ?_
    graph := nextGraph
    graph_mem := hnextGraph
    graph_value := hnextValue
    source := nextSource
    flux := nextFlux
    source_eq := hnextSource
    flux_eq := hnextFlux
    equation := hnextEquation }⟩⟩
  · intro point hp
    exact hscalarHigh.contDiffAt (isOpen_ball.mem_nhds (closedBall_subset_ball hnextCommon hp))
  · intro word
    exact (hnextRows word).mono (closedBall_subset_closedBall hnextHolder)

end

end JSPPenrose.FiniteJetCalculus
