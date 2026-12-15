module

public import JSPPenrose.FiniteWeakJetStep

/-!
The finite weak-jet step iterates for one scalar and fixed first-jet data.
Every stage retains actual weak equations. Its finite regularity at the
center gives smoothness there through the all-finite-orders criterion.
-/

@[expose] public section

namespace JSPPenrose.FiniteJetCalculus

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff NNReal Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity
open NonlinearEvans

theorem WeakJetData.exists_every_order
    (scalar : SpatialPoint → ℝ)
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
    (initial : WeakJetData 0 scalar principal forcing center radius)
    (hclosed : closedBall center radius ⊆ region) :
    ∀ order : ℕ, ∃ nextRadius > (0 : ℝ), nextRadius ≤ radius ∧
      closedBall center nextRadius ⊆ region ∧
      Nonempty (WeakJetData order scalar principal forcing center nextRadius) := by
  intro order
  induction order with
  | zero => exact ⟨radius, initial.radius_pos, le_rfl, hclosed, ⟨initial⟩⟩
  | succ order ih =>
    obtain ⟨currentRadius, hcurrentPositive, hcurrentBound, hcurrentClosed, ⟨current⟩⟩ := ih
    obtain ⟨nextRadius, hnextPositive, hnextSmall, hnext⟩ := current.exists_successor
      order scalar principal forcing region hregion hprincipal hforcing hsymmetric hpositive
      center currentRadius hcurrentClosed
    exact ⟨nextRadius, hnextPositive, hnextSmall.le.trans hcurrentBound,
      (closedBall_subset_closedBall hnextSmall.le).trans hcurrentClosed, hnext⟩

theorem WeakJetData.contDiffAt_infty
    (scalar : SpatialPoint → ℝ)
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
    (initial : WeakJetData 0 scalar principal forcing center radius)
    (hclosed : closedBall center radius ⊆ region) :
    ContDiffAt ℝ ∞ scalar center := by
  apply _root_.contDiffAt_infty.mpr
  intro order
  obtain ⟨nextRadius, hnextPositive, _, _, ⟨next⟩⟩ := initial.exists_every_order
    scalar principal forcing region hregion hprincipal hforcing hsymmetric hpositive
    center radius hclosed order
  exact (next.scalar_regular center (mem_closedBall_self hnextPositive.le)).of_le
    (by exact_mod_cast (show order ≤ order + 2 by omega))

theorem contDiffAt_infty_of_first_partial_equations
    (scalar : SpatialPoint → ℝ)
    (principal : Jet 1 → SpatialPoint →L[ℝ] SpatialPoint)
    (forcing : SpatialIndex → Jet 1 → SpatialPoint)
    (region : Set SpatialPoint) (hregion : IsOpen region)
    (hprincipal : ContDiffOn ℝ ∞ principal (jetDomain 1 region))
    (hforcing : ∀ direction, ContDiffOn ℝ ∞ (forcing direction) (jetDomain 1 region))
    (hsymmetric : ∀ point ∈ region,
      (principal (jetOf 1 scalar point) : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric)
    (hpositive : ∀ point ∈ region, ∀ vector : SpatialPoint, vector ≠ 0 →
      0 < inner ℝ (principal (jetOf 1 scalar point) vector) vector)
    (center : SpatialPoint) (radius : ℝ) (hradius : 0 < radius)
    (hclosed : closedBall center radius ⊆ region)
    (hscalar : ∀ point ∈ closedBall center radius, ContDiffAt ℝ 2 scalar point)
    (rowConstant : SpatialIndex → ℝ≥0) (exponent : ℝ≥0)
    (hexponent : 0 < exponent) (hexponentOne : exponent ≤ 1)
    (hrow : ∀ direction, HolderOnWith (rowConstant direction) exponent
      (gradient (partialD direction scalar)) (closedBall center radius))
    (graph : SpatialIndex → H1amb (ball center radius))
    (hgraph : ∀ direction, graph direction ∈ W12 (ball center radius))
    (hvalue : ∀ direction, (graph direction 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball center radius)] partialD direction scalar)
    (source flux : SpatialIndex → Lp SpatialPoint 2 (volume.restrict (ball center radius)))
    (hsource : ∀ direction, (source direction : SpatialPoint → SpatialPoint)
      =ᵐ[volume.restrict (ball center radius)] forcing direction ∘ jetOf 1 scalar)
    (hflux : ∀ direction, (flux direction : SpatialPoint → SpatialPoint)
      =ᵐ[volume.restrict (ball center radius)] fun point =>
        principal (jetOf 1 scalar point)
          (vectorOfClasses (fun index => graph direction index.succ) point) - source direction point)
    (hweak : ∀ direction, ∀ test : H01 (ball center radius), inner ℝ (flux direction)
      (vectorOfClasses (fun index => (test : H1amb _) index.succ)) = 0) :
    ContDiffAt ℝ ∞ scalar center := by
  have hword (word : Word 1) : word = fun _ => word 0 := by
    funext index
    exact congrArg word (Subsingleton.elim index 0)
  have hpartial (word : Word 1) : wordPartial 1 word scalar = partialD (word 0) scalar := by
    rw [hword word, wordPartial_one]
  let initial : WeakJetData 0 scalar principal forcing center radius := {
    radius_pos := hradius
    scalar_regular := hscalar
    exponent := exponent
    exponent_pos := hexponent
    exponent_le_one := hexponentOne
    rowConstant := fun word => rowConstant (word 0)
    row_holder := fun word => by
      rw [hpartial word]
      exact hrow (word 0)
    graph := fun word => graph (word 0)
    graph_mem := fun word => hgraph (word 0)
    graph_value := fun word => by
      rw [hpartial word]
      exact hvalue (word 0)
    source := fun word => source (word 0)
    flux := fun word => flux (word 0)
    source_eq := fun word => by
      simpa only [forcingLift] using hsource (word 0)
    flux_eq := fun word => hflux (word 0)
    equation := fun word => hweak (word 0) }
  exact initial.contDiffAt_infty scalar principal forcing region hregion hprincipal hforcing
    hsymmetric hpositive center radius hclosed

end

end JSPPenrose.FiniteJetCalculus
