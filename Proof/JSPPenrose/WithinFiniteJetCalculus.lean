module

public import JSPPenrose.FiniteJetCalculus
public import JSPPenrose.ClassicalHalfBallWeakJets
public import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
The recursive finite jet also records actual one-sided coordinate
derivatives. Its within derivative shifts each word, and the within
chain rule gives total derivatives of functions on the same jet domain.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.FiniteJetCalculus

noncomputable section

open Filter Set
open scoped ContDiff Topology
open EllipticPdes.Sobolev
open JSPPenrose.NeumannReflection JSPPenrose.HalfBallHigherEmbedding

abbrev withinWordPartial (normal : SpatialIndex) (order : ℕ) (word : Word order)
    (scalar : SpatialPoint → ℝ) : SpatialPoint → ℝ :=
  iteratedWithinPartial normal (List.ofFn word) scalar

@[simp] theorem withinWordPartial_zero (normal : SpatialIndex) (word : Word 0)
    (scalar : SpatialPoint → ℝ) : withinWordPartial normal 0 word scalar = scalar := by
  simp only [withinWordPartial, List.ofFn_zero, iteratedWithinPartial]

@[simp] theorem withinWordPartial_cons (normal : SpatialIndex) (order : ℕ)
    (direction : SpatialIndex) (word : Word order) (scalar : SpatialPoint → ℝ) :
    withinWordPartial normal (order + 1) (Fin.cons direction word) scalar =
      withinPartial normal direction (withinWordPartial normal order word scalar) := by
  simp only [withinWordPartial, List.ofFn_cons, iteratedWithinPartial]

@[simp] theorem withinWordPartial_one (normal direction : SpatialIndex)
    (scalar : SpatialPoint → ℝ) :
    withinWordPartial normal 1 (fun _ => direction) scalar = withinPartial normal direction scalar := by
  simp only [withinWordPartial, List.ofFn_succ, List.ofFn_zero, iteratedWithinPartial]

theorem withinWordPartial_contDiffWithinAt (normal : SpatialIndex) (order smoothness : ℕ)
    (word : Word order) (scalar : SpatialPoint → ℝ) (point : SpatialPoint)
    (hpoint : point ∈ closedUpperHalfSpace normal)
    (hscalar : ContDiffWithinAt ℝ (smoothness + order : ℕ) scalar (closedUpperHalfSpace normal) point) :
    ContDiffWithinAt ℝ smoothness (withinWordPartial normal order word scalar)
      (closedUpperHalfSpace normal) point := by
  apply iteratedWithinPartial_contDiffWithinAt normal (List.ofFn word) smoothness scalar hpoint
  simpa only [List.length_ofFn, Nat.cast_add] using hscalar

def withinJetOf (normal : SpatialIndex) :
    (order : ℕ) → (SpatialPoint → ℝ) → SpatialPoint → Jet order
  | 0, scalar, point => (point, scalar point)
  | order + 1, scalar, point =>
    (withinJetOf normal order scalar point, fun word => withinWordPartial normal (order + 1) word scalar point)

@[simp] theorem basePoint_withinJetOf (normal : SpatialIndex) (order : ℕ)
    (scalar : SpatialPoint → ℝ) (point : SpatialPoint) :
    basePoint order (withinJetOf normal order scalar point) = point := by
  induction order with
  | zero => rfl
  | succ order ih => exact ih

theorem uniqueDiffOn_halfJetDomain (normal : SpatialIndex) (order : ℕ) :
    UniqueDiffOn ℝ (jetDomain order (closedUpperHalfSpace normal)) := by
  induction order with
  | zero =>
    have hequal : jetDomain 0 (closedUpperHalfSpace normal) =
        closedUpperHalfSpace normal ×ˢ (univ : Set ℝ) := by
      ext jet
      exact ⟨fun h => ⟨h,mem_univ _⟩,fun h => h.1⟩
    rw [hequal]
    exact (uniqueDiffOn_closedUpperHalfSpace normal).prod uniqueDiffOn_univ
  | succ order ih =>
    have hequal : jetDomain (order + 1) (closedUpperHalfSpace normal) =
        jetDomain order (closedUpperHalfSpace normal) ×ˢ (univ : Set (Word (order + 1) → ℝ)) := by
      ext jet
      exact ⟨fun h => ⟨h,mem_univ _⟩,fun h => h.1⟩
    rw [hequal]
    exact ih.prod uniqueDiffOn_univ

theorem withinJetOf_contDiffWithinAt (normal : SpatialIndex) (order smoothness : ℕ)
    (scalar : SpatialPoint → ℝ) (point : SpatialPoint)
    (hpoint : point ∈ closedUpperHalfSpace normal)
    (hscalar : ContDiffWithinAt ℝ (smoothness + order : ℕ) scalar (closedUpperHalfSpace normal) point) :
    ContDiffWithinAt ℝ smoothness (withinJetOf normal order scalar) (closedUpperHalfSpace normal) point := by
  induction order generalizing smoothness with
  | zero =>
    simpa only [withinJetOf, id_def] using
      (contDiffWithinAt_id : ContDiffWithinAt ℝ smoothness (id : SpatialPoint → SpatialPoint)
        (closedUpperHalfSpace normal) point).prodMk
        (by simpa only [Nat.add_zero] using hscalar)
  | succ order ih =>
    have hprevious : ContDiffWithinAt ℝ (smoothness + order : ℕ) scalar (closedUpperHalfSpace normal) point :=
      hscalar.of_le (by exact_mod_cast (show smoothness + order ≤ smoothness + (order + 1) by omega))
    exact (ih smoothness hprevious).prodMk (contDiffWithinAt_pi.mpr fun word =>
      withinWordPartial_contDiffWithinAt normal (order + 1) smoothness word scalar point hpoint hscalar)

theorem withinJetOf_fderiv_direction (normal : SpatialIndex) (order : ℕ) (direction : SpatialIndex)
    (scalar : SpatialPoint → ℝ) (point : SpatialPoint)
    (hpoint : point ∈ closedUpperHalfSpace normal)
    (hscalar : ContDiffWithinAt ℝ (order + 1 : ℕ) scalar (closedUpperHalfSpace normal) point) :
    fderivWithin ℝ (withinJetOf normal order scalar) (closedUpperHalfSpace normal) point
      (spatialDirection direction) = shift order direction (withinJetOf normal (order + 1) scalar point) := by
  have hunique := uniqueDiffOn_closedUpperHalfSpace normal point hpoint
  revert hscalar
  induction order with
  | zero =>
    intro hscalar
    letI : T2Space (Jet 0) := inferInstanceAs (T2Space (SpatialPoint × ℝ))
    have hderivative : HasFDerivWithinAt (withinJetOf normal 0 scalar)
        ((ContinuousLinearMap.id ℝ SpatialPoint).prod
          (fderivWithin ℝ scalar (closedUpperHalfSpace normal) point)) (closedUpperHalfSpace normal) point := by
      simpa only [withinJetOf, id_def] using
        (hasFDerivAt_id (𝕜 := ℝ) point).hasFDerivWithinAt.prodMk
          (((hscalar.of_le (by norm_num : (1 : ℕ∞ω) ≤ (0 + 1 : ℕ))).differentiableWithinAt
            one_ne_zero).hasFDerivWithinAt)
    rw [hderivative.fderivWithin hunique]
    change (spatialDirection direction, withinPartial normal direction scalar point) =
      (spatialDirection direction, withinWordPartial normal 1 (fun _ => direction) scalar point)
    rw [withinWordPartial_one]
  | succ order ih =>
    intro hscalar
    have hpreviousScalar : ContDiffWithinAt ℝ (1 + order : ℕ) scalar (closedUpperHalfSpace normal) point :=
      hscalar.of_le (by exact_mod_cast (show 1 + order ≤ order + 1 + 1 by omega))
    have hprevious := (withinJetOf_contDiffWithinAt normal order 1 scalar point hpoint
      hpreviousScalar).differentiableWithinAt one_ne_zero
    have htop (word : Word (order + 1)) : DifferentiableWithinAt ℝ
        (withinWordPartial normal (order + 1) word scalar) (closedUpperHalfSpace normal) point :=
      (withinWordPartial_contDiffWithinAt normal (order + 1) 1 word scalar point hpoint
        (by simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hscalar)).differentiableWithinAt one_ne_zero
    have htopDerivative : HasFDerivWithinAt
        (fun other => fun word : Word (order + 1) => withinWordPartial normal (order + 1) word scalar other)
        (ContinuousLinearMap.pi (fun word =>
          fderivWithin ℝ (withinWordPartial normal (order + 1) word scalar) (closedUpperHalfSpace normal) point))
        (closedUpperHalfSpace normal) point :=
      hasFDerivWithinAt_pi.mpr (fun word => (htop word).hasFDerivWithinAt)
    have hpairDerivative := hprevious.hasFDerivWithinAt.prodMk htopDerivative
    change fderivWithin ℝ (fun other => (withinJetOf normal order scalar other,
      fun word => withinWordPartial normal (order + 1) word scalar other)) (closedUpperHalfSpace normal) point
        (spatialDirection direction) =
      (shift order direction (withinJetOf normal (order + 1) scalar point),
        fun word => withinWordPartial normal (order + 2) (Fin.cons direction word) scalar point)
    rw [hpairDerivative.fderivWithin hunique]
    apply Prod.ext
    · exact ih (hscalar.of_le (by exact_mod_cast Nat.le_succ (order + 1)))
    · funext word
      change fderivWithin ℝ (withinWordPartial normal (order + 1) word scalar) (closedUpperHalfSpace normal)
        point (spatialDirection direction) =
          withinWordPartial normal (order + 2) (Fin.cons direction word) scalar point
      rw [withinWordPartial_cons]
      rfl

variable {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]

def totalWithinDerivative (normal : SpatialIndex) (order : ℕ) (direction : SpatialIndex)
    (formula : Jet order → Target) (jet : Jet (order + 1)) : Target :=
  fderivWithin ℝ formula (jetDomain order (closedUpperHalfSpace normal)) jet.1 (shift order direction jet)

theorem totalWithinDerivative_contDiffWithinAt (normal : SpatialIndex) (order : ℕ)
    (direction : SpatialIndex) (formula : Jet order → Target) (jet : Jet (order + 1))
    (hjet : jet ∈ jetDomain (order + 1) (closedUpperHalfSpace normal))
    (hformula : ContDiffWithinAt ℝ ∞ formula (jetDomain order (closedUpperHalfSpace normal)) jet.1) :
    ContDiffWithinAt ℝ ∞ (totalWithinDerivative normal order direction formula)
      (jetDomain (order + 1) (closedUpperHalfSpace normal)) jet := by
  have hlower : jet.1 ∈ jetDomain order (closedUpperHalfSpace normal) := hjet
  have hderivative := (hformula.fderivWithin_right (uniqueDiffOn_halfJetDomain normal order)
    (m := ∞) (by simp) hlower).comp jet contDiffWithinAt_fst (show MapsTo Prod.fst (jetDomain (order+1) (closedUpperHalfSpace normal))
      (jetDomain order (closedUpperHalfSpace normal)) from fun _ hp => hp)
  exact hderivative.clm_apply (shift_contDiff order direction).contDiffAt.contDiffWithinAt

theorem totalWithinDerivative_contDiffOn (normal : SpatialIndex) (order : ℕ) (direction : SpatialIndex)
    (formula : Jet order → Target)
    (hformula : ContDiffOn ℝ ∞ formula (jetDomain order (closedUpperHalfSpace normal))) :
    ContDiffOn ℝ ∞ (totalWithinDerivative normal order direction formula)
      (jetDomain (order + 1) (closedUpperHalfSpace normal)) := by
  intro jet hjet
  exact totalWithinDerivative_contDiffWithinAt normal order direction formula jet hjet
    (hformula jet.1 hjet)

theorem totalWithinDerivative_withinJetOf (normal : SpatialIndex) (order : ℕ) (direction : SpatialIndex)
    (formula : Jet order → Target) (scalar : SpatialPoint → ℝ) (point : SpatialPoint)
    (hpoint : point ∈ closedUpperHalfSpace normal)
    (hscalar : ContDiffWithinAt ℝ (order + 1 : ℕ) scalar (closedUpperHalfSpace normal) point)
    (hformula : DifferentiableWithinAt ℝ formula (jetDomain order (closedUpperHalfSpace normal))
      (withinJetOf normal order scalar point)) :
    totalWithinDerivative normal order direction formula (withinJetOf normal (order + 1) scalar point) =
      fderivWithin ℝ (formula ∘ withinJetOf normal order scalar) (closedUpperHalfSpace normal) point
        (spatialDirection direction) := by
  have hjet := (withinJetOf_contDiffWithinAt normal order 1 scalar point hpoint
    (by simpa only [Nat.add_comm] using hscalar)).differentiableWithinAt one_ne_zero
  have hmaps : MapsTo (withinJetOf normal order scalar) (closedUpperHalfSpace normal)
      (jetDomain order (closedUpperHalfSpace normal)) := by
    intro other hother
    simpa only [jetDomain, mem_preimage, basePoint_withinJetOf] using hother
  have hcomposition := hformula.hasFDerivWithinAt.comp point hjet.hasFDerivWithinAt hmaps
  rw [hcomposition.fderivWithin (uniqueDiffOn_closedUpperHalfSpace normal point hpoint)]
  change fderivWithin ℝ formula (jetDomain order (closedUpperHalfSpace normal)) (withinJetOf normal order scalar point)
    (shift order direction (withinJetOf normal (order + 1) scalar point)) =
      fderivWithin ℝ formula (jetDomain order (closedUpperHalfSpace normal)) (withinJetOf normal order scalar point)
        (fderivWithin ℝ (withinJetOf normal order scalar) (closedUpperHalfSpace normal) point (spatialDirection direction))
  rw [withinJetOf_fderiv_direction normal order direction scalar point hpoint hscalar]

end

end JSPPenrose.FiniteJetCalculus
