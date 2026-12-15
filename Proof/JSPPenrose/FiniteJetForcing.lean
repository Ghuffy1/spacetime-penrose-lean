module

public import JSPPenrose.FiniteJetCalculus
public import JSPPenrose.LinearFluxDifferentiation
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
A fixed smooth principal field and first forcing on first jets determine
all higher differentiated forcings by one recursion. The recurrence is
identified with the actual coordinate derivatives of a finite-order scalar.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.FiniteJetCalculus

noncomputable section

open Filter Set
open scoped ContDiff Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity

def principalLift : (order : ℕ) → (Jet 1 → SpatialPoint →L[ℝ] SpatialPoint) →
    Jet (order + 1) → SpatialPoint →L[ℝ] SpatialPoint
  | 0, principal, jet => principal jet
  | order + 1, principal, jet => principalLift order principal jet.1

def topGradient (order : ℕ) (word : Word (order + 1))
    (jet : Jet (order + 2)) : SpatialPoint :=
  WithLp.toLp 2 (fun direction => jet.2 (Fin.cons direction word))

def forcingLift : (order : ℕ) → (Jet 1 → SpatialPoint →L[ℝ] SpatialPoint) →
    (SpatialIndex → Jet 1 → SpatialPoint) → Word (order + 1) → Jet (order + 1) → SpatialPoint
  | 0, _, forcing, word, jet => forcing (word 0) jet
  | order + 1, principal, forcing, word, jet =>
    totalDerivative (order + 1) (word 0) (forcingLift order principal forcing (Fin.tail word)) jet -
      (totalDerivative (order + 1) (word 0) (principalLift order principal) jet)
        (topGradient order (Fin.tail word) jet)

@[simp] theorem principalLift_jetOf (order : ℕ)
    (principal : Jet 1 → SpatialPoint →L[ℝ] SpatialPoint)
    (scalar : SpatialPoint → ℝ) (point : SpatialPoint) :
    principalLift order principal (jetOf (order + 1) scalar point) =
      principal (jetOf 1 scalar point) := by
  induction order with
  | zero => rfl
  | succ order ih => exact ih

theorem principalLift_comp_jetOf (order : ℕ)
    (principal : Jet 1 → SpatialPoint →L[ℝ] SpatialPoint) (scalar : SpatialPoint → ℝ) :
    principalLift order principal ∘ jetOf (order + 1) scalar = principal ∘ jetOf 1 scalar := by
  funext point
  exact principalLift_jetOf order principal scalar point

theorem principalLift_contDiffOn (order : ℕ)
    (principal : Jet 1 → SpatialPoint →L[ℝ] SpatialPoint)
    (region : Set SpatialPoint)
    (hprincipal : ContDiffOn ℝ ∞ principal (jetDomain 1 region)) :
    ContDiffOn ℝ ∞ (principalLift order principal) (jetDomain (order + 1) region) := by
  induction order with
  | zero => exact hprincipal
  | succ order ih =>
    exact ih.comp contDiffOn_fst (fun _ hpoint => hpoint)

theorem topGradient_contDiff (order : ℕ) (word : Word (order + 1)) :
    ContDiff ℝ ∞ (topGradient order word) := by
  apply (contDiff_piLp 2).mpr
  intro direction
  exact (contDiff_apply ℝ (fun _ : Word (order + 2) => ℝ) (Fin.cons direction word)).comp
    contDiff_snd

theorem topGradient_jetOf (order : ℕ) (word : Word (order + 1))
    (scalar : SpatialPoint → ℝ) (point : SpatialPoint) :
    topGradient order word (jetOf (order + 2) scalar point) =
      gradient (wordPartial (order + 1) word scalar) point := by
  ext direction
  have hgradient := EllipticPdes.inner_gradient_right
    (wordPartial (order + 1) word scalar) point (EuclideanSpace.single direction 1)
  simpa only [topGradient, jetOf, PiLp.toLp_apply, wordPartial_cons, partialD,
    EuclideanSpace.inner_single_left, map_one, one_mul] using hgradient.symm

theorem forcingLift_contDiffOn (order : ℕ)
    (principal : Jet 1 → SpatialPoint →L[ℝ] SpatialPoint)
    (forcing : SpatialIndex → Jet 1 → SpatialPoint)
    (region : Set SpatialPoint) (hregion : IsOpen region)
    (hprincipal : ContDiffOn ℝ ∞ principal (jetDomain 1 region))
    (hforcing : ∀ direction, ContDiffOn ℝ ∞ (forcing direction) (jetDomain 1 region))
    (word : Word (order + 1)) :
    ContDiffOn ℝ ∞ (forcingLift order principal forcing word) (jetDomain (order + 1) region) := by
  induction order with
  | zero => exact hforcing (word 0)
  | succ order ih =>
    have hprevious := ih (Fin.tail word)
    have hfirst := totalDerivative_contDiffOn (order + 1) (word 0)
      (forcingLift order principal forcing (Fin.tail word)) region hregion hprevious
    have hsecond := totalDerivative_contDiffOn (order + 1) (word 0)
      (principalLift order principal) region hregion
      (principalLift_contDiffOn order principal region hprincipal)
    exact hfirst.sub (hsecond.clm_apply (topGradient_contDiff order (Fin.tail word)).contDiffOn)

@[simp] theorem forcingLift_zero
    (principal : Jet 1 → SpatialPoint →L[ℝ] SpatialPoint)
    (forcing : SpatialIndex → Jet 1 → SpatialPoint)
    (direction : SpatialIndex) (jet : Jet 1) :
    forcingLift 0 principal forcing (fun _ => direction) jet = forcing direction jet := rfl

theorem forcingLift_jetOf_cons (order : ℕ)
    (principal : Jet 1 → SpatialPoint →L[ℝ] SpatialPoint)
    (forcing : SpatialIndex → Jet 1 → SpatialPoint)
    (region : Set SpatialPoint) (hregion : IsOpen region)
    (hprincipal : ContDiffOn ℝ ∞ principal (jetDomain 1 region))
    (hforcing : ∀ direction, ContDiffOn ℝ ∞ (forcing direction) (jetDomain 1 region))
    (direction : SpatialIndex) (word : Word (order + 1))
    (scalar : SpatialPoint → ℝ) (point : SpatialPoint) (hpoint : point ∈ region)
    (hscalar : ContDiffAt ℝ (order + 2 : ℕ) scalar point) :
    forcingLift (order + 1) principal forcing (Fin.cons direction word)
        (jetOf (order + 2) scalar point) =
      NonlinearEvans.linearDifferentiatedForcing
        (principal ∘ jetOf 1 scalar)
        (forcingLift order principal forcing word ∘ jetOf (order + 1) scalar)
        (wordPartial (order + 1) word scalar) direction point := by
  have hjetMember : jetOf (order + 1) scalar point ∈ jetDomain (order + 1) region := by
    simpa only [jetDomain, Set.mem_preimage, basePoint_jetOf] using hpoint
  have hprincipalAt := (principalLift_contDiffOn order principal region hprincipal).contDiffAt
    ((jetDomain_isOpen (order + 1) hregion).mem_nhds hjetMember)
  have hforcingAt := (forcingLift_contDiffOn order principal forcing region hregion
    hprincipal hforcing word).contDiffAt
      ((jetDomain_isOpen (order + 1) hregion).mem_nhds hjetMember)
  have hprincipalDerivative := totalDerivative_jetOf (order + 1) direction
    (principalLift order principal) scalar point hscalar
      (hprincipalAt.differentiableAt (by simp))
  have hforcingDerivative := totalDerivative_jetOf (order + 1) direction
    (forcingLift order principal forcing word) scalar point hscalar
      (hforcingAt.differentiableAt (by simp))
  rw [principalLift_comp_jetOf order principal scalar] at hprincipalDerivative
  change totalDerivative (order + 1) direction (forcingLift order principal forcing word)
      (jetOf (order + 2) scalar point) -
    (totalDerivative (order + 1) direction (principalLift order principal)
      (jetOf (order + 2) scalar point))
        (topGradient order word (jetOf (order + 2) scalar point)) = _
  rw [hforcingDerivative, hprincipalDerivative, topGradient_jetOf]
  rfl

end

end JSPPenrose.FiniteJetCalculus
