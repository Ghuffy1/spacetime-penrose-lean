module

public import JSPPenrose.ClassicalInteriorWeakJets
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.OfFn

/-!
Finite coordinate jets use the existing outermost-first iterated partials.
Their ordinary derivative shifts every stored word by one coordinate.
Smooth functions on jets have a reusable total derivative.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.FiniteJetCalculus

noncomputable section

open Filter Set
open scoped ContDiff Topology
open EllipticPdes.Sobolev EllipticPdes.Regularity

abbrev Word (order : ℕ) := Fin order → SpatialIndex

abbrev wordPartial (order : ℕ) (word : Word order) (scalar : SpatialPoint → ℝ) :
    SpatialPoint → ℝ := iterPartial scalar (List.ofFn word)

@[simp] theorem wordPartial_zero (word : Word 0) (scalar : SpatialPoint → ℝ) :
    wordPartial 0 word scalar = scalar := by
  simp only [wordPartial, List.ofFn_zero, iterPartial_nil]

@[simp] theorem wordPartial_cons (order : ℕ) (direction : SpatialIndex) (word : Word order)
    (scalar : SpatialPoint → ℝ) :
    wordPartial (order + 1) (Fin.cons direction word) scalar =
      partialD direction (wordPartial order word scalar) := by
  simp only [wordPartial, List.ofFn_cons, iterPartial_cons]

@[simp] theorem wordPartial_one (direction : SpatialIndex) (scalar : SpatialPoint → ℝ) :
    wordPartial 1 (fun _ => direction) scalar = partialD direction scalar := by
  simp only [wordPartial, List.ofFn_succ, List.ofFn_zero, iterPartial_cons, iterPartial_nil]

theorem wordPartial_contDiffAt (order smoothness : ℕ) (word : Word order)
    (scalar : SpatialPoint → ℝ) (point : SpatialPoint)
    (hscalar : ContDiffAt ℝ (smoothness + order : ℕ) scalar point) :
    ContDiffAt ℝ smoothness (wordPartial order word scalar) point := by
  apply InteriorSobolevAlgebra.iterPartial_contDiffAt (List.ofFn word) smoothness scalar
  simpa only [List.length_ofFn, Nat.cast_add] using hscalar

def Jet : ℕ → Type
  | 0 => SpatialPoint × ℝ
  | order + 1 => Jet order × (Word (order + 1) → ℝ)

instance jetNormedAddCommGroup : (order : ℕ) → NormedAddCommGroup (Jet order)
  | 0 => inferInstanceAs (NormedAddCommGroup (SpatialPoint × ℝ))
  | order + 1 =>
    letI : NormedAddCommGroup (Jet order) := jetNormedAddCommGroup order
    inferInstanceAs (NormedAddCommGroup (Jet order × (Word (order + 1) → ℝ)))

instance jetNormedSpace : (order : ℕ) → NormedSpace ℝ (Jet order)
  | 0 => inferInstanceAs (NormedSpace ℝ (SpatialPoint × ℝ))
  | order + 1 =>
    letI : NormedSpace ℝ (Jet order) := jetNormedSpace order
    inferInstanceAs (NormedSpace ℝ (Jet order × (Word (order + 1) → ℝ)))

instance jetCompleteSpace : (order : ℕ) → CompleteSpace (Jet order)
  | 0 => inferInstanceAs (CompleteSpace (SpatialPoint × ℝ))
  | order + 1 =>
    letI : CompleteSpace (Jet order) := jetCompleteSpace order
    inferInstanceAs (CompleteSpace (Jet order × (Word (order + 1) → ℝ)))

def basePoint : (order : ℕ) → Jet order → SpatialPoint
  | 0, jet => jet.1
  | order + 1, jet => basePoint order jet.1

def jetOf : (order : ℕ) → (SpatialPoint → ℝ) → SpatialPoint → Jet order
  | 0, scalar, point => (point, scalar point)
  | order + 1, scalar, point =>
    (jetOf order scalar point, fun word => wordPartial (order + 1) word scalar point)

@[simp] theorem basePoint_jetOf (order : ℕ) (scalar : SpatialPoint → ℝ) (point : SpatialPoint) :
    basePoint order (jetOf order scalar point) = point := by
  induction order with
  | zero => rfl
  | succ order ih => exact ih

theorem basePoint_contDiff (order : ℕ) : ContDiff ℝ ∞ (basePoint order) := by
  induction order with
  | zero => exact contDiff_fst
  | succ order ih => exact ih.comp contDiff_fst

def jetDomain (order : ℕ) (region : Set SpatialPoint) : Set (Jet order) :=
  basePoint order ⁻¹' region

theorem jetDomain_isOpen (order : ℕ) {region : Set SpatialPoint} (hregion : IsOpen region) :
    IsOpen (jetDomain order region) :=
  hregion.preimage (basePoint_contDiff order).continuous

def shift : (order : ℕ) → SpatialIndex → Jet (order + 1) → Jet order
  | 0, direction, jet => (spatialDirection direction, jet.2 (fun _ => direction))
  | order + 1, direction, jet =>
    (shift order direction jet.1, fun word => jet.2 (Fin.cons direction word))

theorem shift_contDiff (order : ℕ) (direction : SpatialIndex) :
    ContDiff ℝ ∞ (shift order direction) := by
  induction order with
  | zero =>
    exact contDiff_const.prodMk
      ((contDiff_apply ℝ (fun _ : Word 1 => ℝ) (fun _ => direction)).comp contDiff_snd)
  | succ order ih =>
    refine (ih.comp contDiff_fst).prodMk (contDiff_pi.mpr fun word => ?_)
    exact (contDiff_apply ℝ (fun _ : Word (order + 2) => ℝ) (Fin.cons direction word)).comp
      contDiff_snd

theorem jetOf_contDiffAt (order smoothness : ℕ) (scalar : SpatialPoint → ℝ)
    (point : SpatialPoint) (hscalar : ContDiffAt ℝ (smoothness + order : ℕ) scalar point) :
    ContDiffAt ℝ smoothness (jetOf order scalar) point := by
  induction order generalizing smoothness with
  | zero =>
    simpa only [jetOf, id_def] using
      (contDiffAt_id : ContDiffAt ℝ smoothness (id : SpatialPoint → SpatialPoint) point).prodMk
        (by simpa only [Nat.add_zero] using hscalar)
  | succ order ih =>
    have hprevious : ContDiffAt ℝ (smoothness + order : ℕ) scalar point :=
      hscalar.of_le (by exact_mod_cast (show smoothness + order ≤ smoothness + (order + 1) by omega))
    exact (ih smoothness hprevious).prodMk (contDiffAt_pi.mpr fun word =>
      wordPartial_contDiffAt (order + 1) smoothness word scalar point hscalar)

theorem jetOf_fderiv_direction (order : ℕ) (direction : SpatialIndex)
    (scalar : SpatialPoint → ℝ) (point : SpatialPoint)
    (hscalar : ContDiffAt ℝ (order + 1 : ℕ) scalar point) :
    fderiv ℝ (jetOf order scalar) point (spatialDirection direction) =
      shift order direction (jetOf (order + 1) scalar point) := by
  revert hscalar
  induction order with
  | zero =>
    intro hscalar
    letI : T2Space (Jet 0) := inferInstanceAs (T2Space (SpatialPoint × ℝ))
    have hderivative : HasFDerivAt (jetOf 0 scalar)
        ((ContinuousLinearMap.id ℝ SpatialPoint).prod (fderiv ℝ scalar point)) point := by
      simpa only [jetOf, id_def] using (hasFDerivAt_id (𝕜 := ℝ) point).prodMk
        ((hscalar.of_le (by norm_num : (1 : ℕ∞ω) ≤ (0 + 1 : ℕ))).differentiableAt one_ne_zero).hasFDerivAt
    rw [hderivative.fderiv]
    change (spatialDirection direction, partialD direction scalar point) =
      (spatialDirection direction, wordPartial 1 (fun _ => direction) scalar point)
    rw [wordPartial_one]
  | succ order ih =>
    intro hscalar
    have hpreviousScalar : ContDiffAt ℝ (1 + order : ℕ) scalar point :=
      hscalar.of_le (by exact_mod_cast (show 1 + order ≤ order + 1 + 1 by omega))
    have hprevious := (jetOf_contDiffAt order 1 scalar point hpreviousScalar).differentiableAt one_ne_zero
    have htop (word : Word (order + 1)) : DifferentiableAt ℝ
        (wordPartial (order + 1) word scalar) point :=
      (wordPartial_contDiffAt (order + 1) 1 word scalar point
        (by simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hscalar)).differentiableAt one_ne_zero
    have htopDerivative : HasFDerivAt
        (fun other => fun word : Word (order + 1) => wordPartial (order + 1) word scalar other)
        (ContinuousLinearMap.pi (fun word => fderiv ℝ (wordPartial (order + 1) word scalar) point))
        point :=
      hasFDerivAt_pi.mpr (fun word => (htop word).hasFDerivAt)
    have hpairDerivative := hprevious.hasFDerivAt.prodMk htopDerivative
    change fderiv ℝ (fun other => (jetOf order scalar other,
      fun word => wordPartial (order + 1) word scalar other)) point (spatialDirection direction) =
      (shift order direction (jetOf (order + 1) scalar point),
        fun word => wordPartial (order + 2) (Fin.cons direction word) scalar point)
    rw [hpairDerivative.fderiv]
    apply Prod.ext
    · exact ih (hscalar.of_le (by exact_mod_cast Nat.le_succ (order + 1)))
    · funext word
      change fderiv ℝ (wordPartial (order + 1) word scalar) point (spatialDirection direction) =
        wordPartial (order + 2) (Fin.cons direction word) scalar point
      simp only [wordPartial_cons, partialD, spatialDirection]

variable {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]

def totalDerivative (order : ℕ) (direction : SpatialIndex) (formula : Jet order → Target)
    (jet : Jet (order + 1)) : Target :=
  fderiv ℝ formula jet.1 (shift order direction jet)

theorem totalDerivative_contDiffOn (order : ℕ) (direction : SpatialIndex)
    (formula : Jet order → Target) (region : Set SpatialPoint) (hregion : IsOpen region)
    (hformula : ContDiffOn ℝ ∞ formula (jetDomain order region)) :
    ContDiffOn ℝ ∞ (totalDerivative order direction formula) (jetDomain (order + 1) region) := by
  intro jet hjet
  have hlower : jet.1 ∈ jetDomain order region := hjet
  have hformulaAt := hformula.contDiffAt ((jetDomain_isOpen order hregion).mem_nhds hlower)
  have hderivative : ContDiffAt ℝ ∞
      (fun other : Jet (order + 1) => fderiv ℝ formula other.1) jet :=
    (hformulaAt.fderiv_right (m := ∞) (by simp)).comp jet contDiffAt_fst
  exact (hderivative.clm_apply (shift_contDiff order direction).contDiffAt).contDiffWithinAt

theorem totalDerivative_jetOf (order : ℕ) (direction : SpatialIndex)
    (formula : Jet order → Target) (scalar : SpatialPoint → ℝ) (point : SpatialPoint)
    (hscalar : ContDiffAt ℝ (order + 1 : ℕ) scalar point)
    (hformula : DifferentiableAt ℝ formula (jetOf order scalar point)) :
    totalDerivative order direction formula (jetOf (order + 1) scalar point) =
      fderiv ℝ (formula ∘ jetOf order scalar) point (spatialDirection direction) := by
  have hjet := (jetOf_contDiffAt order 1 scalar point
    (by simpa only [Nat.add_comm] using hscalar)).differentiableAt one_ne_zero
  have hcomposition := hformula.hasFDerivAt.comp point hjet.hasFDerivAt
  rw [hcomposition.fderiv]
  change fderiv ℝ formula (jetOf order scalar point)
    (shift order direction (jetOf (order + 1) scalar point)) =
      fderiv ℝ formula (jetOf order scalar point)
        (fderiv ℝ (jetOf order scalar) point (spatialDirection direction))
  rw [jetOf_fderiv_direction order direction scalar point hscalar]

end

end JSPPenrose.FiniteJetCalculus
