import JSPPenrose.JetReparam
import JSPPenrose.JetSmooth

/-! Smooth dependence of the fundamental solution on the starting point and displacement of a short segment. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.JetRegularity
open ContinuousLinearMap
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 256
local notation "I" => Set.Icc (0:ℝ) 1
local notation "π₁" => Set.projIcc (0:ℝ) 1 zero_le_one

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : E → E →L[ℝ] A} {x y v : E}
local notation "D" => fderiv ℝ

def coefficient (B : E → E →L[ℝ] A) (p : (E × E) × ℝ) :=
  B (p.1.1 + p.2 • p.1.2) p.1.2

omit [CompleteSpace A] in
lemma coeff_smooth (h : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (coefficient B) := by
  unfold coefficient
  fun_prop

def times : C(I,ℝ) := ⟨Subtype.val,continuous_subtype_val⟩

def segmentPath (h : ContDiff ℝ ∞ B) (p : E × E) :=
  family times (coeff_smooth h).continuous p

omit [CompleteSpace A] in
lemma segment_value (h : ContDiff ℝ ∞ B) (p : E × E) (s : I) :
    segmentPath h p s = B (p.1 + s.val • p.2) p.2 := rfl

omit [CompleteSpace A] in
lemma segment_smooth (h : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (segmentPath h) :=
  family_smooth times (coeff_smooth h)

def Good (h : ContDiff ℝ ∞ B) (p : E × E) := (volterra (segmentPath h p)).IsInvertible

def solve (h : ContDiff ℝ ∞ B) (p : E × E) :=
  fundamental (segmentPath h p) ⟨1,zero_le_one,le_rfl⟩

lemma good_open (h : ContDiff ℝ ∞ B) : IsOpen {p | Good h p} :=
  (volterra_open (A := A)).preimage (segment_smooth h).continuous

lemma solve_regular (h : ContDiff ℝ ∞ B) {p : E × E} (h₀ : Good h p) :
    ContDiffAt ℝ ∞ (solve h) p := by
  have hg := (fundamental_smooth h₀).comp p (segment_smooth h).contDiffAt
  exact (ContinuousMap.evalCLM ℝ (⟨1,zero_le_one,le_rfl⟩ : I) (M := A)).contDiff.contDiffAt.comp p hg

omit [CompleteSpace A] in
lemma segment_zero (h : ContDiff ℝ ∞ B) (x : E) : segmentPath h (x,0) = 0 := by
  ext t
  simp [segment_value]

lemma good_zero (h : ContDiff ℝ ∞ B) (x : E) : Good h (x,0) := by
  rw [Good,segment_zero]
  exact volterra_good

lemma solve_zero (h : ContDiff ℝ ∞ B) (x : E) : solve h (x,0) = 1 := by
  rw [solve,segment_zero,fundamental_zero]
  rfl

lemma scaled_path (h : ContDiff ℝ ∞ B) (t : I) (hx : Good h (x,v))
    (ht : Good h (x,t.val • v)) :
    solve h (x,t.val • v) = fundamental (segmentPath h (x,v)) t := by
  refine reparam hx ht t ?_
  intro r
  have hz : r.val * t.val ∈ I := ⟨mul_nonneg r.property.1 t.property.1,
    (mul_le_of_le_one_right r.property.1 t.property.2).trans r.property.2⟩
  let s : I := ⟨_,hz⟩
  rw [show path (segmentPath h (x,v)) (r.val*t.val) = segmentPath h (x,v) s from path_apply _ s]
  simp only [segment_value,s,smul_smul,map_smul]

end Robinson.JetRegularity

end JSPPenrose.FixedProfileJet.ExhaustionData
