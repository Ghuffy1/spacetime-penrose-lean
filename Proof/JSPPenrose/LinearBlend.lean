import JSPPenrose.MatchedCorrection
import JSPPenrose.ConstraintLinearity

/-! The corrected blend, its linear constraints and exact values outside the correction annulus. -/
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

def combine (A G Y : Field) : Field := (G + trim (A-G)) - Y

variable {A G Y : Field}

theorem combine_regular (ha : Regular A) (hg : Regular G) (hy : Regular Y) :
    Regular (combine A G Y) :=
  (hg.plus (trim_regular (ha.minus hg))).minus hy

theorem combine_symmetric (ha : Symmetric A) (hg : Symmetric G) (hy : Symmetric Y) :
    Symmetric (combine A G Y) :=
  (hg.plus (trim_symmetric (ha.minus hg))).minus hy

theorem combine_scalar (ha : Regular A) (hg : Regular G) (hy : Regular Y) (x : E) :
    linearScalar (combine A G Y) x -
      (cut x * linearScalar A x + (1-cut x) * linearScalar G x) =
    scalarCom (A-G) x - linearScalar Y x := by
  have ht := trim_regular (ha.minus hg)
  rw [combine,linearScalar_sub (hg.plus ht) hy,linearScalar_add hg ht,
    linear_trim_scalar (ha.minus hg),linearScalar_sub ha hg]
  ring

theorem combine_vector (ha : Regular A) (hg : Regular G) (hy : Regular Y) (i : I) (x : E) :
    linearMomentum (combine A G Y) i x -
      (cut x * linearMomentum A i x + (1-cut x) * linearMomentum G i x) =
    vectorCom (A-G) i x - linearMomentum Y i x := by
  have ht := trim_regular (ha.minus hg)
  rw [combine,linearMomentum_sub (hg.plus ht) hy,linearMomentum_add hg ht,
    linear_trim_vector (ha.minus hg),linearMomentum_sub ha hg]
  ring

variable {T : Type*} {B : T → ℝ} {n : ℕ} {Z : T → Field}

theorem Correction.off_shell (h : Correction (shell 1 4) B n Z)
    (t : T) (i j : I) {x : E} (hx : x ∉ shell 1 4) : Z t i j x = 0 := by
  obtain ⟨K,_,hs,hl⟩ := h.localized
  by_contra hn
  exact hx (hs (hl t i j (subset_tsupport _ hn)))

theorem Correction.inside (h : Correction (shell 1 4) B n Z)
    (A G : Field) (t : T) (i j : I) {x : E} (hx : ‖x‖ ≤ 1) :
    combine A G (Z t) i j x = A i j x := by
  have hz := h.off_shell t i j (x := x) (fun he => hx.not_gt he.1)
  simp [combine,trim,hz,cut_inner (x := x) (by linarith)]

theorem Correction.outside (h : Correction (shell 1 4) B n Z)
    (A G : Field) (t : T) (i j : I) {x : E} (hx : 4 ≤ ‖x‖) :
    combine A G (Z t) i j x = G i j x := by
  have hz := h.off_shell t i j (x := x) (fun he => hx.not_gt he.2)
  simp [combine,trim,hz,cut_outer (x := x) (by linarith)]

end JSPPenrose.RestCorrection
