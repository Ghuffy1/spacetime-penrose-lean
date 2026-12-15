import JSPPenrose.EndJetBasis

/-! The lapse and shift projections preserve bounds on the zeroth and first jets and detect the full second derivative. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.EndJet
open SmoothFlow Develop ContinuousLinearMap
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 155000

local notation "E" => SpatialPoint
local notation "P" => ℝ × SpatialPoint
local notation "D" => fderiv ℝ
variable {x y z v w : E} {r t s ε A C : ℝ}
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {F : E → P}


open Asymptotics
local notation "𝓕" => cocompact SpatialPoint
variable {f : E → G} {a b : E → ℝ}

def time (F : E → P) (z : E) := (F z).1
def shift (F : E → P) (z : E) := (F z).2

lemma first_projection (L : P →L[ℝ] G) (h : DifferentiableAt ℝ F z) :
    D (L ∘ F) z = L.comp (D F z) :=
  (L.hasFDerivAt.comp z h.hasFDerivAt).fderiv

lemma second_projection (L : P →L[ℝ] G) (h : ContDiffAt ℝ 2 F z) (v w : E) :
    D (D (L ∘ F)) z v w = L (D (D F) z v w) := by
  let T := compL ℝ E P G L
  have he : D (L ∘ F) =ᶠ[𝓝 z] T ∘ D F := by
    filter_upwards [h.eventually (by norm_num)] with y hy
    exact first_projection L (hy.differentiableAt (by norm_num))
  rw [he.fderiv_eq, (T.hasFDerivAt.comp z
    ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt).fderiv]
  rfl

lemma projection_bound (L : P →L[ℝ] G)
    (hs : ∀ᶠ z : E in 𝓕, ContDiffAt ℝ 2 F z) :
    D (L ∘ F) =O[𝓕] size F := by
  have hb := project_big (compL ℝ E P G L) (data_derivative F)
  apply hb.congr' _ EventuallyEq.rfl
  filter_upwards [hs] with z hz
  exact (first_projection L (hz.differentiableAt (by norm_num))).symm

lemma time_bound (F : E → P) : time F =O[𝓕] dataSize F :=
  project_big (fst ℝ ℝ E) (data_value F)

lemma shift_bound (F : E → P) : shift F =O[𝓕] dataSize F :=
  project_big (snd ℝ ℝ E) (data_value F)

lemma time_slope (hs : ∀ᶠ z : E in 𝓕, ContDiffAt ℝ 2 F z) :
    D (time F) =O[𝓕] size F := projection_bound (fst ℝ ℝ E) hs

lemma shift_slope (hs : ∀ᶠ z : E in 𝓕, ContDiffAt ℝ 2 F z) :
    D (shift F) =O[𝓕] size F := projection_bound (snd ℝ ℝ E) hs

lemma combine (hs : ∀ᶠ z : E in 𝓕, ContDiffAt ℝ 2 F z)
    (hu : D (D (time F)) =o[𝓕] a) (hv : D (D (shift F)) =o[𝓕] a) :
    D (D F) =o[𝓕] a := by
  apply operator_small
  intro v
  apply operator_small
  intro w
  have he := (apply_small (apply_small hu v) w).prod_left (apply_small (apply_small hv v) w)
  apply he.congr' _ EventuallyEq.rfl
  filter_upwards [hs] with z hz
  exact Prod.ext (second_projection (fst ℝ ℝ E) hz v w) (second_projection (snd ℝ ℝ E) hz v w)

end Robinson.EndJet

end JSPPenrose.FixedProfileJet.ExhaustionData
