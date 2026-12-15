import JSPPenrose.CurvatureFirstOrder
import JSPPenrose.MomentumNormComparison

/-! The Cartesian vector of the momentum constraint and the inverse-metric norm of the momentum are controlled through quadratic order. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

variable {T : Type*} {l : Filter T} {b : T → ℝ}

theorem order_of_pointwise {u v : T → ℝ} (hv : v =O[l] b)
    (h : ∀ t, |u t| ≤ v t) : u =O[l] b := by
  refine IsBigO.trans (IsBigO.of_bound 1 (Eventually.of_forall ?_)) hv
  intro t
  rw [one_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (h t).trans (le_abs_self _)

theorem order_abs {u : T → ℝ} (hu : u =O[l] b) : (fun t => |u t|) =O[l] b := by
  obtain ⟨C,hc⟩ := hu.bound
  apply IsBigO.of_bound C
  filter_upwards [hc] with t ht
  simpa only [Real.norm_eq_abs,abs_abs] using ht

theorem norm_sum_components (v : E) : ‖v‖ ≤ ∑ i, |v i| := by
  calc
    _ = ‖∑ i, v i • spatialDirection i‖ := congrArg norm (direction_sum v).symm
    _ ≤ ∑ i, ‖v i • spatialDirection i‖ := norm_sum_le _ _
    _ = _ := by simp [norm_smul,spatialDirection]

theorem order_euclidean {v : T → E} (h : ∀ i, (fun t => v t i) =O[l] b) :
    (fun t => ‖v t‖) =O[l] b :=
  order_of_pointwise (order_sum (s := Finset.univ) (fun i => order_abs (h i)))
    (fun t => by simpa only [abs_norm] using norm_sum_components (v t))

def momentumVector (A H : Field) (y : E) : E :=
  WithLp.toLp 2 fun i => momentumDensity (toTensor A) (toTensor H) y i

def flatVector (H : Field) (y : E) : E :=
  WithLp.toLp 2 fun i => linearMomentum H i y

variable {G K : T → Field} {x : T → E} (h : NearFlat l b G K x)
include h

theorem NearFlat.inverse_norm_error :
    (fun t => matrixError (toTensor (G t) (x t))⁻¹) =O[l] b :=
  order_sum (s := Finset.univ) fun i => order_sum (s := Finset.univ) fun j =>
    order_abs (h.inverse_difference i j)

theorem NearFlat.flat_momentum_order :
    (fun t => ‖flatVector (K t) (x t)‖) =O[l] b :=
  order_euclidean fun i => (h.momentum_expansion i).main

theorem NearFlat.momentum_order :
    (fun t => ‖momentumVector (G t) (K t) (x t)‖) =O[l] b :=
  order_euclidean fun i => (h.momentum_expansion i).order h.small

theorem NearFlat.momentum_error :
    (fun t => ‖momentumVector (G t) (K t) (x t) - flatVector (K t) (x t)‖) =O[l] sqScale b :=
  order_euclidean fun i => (h.momentum_expansion i).error

theorem NearFlat.momentum_norm_error :
    (fun t => Real.sqrt (momentumNormSq (toTensor (G t)) (toTensor (K t)) (x t)) -
      ‖momentumVector (G t) (K t) (x t)‖) =O[l] sqScale b :=
  order_of_pointwise (h.inverse_norm_error.mul h.momentum_order) fun t =>
    norm_comparison (toTensor (G t) (x t))⁻¹ (momentumVector (G t) (K t) (x t))

end JSPPenrose.RestCorrection
