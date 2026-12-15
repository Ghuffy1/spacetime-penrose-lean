import JSPPenrose.ExhaustionEndGeometry
import JSPPenrose.CoordinateCurvatureJets
import JSPPenrose.ComponentwiseDecay
import JSPPenrose.ExteriorRayLimits

/-! Christoffel symbols and their derivatives as continuous functions of the rescaled metric jet near Euclidean data. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace JSPPenrose.FixedProfileJet.Exterior
open CollarCoordinates Matrix Filter Set SmoothCoordinateChart
open scoped Topology Matrix.Norms.Elementwise

theorem scaled_christoffel (m : CovariantTensor) (F : SpatialIndex → CovariantTensor)
    (r : ℝ) (i j k : SpatialIndex) :
    metricChristoffelJet m (r • F) i j k = r*metricChristoffelJet m F i j k := by
  unfold metricChristoffelJet
  rw [mul_div_assoc',Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.smul_apply,Matrix.smul_apply,smul_eq_mul]; ring

theorem scaled_dchristoffel (m : CovariantTensor) (F : SpatialIndex → CovariantTensor)
    (S : SpatialIndex → SpatialIndex → CovariantTensor) (r : ℝ) (i j k l : SpatialIndex) :
    metricChristoffelDerivativeJet m (r • F) (r^2 • S) i j k l =
      r^2*metricChristoffelDerivativeJet m F S i j k l := by
  unfold metricChristoffelDerivativeJet
  rw [mul_div_assoc',Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  simp only [Pi.smul_apply,Matrix.smul_apply,smul_eq_mul]
  have h : (∑ a, ∑ b, m⁻¹ j a * (r*F i a b)*m⁻¹ b z) =
      r*(∑ a, ∑ b, m⁻¹ j a * F i a b * m⁻¹ b z) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [h]
  ring

abbrev MetricPair := CovariantTensor × (SpatialIndex → CovariantTensor) ×
  (SpatialIndex → SpatialIndex → CovariantTensor)

theorem christoffel_continuity (a b c d : SpatialIndex) :
    ContinuousAt (fun m : MetricPair => metricChristoffelJet m.1 m.2.1 b c d)
      ((1,0,0) : MetricPair) ∧
    ContinuousAt (fun m : MetricPair => metricChristoffelDerivativeJet m.1 m.2.1 m.2.2 a b c d)
      ((1,0,0) : MetricPair) := by
  let m₀ := ((1 : CovariantTensor),(0 : SpatialIndex → CovariantTensor),(0 : SpatialIndex → SpatialIndex → CovariantTensor))
  have hinv : ContinuousAt (fun m : CovariantTensor => m⁻¹) 1 := by
    apply continuousAt_matrix_inv
    rw [Matrix.det_one]
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext fun _ => Ring.inverse_eq_inv _]
    exact continuousAt_inv₀ (by norm_num : (1:ℝ) ≠ 0)
  have hinv' : ContinuousAt (fun m : CovariantTensor × (SpatialIndex → CovariantTensor) × (SpatialIndex → SpatialIndex → CovariantTensor) => m.1⁻¹) m₀ :=
    (show ContinuousAt (fun m : CovariantTensor => m⁻¹) m₀.1 from hinv).comp
      (show ContinuousAt (fun m : CovariantTensor × (SpatialIndex → CovariantTensor) × (SpatialIndex → SpatialIndex → CovariantTensor) => m.1) m₀ from continuousAt_fst)
  let T := CovariantTensor × (SpatialIndex → CovariantTensor) × (SpatialIndex → SpatialIndex → CovariantTensor)
  have hi (a b : SpatialIndex) : ContinuousAt (fun m : T => m.1⁻¹ a b) m₀ :=
    ((continuous_apply b).continuousAt).comp (((continuous_apply a).continuousAt).comp hinv')
  have hf (a b d : SpatialIndex) : ContinuousAt (fun m : T => m.2.1 a b d) m₀ := by dsimp [T]; fun_prop
  have hs (a b d l : SpatialIndex) : ContinuousAt (fun m : T => m.2.2 a b d l) m₀ := by dsimp [T]; fun_prop
  have hch (a b d : SpatialIndex) : ContinuousAt (fun m : T => metricChristoffelJet m.1 m.2.1 a b d) m₀ := by
    unfold metricChristoffelJet
    apply ContinuousAt.div_const
    apply tendsto_finsetSum Finset.univ
    intro l _
    exact (hi a l).mul (((hf b l d).add (hf d b l)).sub (hf l b d))
  have hdch (a b d z : SpatialIndex) : ContinuousAt (fun m : T => metricChristoffelDerivativeJet m.1 m.2.1 m.2.2 a b d z) m₀ := by
    unfold metricChristoffelDerivativeJet
    apply ContinuousAt.div_const
    apply tendsto_finsetSum Finset.univ
    intro l _
    have sum : ContinuousAt (fun m : T =>
        ∑ u, ∑ v, m.1⁻¹ b u * m.2.1 a u v * m.1⁻¹ v l) m₀ := by
      apply tendsto_finsetSum Finset.univ
      intro u _
      apply tendsto_finsetSum Finset.univ
      intro v _
      exact ((hi b u).mul (hf a u v)).mul (hi v l)
    exact (sum.neg.mul (((hf d l z).add (hf z d l)).sub (hf l d z))).add
      ((hi b l).mul (((hs a d l z).add (hs a z d l)).sub (hs a l d z)))

  exact ⟨hch b c d,hdch a b c d⟩

end JSPPenrose.FixedProfileJet.Exterior
