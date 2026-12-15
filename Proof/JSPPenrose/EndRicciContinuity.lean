import JSPPenrose.ExhaustionEndGeometry
import JSPPenrose.CoordinateCurvatureJets
import JSPPenrose.ComponentwiseDecay

/-! Algebraic scaling and continuity of the Ricci entries as functions of the metric jet. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000
namespace JSPPenrose.FixedProfileJet.EndBarrier
open CollarCoordinates Matrix Filter Set SmoothCoordinateChart
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise

private theorem scaled_christoffel (m : CovariantTensor) (F : SpatialIndex → CovariantTensor)
    (r : ℝ) (i j k : SpatialIndex) :
    metricChristoffelJet m (r • F) i j k = r*metricChristoffelJet m F i j k := by
  unfold metricChristoffelJet
  rw [mul_div_assoc',Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.smul_apply,Matrix.smul_apply,smul_eq_mul]; ring

private theorem scaled_dchristoffel (m : CovariantTensor) (F : SpatialIndex → CovariantTensor)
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

theorem scaled_ricci (m : CovariantTensor) (F : SpatialIndex → CovariantTensor)
    (S : SpatialIndex → SpatialIndex → CovariantTensor) (r : ℝ) (i j : SpatialIndex) :
    metricRicciJet m (r • F) (r^2 • S) i j = r^2*metricRicciJet m F S i j := by
  unfold metricRicciJet
  simp only [scaled_christoffel,scaled_dchristoffel,mul_add,Finset.mul_sum,mul_sub]
  refine congrArg₂ (fun x y : ℝ => x+y) rfl ?_
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring


theorem ricci_cont_at_flat (i j : SpatialIndex) :
    ContinuousAt (fun m : CovariantTensor × (SpatialIndex → CovariantTensor) × (SpatialIndex → SpatialIndex → CovariantTensor) =>
      metricRicciJet m.1 m.2.1 m.2.2 i j)
      ((1 : CovariantTensor),(0 : SpatialIndex → CovariantTensor),(0 : SpatialIndex → SpatialIndex → CovariantTensor)) := by
  let m₀ := ((1 : CovariantTensor),(0 : SpatialIndex → CovariantTensor),(0 : SpatialIndex → SpatialIndex → CovariantTensor))
  have hinv : ContinuousAt (fun m : CovariantTensor => m⁻¹) 1 := by
    apply continuousAt_matrix_inv
    rw [Matrix.det_one]
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext fun _ => Ring.inverse_eq_inv _]
    exact continuousAt_inv₀ (by norm_num : (1:ℝ) ≠ 0)
  let J := fun m : CovariantTensor × (SpatialIndex → CovariantTensor) × (SpatialIndex → SpatialIndex → CovariantTensor) =>
    metricRicciJet m.1 m.2.1 m.2.2 i j
  have hinv' : ContinuousAt (fun m : CovariantTensor × (SpatialIndex → CovariantTensor) × (SpatialIndex → SpatialIndex → CovariantTensor) => m.1⁻¹) m₀ :=
    (show ContinuousAt (fun m : CovariantTensor => m⁻¹) m₀.1 from hinv).comp
      (show ContinuousAt (fun m : CovariantTensor × (SpatialIndex → CovariantTensor) × (SpatialIndex → SpatialIndex → CovariantTensor) => m.1) m₀ from continuousAt_fst)
  have hcont : ContinuousAt J m₀ := by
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
    have sumAt {f : SpatialIndex → T → ℝ} (hf : ∀ i, ContinuousAt (f i) m₀) :
        ContinuousAt (fun m => ∑ i, f i m) m₀ :=
      tendsto_finsetSum Finset.univ (fun i _ => hf i)
    let D := fun a b d z (m : T) => metricChristoffelDerivativeJet m.1 m.2.1 m.2.2 a b d z
    let C := fun a b d (m : T) => metricChristoffelJet m.1 m.2.1 a b d
    have first := sumAt (f:=fun u m => D u u i j m - D j u i u m)
      (fun u => (hdch u u i j).sub (hdch j u i u))
    let Q := fun u v (m : T) => C u u v m*C v i j m-C u j v m*C v i u m
    have second := sumAt (f:=fun u m => ∑ v, Q u v m)
      (fun u => sumAt (f:=Q u)
        (fun v => ((hch u u v).mul (hch v i j)).sub ((hch u j v).mul (hch v i u))))
    exact first.add second

  exact hcont

end JSPPenrose.FixedProfileJet.EndBarrier
