module
public import ChartWithRemainder
public import ActualGradientHolder

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.FixedAxisFreezing
open MeasureTheory Filter Metric Set TopologicalSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NonlinearEvans
open scoped ContDiff ENNReal Topology

/-- The Hölder constants and radius precede the residual tolerance, the
function, the coefficient, and the coordinate axis. The measurability of
the corrected source is a consequence of the checked weak equation. -/
theorem exists_holder_remainder_of_coordinate_budget (center : SpatialPoint) {r ℓ S L : ℝ}
    (hr : 0<r) (hℓ : 0<ℓ) (hS : 0≤S) (hL : 0≤L) :
    ∃ ρ > (0:ℝ), ρ<r ∧ ∃ α > (0:ℝ), ∃ C≥(0:ℝ),
      ∀ (ε : ℝ) (_ : ε≤1) (axis : Fin 3) (w χ s : SpatialPoint → ℝ),
      AEStronglyMeasurable χ (volume.restrict (ball center r)) →
      (∀ᵐ x ∂volume.restrict (ball center r), ℓ≤χ x ∧ χ x≤1) →
      BudgetedChartRemainder center r (spatialDirection axis) w χ s ε S L →
      ∃ q : SpatialPoint → ℝ,
        (∀ x, |q x-w x| ≤ ((2*Real.pi)^2 : ℝ)⁻¹*ε) ∧
        ContDiffOn ℝ 1 q (ball center ρ) ∧
        HolderOnWith (Real.toNNReal C) (Real.toNNReal α) (gradient q) (ball center ρ) := by
  obtain ⟨ρ,hρ,hρr,α,hα,C,hC,hholder⟩ := FixedAxis.exists_uniform_inhomogeneous_fixed_axis_gradient_holder
    center r ℓ L (2*L) (S+1) hr hℓ hL (by positivity) (by positivity)
  refine ⟨ρ,hρ,hρr,α,hα,C,hC,?_⟩
  intro ε hε axis w χ s hχ hχr hfamily
  obtain ⟨q,v,first,second,_,_,hc,_,hclose,hweak,hweak2,h1,h2,⟨G,hG,hGv,hGj,hbounds,hvec⟩,heq,hsize⟩ := hfamily
  let F := fun x => -(s x+v x)
  let tr := fun x => (∑ i, second i x (EuclideanSpace.single i 1)) +
    (χ x-1)*second axis x (EuclideanSpace.single axis 1)
  have ht : tr =ᵐ[volume.restrict (ball center r)] F := by
    filter_upwards [heq] with x hx
    have hid (k : Fin 3) (z : ℝ) (H : Fin 3 → Fin 3 → ℝ) :
        (∑ i, ∑ j, axialPrincipalMatrix z (spatialDirection k) i j * H i j) =
        (∑ i, H i i) + (z-1)*H k k := by
      classical
      fin_cases k <;> simp [Fin.sum_univ_three,axialPrincipalMatrix,axialProjection,
        spatialDirection,PiLp.single_apply,Matrix.one_apply,Matrix.sub_apply,Matrix.smul_apply] <;> ring
    rw [hid axis (χ x) (fun i j => second j x (EuclideanSpace.single i 1))] at hx
    exact neg_eq_iff_eq_neg.mp hx
  have hTm : AEStronglyMeasurable tr (volume.restrict (ball center r)) := by
    apply AEStronglyMeasurable.add
    · exact Finset.aestronglyMeasurable_fun_sum Finset.univ (fun i _ => (h2 i i).aestronglyMeasurable)
    · exact (hχ.sub aestronglyMeasurable_const).mul (h2 axis axis).aestronglyMeasurable
  have hFm : AEStronglyMeasurable F (volume.restrict (ball center r)) := hTm.congr ht
  have hFb : ∀ᵐ x ∂volume.restrict (ball center r), |F x| ≤ S+1 :=
    (ae_restrict_mem isOpen_ball.measurableSet).mono (fun x hx => by
      simpa only [F,abs_neg] using (hsize x hx).trans (add_le_add_right hε S))
  have hg : (h1 axis).toLp (first axis) = G axis.succ :=
    Lp.ext ((h1 axis).coeFn_toLp.trans (hGj axis).symm)
  exact ⟨q,hclose,hholder q first second hc hweak hweak2 h1 h2 G hG hGv hGj hvec axis χ F
    hχ hχr hFm hFb ht (by rw [hg]; exact hbounds axis)⟩

end JSPPenrose.FixedAxisFreezing
#print axioms JSPPenrose.FixedAxisFreezing.exists_holder_remainder_of_coordinate_budget
