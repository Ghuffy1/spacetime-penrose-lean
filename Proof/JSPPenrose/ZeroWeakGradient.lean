module

public import JSPPenrose.WeakGradientConstancy
public import EllipticPdes.Sobolev.GraphLattice
public import EllipticPdes.Regularity.Local.WeakSolution

/-!
A local weak-gradient graph with zero derivative is almost everywhere
constant on a ball. In particular, a graph whose values lie in two
distinct levels is constant. The derivative on the two levels is derived
from the Sobolev level-set identity.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding

theorem ae_constant_of_zero_weak_gradient
    {dimension : ℕ} (hdimension : 0 < dimension)
    {center : EuclideanSpace ℝ (Fin dimension)} {radius : ℝ} (hradius : 0 < radius)
    {value : EuclideanSpace ℝ (Fin dimension) → ℝ}
    {derivative : Fin dimension → EuclideanSpace ℝ (Fin dimension) → ℝ}
    (hvalue : IntegrableOn value (ball center radius) volume)
    (hweak : HasWeakGradOn (ball center radius) value derivative)
    (hzero : ∀ index, derivative index =ᵐ[volume.restrict (ball center radius)] 0) :
    ∃ constant : ℝ, value =ᵐ[volume.restrict (ball center radius)] fun _ => constant := by
  letI : Nonempty (Fin dimension) := ⟨⟨0, hdimension⟩⟩
  have hweakZero : HasWeakGradOn (ball center radius) value (fun _ _ => 0) := by
    intro test hsmooth hsupport hsubset index
    refine (hweak test hsmooth hsupport hsubset index).trans ?_
    apply congrArg Neg.neg
    apply integral_congr_ae
    filter_upwards [hzero index] with point hpoint
    change derivative index point = 0 at hpoint
    change derivative index point * test point = 0 * test point
    rw [hpoint]
  have hzeroIntegrable : ∀ index : Fin dimension,
      LocallyIntegrableOn (fun _ : EuclideanSpace ℝ (Fin dimension) => (0 : ℝ))
        (ball center radius) volume :=
    fun _ => IntegrableOn.locallyIntegrableOn
      (integrable_zero (EuclideanSpace ℝ (Fin dimension)) ℝ
        (volume.restrict (ball center radius)))
  have hfrechet := (hasWeakGradOn_iff_hasWeakFDerivOn isOpen_ball
    hvalue.locallyIntegrableOn hzeroIntegrable).mp hweakZero
  apply WeakGradientConstancy.ae_constant_of_zero_weak_derivative_ball
    center hradius value hvalue
  have hzeroCLM : gradCLM (fun (_ : Fin dimension)
      (_ : EuclideanSpace ℝ (Fin dimension)) => (0 : ℝ)) =
      (0 : EuclideanSpace ℝ (Fin dimension) → EuclideanSpace ℝ (Fin dimension) →L[ℝ] ℝ) := by
    funext point
    ext vector
    simp only [gradCLM, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, zero_mul, Finset.sum_const_zero, Pi.zero_apply, ContinuousLinearMap.zero_apply]
  rw [hzeroCLM] at hfrechet
  exact hfrechet

theorem ae_constant_of_binary_weak_graph
    {dimension : ℕ} (hdimension : 0 < dimension)
    {center : EuclideanSpace ℝ (Fin dimension)} {radius : ℝ} (hradius : 0 < radius)
    (graph : H1amb (ball center radius)) (hgraph : graph ∈ W12 (ball center radius))
    (first second : ℝ)
    (hbinary : ∀ᵐ point ∂volume.restrict (ball center radius),
      graph 0 point = first ∨ graph 0 point = second) :
    ∃ constant : ℝ, (graph 0 : EuclideanSpace ℝ (Fin dimension) → ℝ)
      =ᵐ[volume.restrict (ball center radius)] fun _ => constant := by
  let general := (EllipticPdes.H1Graph.h1Equiv (ball center radius)).symm graph
  have hgeneral : general ∈ EllipticPdes.H1Graph.W12 volume (ball center radius) := by
    apply (EllipticPdes.H1Graph.h1Equiv_mem_W12_iff general).mp
    simpa only [general, LinearIsometryEquiv.apply_symm_apply] using hgraph
  have hfirst := EllipticPdes.H1Graph.ae_gradL_eq_zero_of_fnL_eq isOpen_ball hgeneral first
  have hsecond := EllipticPdes.H1Graph.ae_gradL_eq_zero_of_fnL_eq isOpen_ball hgeneral second
  have hgradient : (EllipticPdes.H1Graph.gradL general :
      EuclideanSpace ℝ (Fin dimension) → EuclideanSpace ℝ (Fin dimension))
      =ᵐ[volume.restrict (ball center radius)]
        fun point => WithLp.toLp 2 (fun index => graph index.succ point) := by
    change (EllipticPdes.H1Graph.piLpLpₗ (volume.restrict (ball center radius))
      (WithLp.toLp 2 (fun index => graph index.succ)) :
      EuclideanSpace ℝ (Fin dimension) → EuclideanSpace ℝ (Fin dimension)) =ᵐ[_] _
    exact EllipticPdes.H1Graph.coeFn_piLpLpₗ _ _
  have hzero (index : Fin dimension) : (graph index.succ : EuclideanSpace ℝ (Fin dimension) → ℝ)
      =ᵐ[volume.restrict (ball center radius)] 0 := by
    filter_upwards [hfirst, hsecond, hgradient, hbinary] with point hfirstAt hsecondAt hvector hlevels
    have hvanish : EllipticPdes.H1Graph.gradL general point = 0 :=
      hlevels.elim hfirstAt hsecondAt
    have hcomponent := congrArg (fun vector : EuclideanSpace ℝ (Fin dimension) => vector index)
      (hvector.symm.trans hvanish)
    exact hcomponent
  exact ae_constant_of_zero_weak_gradient hdimension hradius
    ((Lp.memLp (graph 0)).integrable (by norm_num))
    (EllipticPdes.Extension.hasWeakGradOn_of_mem_W12 hgraph) hzero

end

end JSPPenrose.NonlinearEvans
