import JSPPenrose.LinearChartEquation

/-! A bound for a regular scaled representative passes to the scaled weak gradient on every interior subdomain. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
namespace JSPPenrose.CompactFlatHessian
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

theorem LinearChartEquation.scaled_slope {V U : Set SpatialPoint} {A : TensorField} {u g : SpatialPoint → ℝ}
    (eq : LinearChartEquation V u A g) (hv : IsOpen V) (hu : IsOpen U) (sub : U ⊆ V)
    (t H : ℝ) (v : SpatialPoint → ℝ)
    (reg : ContDiffOn ℝ 1 v U) (same : EqOn (fun x => t * u x) v U)
    (bd : ∀ x ∈ U, ‖gradient v x‖ ≤ H) :
    ∀ᵐ x ∂volume.restrict U, ‖t • vectorOfClasses (fun i => eq.graph i.succ) x‖ ≤ H := by
  let G := vectorOfClasses (fun i => eq.graph i.succ)
  let r := t • eq.graph
  have hr : r ∈ W12 V := (W12 V).smul_mem _ eq.mem
  have hg : vectorOfClasses (fun i => r i.succ) = t • G :=
    DeGiorgi.vectorOfClasses_smul t (fun i => eq.graph i.succ)
  let q := localGraphRestriction hv.measurableSet U r
  have hq : q ∈ W12 U :=
    localGraphRestriction_mem_W12 hv.measurableSet hu.measurableSet sub _ hr
  have hval : (q 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict U] v := by
    apply (localGraphRestriction_ae hv.measurableSet hu.measurableSet sub r 0).trans
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sub (Lp.coeFn_smul t (eq.graph 0)),
      ae_restrict_of_ae_restrict_of_subset sub eq.value,ae_restrict_mem hu.measurableSet] with x hs he hx
    exact (hs.trans (congrArg (fun y => t * y) he)).trans (same hx)
  have he : vectorOfClasses (fun i => r i.succ) =ᵐ[volume.restrict V] (fun x => t • G x) := by
    rw [hg]; exact Lp.coeFn_smul t G
  have part := ManifoldMixedGraph.coordinate_partials_eq_of_mem_W12 hu q hq v reg hval
  filter_upwards [ae_restrict_of_ae_restrict_of_subset sub he,ae_restrict_mem hu.measurableSet,
    ae_restrict_of_ae_restrict_of_subset sub (vectorOfClasses_ae (fun i => r i.succ)),
    ae_all_iff.mpr part,ae_all_iff.mpr (fun i : SpatialIndex =>
      localGraphRestriction_ae hv.measurableSet hu.measurableSet sub r i.succ)] with x hc hx hh hp hlocal
  have h : t • G x = gradient v x := by
    rw [← hc,hh]
    ext i
    exact (hlocal i).symm.trans ((hp i).trans (gradient_coordinate_apply v x i).symm)
  change ‖t • G x‖ ≤ H
  rw [h]
  exact bd x hx

end JSPPenrose.CompactFlatHessian
