import JSPPenrose.ResponseEnergyLoads

/-! Testing the equation against the response itself gives a uniform estimate that retains the scaling factor. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ScaledEnergyMeas : MeasurableSpace M := borel M
local instance ScaledEnergyBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

theorem completed_drift_bound {Ω : Set M} (hcompact : IsCompact (closure Ω))
    (load : ContinuousIntrinsicMixedLoad data Ω) (v : IntrinsicH1 data Ω hcompact) :
    |(load.generatorFunctional hcompact).fromCompletion v| ≤ ‖load.magnitudeLp‖ * ‖v‖ := by
  refine UniformSpace.Completion.induction_on v ?_ ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · intro generator
    simpa only [ContinuousLinearMap.fromCompletion_apply_coe, UniformSpace.Completion.norm_coe,
      ContinuousIntrinsicMixedLoad.generatorFunctional, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk] using
      load.driftPairing_bound hcompact generator

variable [ConnectedSpace M]

theorem scaled_energy (B : ℝ) (hb : 0 ≤ B) :
    ∃ c > (0:ℝ), ∃ C ≥ (0:ℝ), ∃ D ≥ (0:ℝ), ∀ i : A.ScaledInput B,
      ∃ v : IntrinsicH1 data (interior A.cut) A.compactInterior,
        (valueMap data A.compactInterior v : M → ℝ) =ᵐ[data.volume.restrict (interior A.cut)] i.val ∧
        c * ‖v‖^2 ≤ |i.t| * (C + D*‖v‖) := by
  obtain ⟨c,hc,coerc⟩ := A.response_coercivity B hb
  obtain ⟨C,hC,bulk⟩ := A.response_integral B hb
  obtain ⟨D,hD,drift⟩ := A.response_drift_magnitude B hb
  refine ⟨c,hc,C,hC,D,hD,?_⟩
  intro i
  let d := dataAt data i.s
  let P := A.input i.s (A.scalar i.s i.Z).val i.Z.val.val
  obtain ⟨_,e,u,weak,rep⟩ := (A.solve_spec i.s (A.decode i.Z)).second
  let L := A.responseLoad i.s i.Z e
  let v := i.t • u
  have hv : (valueMap d A.compactInterior v : M → ℝ) =ᵐ[data.volume.restrict (interior A.cut)] i.val := by
    unfold v
    rw [map_smul]
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul i.t (valueMap d A.compactInterior u)),rep]
      with x h he
    exact h.trans (congrArg (fun y => i.t * y) he)
  refine ⟨v,hv,?_⟩
  have h1 : ∀ᵐ x ∂data.volume.restrict (interior A.cut), |valueMap d A.compactInterior v x| ≤ 1 := by
    filter_upwards [hv,ae_restrict_mem isOpen_interior.measurableSet] with x hx hi
    rw [hx]
    exact ((i.out.val.norm_le_iff zero_le_one).mp i.small x (interior_subset hi)).1
  have b : |inner ℝ L.bulkLp (valueMap d A.compactInterior v)| ≤ C :=
    (A.response_bulk_action i.s i.Z e v h1).trans (bulk i.s i.path i.Z i.bound)
  have d₀ := (completed_drift_bound A.compactInterior L v).trans
    (mul_le_mul_of_nonneg_right (drift i.s i.path i.Z i.bound e) (norm_nonneg v))
  have load : |L.functional A.compactInterior v| ≤ C + D * ‖v‖ := by
    change |inner ℝ L.bulkLp (valueMap d A.compactInterior v) +
      (L.generatorFunctional A.compactInterior).fromCompletion v| ≤ _
    exact (abs_add_le _ _).trans (add_le_add b d₀)
  have balance : e.coefficient.form A.compactInterior u v = L.functional A.compactInterior v :=
    (original_cut_functional_iff d P (interior A.cut) isOpen_interior (fun x _ => A.geom.interior x)
      A.compactInterior e u).mp weak v
  have scale : e.coefficient.form A.compactInterior v v =
      i.t * L.functional A.compactInterior v := by
    rw [← balance]
    change e.coefficient.form A.compactInterior (i.t • u) v = _
    exact congrArg (fun F => F v) (map_smul (e.coefficient.form A.compactInterior) i.t u)
  apply (coerc i.s i.Z i.bound e v).trans
  rw [scale]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left load (abs_nonneg _)

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
