import JSPPenrose.DriftChangeEnergy

/-! The solution difference tested in the variable forms yields strong convergence in the common energy space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ResponseEnergyLimitMeas : MeasurableSpace M := borel M
local instance ResponseEnergyLimitBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

theorem energy_of_vanishing_errors {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → E} {z : E} {b : ℕ → ℝ} {c K : ℝ} (hc : 0 < c) (hk : 0 ≤ K)
    (hb : Tendsto b atTop (𝓝 0))
    (balance : ∀ ε > (0:ℝ), ∀ᶠ n in atTop,
      c * ‖f n-z‖^2 ≤ b n + ε*K*‖f n-z‖) :
    Tendsto f atTop (𝓝 z) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  let ε := c*δ/(2*(K+1))
  have he : 0 < ε := by unfold ε; positivity
  have coeff : ε*K < c*δ/2 := by
    have id : ε*(2*(K+1)) = c*δ := div_mul_cancel₀ _ (by positivity)
    linarith only [id,he]
  filter_upwards [balance ε he,hb.eventually (gt_mem_nhds (show 0 < c*δ^2/2 by positivity))]
    with n hn hs
  rw [dist_eq_norm]
  by_contra! h
  have sq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le h 2) hc.le
  have d := mul_le_mul_of_nonneg_left h hc.le
  have h1 := mul_le_mul_of_nonneg_right (coeff.le.trans (div_le_div_of_nonneg_right d
    (show 0 ≤ (2:ℝ) by norm_num))) (norm_nonneg (f n-z))
  linarith only [sq,h1,hn,hs]

variable [ConnectedSpace M]

theorem response_energy_limit {i : ℝ × A.Input} {s : ℕ → ℝ × A.Input}
    (hs : Tendsto s atTop (𝓝 i)) (B : ℝ) (hb : 0 ≤ B)
    (hp : i.1 ∈ Icc (0:ℝ) 4) (hbi : ‖i.2‖ ≤ B)
    (time : ∀ n, (s n).1 ∈ Icc (0:ℝ) 4) (bd : ∀ n, ‖(s n).2‖ ≤ B)
    {H : A.Input} (hY : Tendsto (fun n => A.nextField (s n).1 (s n).2) atTop (𝓝 H))
    (a : A.ResponseWitness i) (b : ∀ n, A.ResponseWitness (s n)) :
    Tendsto (fun n => (b n).u) atTop (𝓝 a.u) := by
  obtain ⟨c,hc,coerc⟩ := A.response_coercivity B hb
  obtain ⟨D,hd,mag⟩ := A.cut_magnitude_bound
  have hv : Tendsto (fun n => A.responseTest i (s n)) atTop
      (𝓝 (H.val - (A.nextField i.1 i.2).val)) :=
    ((continuous_subtype_val.tendsto H).comp hY).sub tendsto_const_nhds
  have hbulk : Tendsto (fun n => A.bulkError i (s n)) atTop (𝓝 0) :=
    A.test_integral_limit hs B hb hp hbi time bd hv
  apply energy_of_vanishing_errors hc (add_nonneg hd (norm_nonneg a.u)) hbulk
  intro ε he
  filter_upwards [A.pairings_close hs B hb hp hbi time bd ε he] with n h
  let j := s n
  let t := b n
  let v := t.u-a.u
  let F := A.cutMatrix j t.e
  let G := A.cutMatrix i a.e
  have delta := h t.e a.e
  have drift : ‖(A.loadChange i j a t).magnitudeLp‖ ≤ ε*D := by
    apply mag ε he.le
    intro x hx
    rw [A.change_drift_point]
    exact (delta x hx).2
  have load := A.response_load_change i j a t _ drift
  have change := ContinuousIntrinsicWeightedCoefficient.form_difference_le A.compactInterior
    F G ε he.le (fun x hx => (delta x hx).1) a.u v
  have left : c * ‖v‖^2 ≤ F.form A.compactInterior v v :=
    coerc j.1 j.2 (bd n) t.e v
  have balance : F.form A.compactInterior v v =
      ((A.cutLoad j t.e).functional A.compactInterior v -
       (A.cutLoad i a.e).functional A.compactInterior v) -
      (F.form A.compactInterior a.u v - G.form A.compactInterior a.u v) := by
    rw [← t.weak,← a.weak]
    change F.form A.compactInterior (t.u-a.u) v = (F.form A.compactInterior t.u v -
      G.form A.compactInterior a.u v) - _
    rw [map_sub (F.form A.compactInterior),sub_apply]
    ring
  apply left.trans
  rw [balance]
  exact (le_abs_self _).trans ((abs_sub _ _).trans
    ((add_le_add load change).trans_eq (by change _ = A.bulkError i j + ε*(D+‖a.u‖)*‖v‖; ring)))

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
