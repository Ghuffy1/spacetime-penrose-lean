import JSPPenrose.PhysicalCurrentSubsequence

/-! An exterior energy inequality uniform in position for the limiting fields. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison
variable [T2Space M]
variable (P : ExhaustionData data)

open CompactFlatHessian IntrinsicFixedProfileSecondMap PreparedHolderProblem


open Bornology Exterior

variable {P} {e : SmoothCoordinateChart M} {u : ℕ → P.Solution} {x : ℕ → SpatialPoint}


theorem exterior_uniformity (Q : SpatialPoint → ℝ → Prop)
    (v : SpatialPoint → ℝ) (hb : ∃ C > (0:ℝ), ∃ r > (0:ℝ), ∀ y : SpatialPoint,
      r < ‖y‖ → |v y| ≤ C * radial 1 y)
    (hs : ∀ (k : ℕ → ℝ) (x : ℕ → SpatialPoint) (C z : ℝ),
      Tendsto k atTop atTop → Tendsto x atTop (cocompact SpatialPoint) →
      (∀ i, 0 < ‖x i‖) → (∀ i, |v (x i)| ≤ C) →
      Tendsto (fun i => ‖x i‖ * v (x i)) atTop (𝓝 z) → ∃ i, Q (x i) (k i)) :
    ∃ k > (0:ℝ), ∃ R > (1:ℝ), ∀ y : SpatialPoint, R < ‖y‖ → Q y k := by
  obtain ⟨C,hC,r,_,bound⟩ := hb
  by_contra! bad
  let k := fun i : ℕ => (i:ℝ)+2
  have hk (i) : 1 < k i := by unfold k; linarith [(Nat.cast_nonneg (α:=ℝ) i)]
  choose x hx fail using fun i =>
    bad (k i) (zero_lt_one.trans (hk i)) (max (k i) r) (lt_max_of_lt_left (hk i))
  have large : Tendsto k atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hx1 (i) := (hk i).trans (max_lt_iff.mp (hx i)).1
  have hx0 (i) := zero_lt_one.trans (hx1 i)
  have hx' : Tendsto x atTop (cocompact SpatialPoint) := by
    rw [← Metric.cobounded_eq_cocompact,← tendsto_norm_atTop_iff_cobounded]
    exact tendsto_atTop_mono (fun i => (max_lt_iff.mp (hx i)).1.le) large
  let w := fun i => ‖x i‖ * v (x i)
  have hw (i) : w i ∈ Icc (-C) C := by
    unfold w
    rw [Set.mem_Icc,← abs_le,abs_mul,abs_of_nonneg (norm_nonneg _)]
    have h := bound (x i) (max_lt_iff.mp (hx i)).2
    rw [radial,Real.rpow_neg (hx0 i).le,Real.rpow_one,← div_eq_mul_inv] at h
    rw [mul_comm]
    exact (le_div_iff₀ (hx0 i)).mp h
  obtain ⟨z,_,φ,hφ,hz⟩ := isCompact_Icc.tendsto_subseq hw
  have hc (i) : |v (x i)| ≤ C :=
    (bound (x i) (max_lt_iff.mp (hx i)).2).trans
      (mul_le_of_le_one_right hC.le (radial_le_one zero_lt_one (hx1 i).le))
  have succ := hs (fun i => k (φ i)) (fun i => x (φ i)) C z (large.comp hφ.tendsto_atTop)
    (hx'.comp hφ.tendsto_atTop) (fun i => hx0 (φ i)) (fun i => hc (φ i)) hz
  exact succ.elim fun i hi => fail (φ i) hi

theorem LocalLimit.current_coercivity (G : P.LocalLimit)
    (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M))) (hrate : 1/2 < P.rate)
    {d : ℝ} (hd : 0 < d) (hd' : d < 2) (hdp : d < P.rate + 1) :
    let U := P.endFields e G.F G.Z
    let D := P.endParameters
    ∃ k > (0:ℝ), ∃ R > (1:ℝ), ∀ y : SpatialPoint, R < ‖y‖ →
      currentGood D U y k (radial d y) := by
  intro U D
  obtain ⟨C,hC,r,_,bound⟩ := G.inverse_decay hp he hrate
  refine exterior_uniformity (fun y k => currentGood D U y k (radial d y))
    (fun y => G.Z (e.chart.symm y)) ⟨C,hC,max r 1,lt_max_of_lt_right zero_lt_one,
      fun y hy => bound y (max_lt_iff.mp hy).1⟩ ?_
  intro k x c z hk hx hx0 hc hz
  exact G.some_energy_good (k:=k) (x:=x) (z:=z) hp he hrate hd hd' hdp hk hx hx0 hc hz

end JSPPenrose.FixedProfileJet.ExhaustionData
