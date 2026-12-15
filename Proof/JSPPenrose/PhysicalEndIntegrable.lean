import JSPPenrose.PhysicalCurrentCoercive
import JSPPenrose.ExteriorTailIntegral

/-! The coordinate energy inequality implies absolute integrability of the physical source on either end. -/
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

local instance PhysicalEndIntegrableMeas : MeasurableSpace M := borel M
local instance PhysicalEndIntegrableBorel : BorelSpace M := ⟨rfl⟩

open Bornology Exterior

variable {P} {e : SmoothCoordinateChart M} {u : ℕ → P.Solution} {x : ℕ → SpatialPoint}


theorem charge_drop {k v w u b a g m : ℝ} (hk : 0 < k) (he : w = u)
    (h : k⁻¹ * (|u| + g^2 + m^2 + a^2) < v+b^2) :
    k⁻¹ * (|w| + a^2) ≤ v+b^2 := by
  rw [he]
  apply le_trans _ h.le
  exact mul_le_mul_of_nonneg_left (add_le_add
    (le_trans (le_add_of_nonneg_right (sq_nonneg g)) (le_add_of_nonneg_right (sq_nonneg m)))
    le_rfl) (inv_nonneg.mpr hk.le)

attribute [local irreducible] currentGood Parameters.charge Parameters.cost Parameters.current
  Parameters.secondRhs spatialDivergence

theorem exterior_of_current (D : Parameters) (U : Fields) (f : SpatialPoint → ℝ)
    {R a k d : ℝ} (hR : R < a) (ha : 1 < a) (hk : 0 < k) (hd : 3 < 2*d)
    (hc : ∀ x, a ≤ ‖x‖ → ContDiffAt ℝ 1 (D.current U) x)
    (he : ∀ x, a ≤ ‖x‖ → f x = D.secondRhs U x)
    (hb : ∀ x, R < ‖x‖ → currentGood D U x k (radial d x)) :
    ExteriorBound f (D.current U) a k d := by
  refine ExteriorBound.mk ha hk hd hc ?_
  intro x hx
  have h' := hb x (hR.trans_le hx)
  unfold currentGood Parameters.charge Parameters.cost at h'
  exact charge_drop hk (he x hx) h'

theorem LocalLimit.integrable_end (G : P.LocalLimit)
    (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M))) (hrate : 1/2 < P.rate) :
    ∃ r : ℝ, IntegrableOn (P.bulk G.F G.Z) (chartOuterTail e r) data.volume := by
  let f := fun x => e.volumeDensity data x * P.bulk G.F G.Z (e.chart.symm x)
  obtain ⟨d,hd,hsmall⟩ := exists_between (show (3/2:ℝ) < min 2 (P.rate + 1) by
    rw [lt_min_iff]
    exact ⟨by norm_num,by linarith only [hrate]⟩)
  obtain ⟨hd',hdp⟩ := lt_min_iff.mp hsmall
  obtain ⟨k,hk,R,hR,bd⟩ := G.current_coercivity hp he hrate
    (by linarith only [hd] : 0 < d) hd' hdp
  obtain ⟨K,hK,reg⟩ := mem_cocompact.mp
    ((P.end_conditions e he).1.and ((G.end_equations hp he).and (G.current_C1 hp he hrate)))
  obtain ⟨s,_,hs⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨a,ha⟩ := exists_gt (max R s)
  obtain ⟨ha₁,ha₂⟩ := max_lt_iff.mp ha
  have ha₀ := hR.trans ha₁
  let S := {x : SpatialPoint | a ≤ ‖x‖}
  have out (x) (hx : x ∈ S) : x ∉ K :=
    fun h => (hs x h).not_gt (ha₂.trans_le hx)
  have ht : S ⊆ e.chart.target := fun x hx => (reg (out x hx)).1
  obtain ⟨_,eq⟩ := P.chartBulk_eq e ht G.F G.Z (fun _ _ => G.first_equation.1 _)
    (fun _ _ => G.regular.2 _)
  have hc : ContinuousOn (P.bulk G.F G.Z ∘ e.chart.symm) S :=
    G.continuous_bulk.comp_continuousOn (e.chart.continuousOn_symm.mono ht)
  have hf : ContinuousOn f S := ((e.volumeDensity_continuousOn data).mono ht).mul hc
  have h : ExteriorBound f (P.endParameters.current (P.endFields e G.F G.Z)) a k d := by
    exact exterior_of_current P.endParameters (P.endFields e G.F G.Z) f ha₁ ha₀ hk (by linarith only [hd])
      (fun y hy => (reg (out y hy)).2.2)
      (fun y hy => (eq y hy).symm.trans (reg (out y hy)).2.1.2) bd
  let V := {x : SpatialPoint | 2*a < ‖x‖}
  have sub : V ⊆ S := by
    intro x hx
    exact (show a ≤ 2*a by linarith only [ha₀]).trans (le_of_lt hx)
  have hv : V ⊆ e.chart.target := sub.trans ht
  have ho : IsOpen V := isOpen_lt continuous_const continuous_norm
  have hv' : chartOuterTail e (2*a) = e.chart.symm '' V := by
    ext p
    constructor
    · exact fun h => ⟨e.chart p,h.2,e.chart.left_inv h.1⟩
    rintro ⟨y,hy,rfl⟩
    refine ⟨e.chart.map_target (hv hy),?_⟩
    simpa only [V,mem_ofPred_eq,e.chart.right_inv (hv hy)] using hy
  refine ⟨2*a,?_⟩
  rw [hv',chart_integrability e data (fun p _ => P.geom.interior p) V ho hv _ (hc.mono sub)]
  exact h.integrable hf

end JSPPenrose.FixedProfileJet.ExhaustionData
