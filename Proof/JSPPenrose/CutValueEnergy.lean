import JSPPenrose.CommonBoundedJet
import JSPPenrose.ResponseIntegral

/-! A uniform local modulus turns a nontrivial value into a fixed amount of physical L² energy. Every boundary neighborhood meets the interior in positive volume. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance CutValueEnergyMeas : MeasurableSpace M := borel M
local instance CutValueEnergyBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

theorem CommonBoundedJetAt.modulus {ι : Type*} {D : Set M} {F : ι → M → ℝ} {p : M}
    (jets : CommonBoundedJetAt D F p) (hp : p ∈ D) (ε : ℝ) (he : 0 < ε) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∀ i, ∀ x ∈ U ∩ D, |F i x - F i p| < ε := by
  obtain ⟨e,src,R,hR,_,_,_,_,L,hL,germs⟩ := jets
  let r := min R (ε/L)
  have hr : 0 < r := lt_min hR (div_pos he hL)
  refine ⟨e.representativeNeighborhood (ball (e.chart p) r),
    e.isOpen_representativeNeighborhood isOpen_ball,⟨src,show e.chart p ∈ ball (e.chart p) r from mem_ball_self hr⟩,?_⟩
  intro i x hx
  obtain ⟨w,_,eq,_,_,lip⟩ := germs i
  have near : dist (e.chart x) (e.chart p) < r := hx.1.2
  have hit := near.trans_le (min_le_left R (ε/L))
  rw [eq ⟨⟨hx.1.1,hit⟩,hx.2⟩,eq ⟨⟨src,show e.chart p ∈ ball (e.chart p) R from mem_ball_self hR⟩,hp⟩]
  apply (lip _ (mem_ball_self hR) _ hit).trans_lt
  rw [mul_comm]
  exact (lt_div_iff₀ hL).mp (near.trans_le (min_le_right _ _))

theorem cut_nonzero_energy (F : M → ℝ) (v : IntrinsicH1 data (interior A.cut) A.compactInterior)
    (hv : (valueMap data A.compactInterior v : M → ℝ) =ᵐ[data.volume.restrict (interior A.cut)] F)
    (U : Set M) (hU : MeasurableSet U) {c : ℝ} (hc : 0 ≤ c) (large : ∀ x ∈ U ∩ interior A.cut, c ≤ |F x|) :
    data.volume.real (U ∩ interior A.cut) * c^2 ≤ ‖v‖^2 := by
  let V := U ∩ interior A.cut
  let g := valueMap data A.compactInterior v
  have sub : V ⊆ interior A.cut := inter_subset_right
  let : IsFiniteMeasure (data.volume.restrict V) := isFiniteMeasure_restrict.mpr
    ((measure_mono sub).trans_lt A.cut_volume_lt_top).ne
  have integrable : Integrable (fun x => g x * g x) data.volume :=
    (Lp.memLp g).integrable_mul (Lp.memLp g)
  have pos : 0 ≤ᵐ[data.volume] (fun x => g x * g x) :=
    Eventually.of_forall (fun x => mul_self_nonneg _)
  calc
    _ = ∫ _x in V, c^2 ∂data.volume := by rw [setIntegral_const,smul_eq_mul]
    _ ≤ ∫ x in V, g x * g x ∂data.volume := by
      apply integral_mono_ae (integrable_const _) integrable.integrableOn
      filter_upwards [ae_restrict_mem (hU.inter isOpen_interior.measurableSet),
        ae_restrict_of_ae_restrict_of_subset sub hv] with x hx he
      change c^2 ≤ g x * g x
      rw [← pow_two]
      have h : c ≤ |g x| := by change g x = _ at he;rw [he]; exact large x hx
      exact (sq_le_sq₀ hc (abs_nonneg _)).mpr h |>.trans_eq (sq_abs _)
    _ ≤ ∫ x, g x * g x ∂data.volume := integral_mono_measure
      Measure.restrict_le_self pos integrable
    _ = ‖g‖^2 := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      simp only [Real.inner_apply]
    _ ≤ _ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg v)).mpr
      (valueMap_norm_le data A.compactInterior v)

theorem local_small_of_energy {ι : Type*} {F : ι → M → ℝ} {p : M}
    (hp : p ∈ A.cut) (jets : CommonBoundedJetAt A.cut F p) (ε : ℝ) (he : 0 < ε) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ b > (0:ℝ), ∀ i,
    ∀ v : IntrinsicH1 data (interior A.cut) A.compactInterior,
      (valueMap data A.compactInterior v : M → ℝ) =ᵐ[data.volume.restrict (interior A.cut)] F i →
      ‖v‖^2 < b → ∀ q ∈ U ∩ A.cut, |F i q| ≤ ε := by
  obtain ⟨U,op,hit,small⟩ := jets.modulus hp (ε/4) (by linarith)
  have hcl : p ∈ closure (interior A.cut) := by rwa [A.denseInterior]
  have ne := _root_.mem_closure_iff.mp hcl U op hit
  let : data.volume.IsOpenPosMeasure := data.volume_isOpenPosMeasure
  have pos : 0 < data.volume.real (U ∩ interior A.cut) := ENNReal.toReal_pos
    ((op.inter isOpen_interior).measure_pos _ ne).ne'
    ((measure_mono inter_subset_right).trans_lt A.cut_volume_lt_top).ne
  refine ⟨U,op,hit,_,mul_pos pos (sq_pos_of_pos (by linarith : 0 < ε/2)),?_⟩
  intro i v hv low q hq
  by_contra! big
  apply (not_le.mpr low)
  apply A.cut_nonzero_energy (F i) v hv U op.measurableSet (by linarith)
  intro x hx
  have hq' := small i q hq
  have hx' := small i x ⟨hx.1,interior_subset hx.2⟩
  have d := abs_sub_abs_le_abs_sub (F i q) (F i p)
  have d' := abs_sub_abs_le_abs_sub (F i p) (F i x)
  rw [abs_sub_comm (F i p) (F i x)] at d'
  linarith

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
