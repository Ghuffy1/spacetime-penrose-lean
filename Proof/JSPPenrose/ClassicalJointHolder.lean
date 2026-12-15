import JSPPenrose.ClassicalDivergenceHolder
import JSPPenrose.ClassicalBallJet

/-! Interior Hölder continuity of the Hessian rows by differentiation of the joint flux in the weak equation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open TopologicalSpace EllipticPdes EllipticPdes.Embedding WeakRegularizedSource
open CompactFlatHessian VectorWeakChain


theorem classical_joint_holder {R : ℝ} (hR : 0 < R) {f : SpatialPoint → ℝ}
    (reg : ∀ x ∈ ball (0:SpatialPoint) R, ContDiffAt ℝ 2 f x)
    {C α : ℝ≥0} (hα : 0 < α)
    (flux : SpatialPoint × SpatialPoint → SpatialPoint)
    (source : SpatialPoint → ℝ)
    (hflux : ContDiffOn ℝ 1 flux (ball (0:SpatialPoint) R ×ˢ (univ : Set SpatialPoint)))
    (hsource : ContinuousOn source (ball 0 R))
    (ha : HolderOnWith C α (jointFluxPrincipal flux f) (ball 0 R))
    (hb : ∀ i : SpatialIndex, HolderOnWith C α
      (fun x => -(jointFluxSpatial flux f i x + source x • spatialDirection i)) (ball 0 R))
    (symm : ∀ x ∈ ball (0:SpatialPoint) R,
      (jointFluxPrincipal flux f x : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric)
    (pos : ∃ m > (0:ℝ), ∀ v : SpatialPoint, m * ‖v‖^2 ≤ inner ℝ (jointFluxPrincipal flux f 0 v) v)
    (eq : ∀ φ : SpatialPoint → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ ball (0:SpatialPoint) R →
      (∑ k, ∫ x, flux (x, _root_.gradient f x) k * partialD k φ x) =
        ∫ x, source x * φ x) (i : SpatialIndex) :
    HolderAtZero (_root_.gradient (partialD i f)) := by
  let U := ball (0:SpatialPoint) R
  let d := R / 2
  let K := closedBall (0:SpatialPoint) d
  let V := ball (0:SpatialPoint) d
  have hK : K ⊆ U := closedBall_subset_ball (half_lt_self hR)
  have hV : V ⊆ U := ball_subset_closedBall.trans hK
  have hf : ContDiffOn ℝ 1 f U := fun x hx => ((reg x hx).of_le (by norm_num)).contDiffWithinAt
  have cg : ContinuousOn (_root_.gradient f) U :=
    (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
      (hf.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  let image := (fun x => (x,_root_.gradient f x)) '' K
  have hc : IsCompact image := (isCompact_closedBall _ _).image_of_continuousOn
    (continuousOn_id.prodMk (cg.mono hK))
  have sub : image ⊆ U ×ˢ (univ : Set SpatialPoint) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨hK hx,mem_univ _⟩
  let rows := fun k => gradCLM (classicalSecond f k)
  have hlin := linear_equation_of_joint_flux ⟨V,isOpen_ball⟩ f (hf.mono hV)
    rows (fun k => weak_classical_second_on_ball (fun x hx => reg x (hV hx)) k)
    ⟨U ×ˢ (univ : Set SpatialPoint),isOpen_ball.prod isOpen_univ⟩ flux hflux
    image hc sub (fun x hx => ⟨x,ball_subset_closedBall hx,rfl⟩)
    source ((hsource.mono hV).locallyIntegrableOn isOpen_ball.measurableSet)
    (fun φ hs hc ht => eq φ hs hc (ht.trans hV)) i
  refine classical_divergence_holder (half_pos hR)
    (fun x hx => classical_first_at (reg x (hK hx)) i) hα (ha.mono hK)
    ((hb i).mono hK) (fun x hx => symm x (hV hx)) pos ?_
  intro φ hφ
  have idrow (x) : (WithLp.toLp 2 (fun k => rows i x (spatialDirection k)) : SpatialPoint) =
      _root_.gradient (partialD i f) x := by
    ext k
    simp only [rows,spatialDirection,gradCLM_apply_single,gradient_coordinate_apply]
    rfl
  simpa only [idrow,sub_neg_eq_add,add_assoc] using hlin φ hφ.1 hφ.2.1 hφ.2.2

end JSPPenrose.FixedProfileJet.ExhaustionData
