import JSPPenrose.HolderFirstJet
import JSPPenrose.LinearizedCenter
import JSPPenrose.ClassicalBallJet

/-! A third derivative by linearizing the divergence equation once and applying the interior estimate to each partial derivative. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open TopologicalSpace EllipticPdes EllipticPdes.Embedding WeakRegularizedSource
open CompactFlatHessian VectorWeakChain


theorem joint_three {R : ℝ} (hR : 0 < R) {f : SpatialPoint → ℝ}
    (reg : ∀ x ∈ ball (0:SpatialPoint) R, ContDiffAt ℝ 2 f x)
    (hh : ∀ i, HolderAtZero (_root_.gradient (partialD i f)))
    (flux : SpatialPoint × SpatialPoint → SpatialPoint) (source : SpatialPoint → ℝ)
    (hflux : ContDiffOn ℝ 1 flux (ball (0:SpatialPoint) R ×ˢ (univ : Set SpatialPoint)))
    (hsource : ContinuousOn source (ball 0 R))
    (pos : ∀ x ∈ ball (0:SpatialPoint) R, PositiveFieldAt (jointFluxPrincipal flux f) x)
    (hcoeff : FirstHolder (fun x => (jointFluxPrincipal flux f x,
      fun i => -(jointFluxSpatial flux f i x + source x • spatialDirection i))))
    (eq : ∀ φ : SpatialPoint → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ ball (0:SpatialPoint) R →
      (∑ k, ∫ x, flux (x, _root_.gradient f x) k * partialD k φ x) =
        ∫ x, source x * φ x) : ContDiffAt ℝ 3 f 0 := by
  refine three_of_partials (reg 0 (mem_ball_self hR)) ?_
  intro i
  have a : FirstHolder (jointFluxPrincipal flux f) := hcoeff.comp (g:=Prod.fst) contDiffAt_fst
  let B := fun x => -(jointFluxSpatial flux f i x + source x • spatialDirection i)
  have b : FirstHolder B := hcoeff.comp (g:=fun p : (SpatialPoint →L[ℝ] SpatialPoint) ×
    (SpatialIndex → SpatialPoint) => p.2 i) (contDiffAt_pi.mp contDiffAt_snd i)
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
  apply linearized_center a b (classical_first_at (reg 0 (mem_ball_self hR)) i) (hh i)
    (show V ∈ 𝓝 (0:SpatialPoint) from ball_mem_nhds _ (half_pos hR))
    (fun x hx => pos x (hV hx))
  intro φ hφ
  have idrow (x) : (WithLp.toLp 2 (fun k => rows i x (spatialDirection k)) : SpatialPoint) =
      _root_.gradient (partialD i f) x := by
    ext k
    simp only [rows,spatialDirection,gradCLM_apply_single,gradient_coordinate_apply]
    rfl
  simpa only [B,idrow,sub_neg_eq_add,add_assoc] using hlin φ hφ.1 hφ.2.1 hφ.2.2

end JSPPenrose.FixedProfileJet.ExhaustionData
