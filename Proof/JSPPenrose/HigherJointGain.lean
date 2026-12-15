import JSPPenrose.HigherLinearGain

/-! An interior derivative gain from the weak quasilinear equation and the coefficient jet. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open TopologicalSpace EllipticPdes EllipticPdes.Embedding WeakRegularizedSource
open CompactFlatHessian VectorWeakChain


variable {n : ℕ}

theorem joint_higher_gain {R : ℝ} (hR : 0 < R) {f : SpatialPoint → ℝ}
    (reg : ∀ x ∈ ball (0:SpatialPoint) R, ContDiffAt ℝ 2 f x)
    (hf : HigherHolder (n+2) f)
    (flux : SpatialPoint × SpatialPoint → SpatialPoint) (source : SpatialPoint → ℝ)
    (hflux : ContDiffOn ℝ 1 flux (ball (0:SpatialPoint) R ×ˢ (univ : Set SpatialPoint)))
    (hsource : ContinuousOn source (ball 0 R))
    (pos : ∀ x ∈ ball (0:SpatialPoint) R, PositiveFieldAt (jointFluxPrincipal flux f) x)
    (hcoeff : HigherHolder (n+1) (fun x => (jointFluxPrincipal flux f x,
      fun i => -(jointFluxSpatial flux f i x + source x • spatialDirection i))))
    (eq : ∀ φ : SpatialPoint → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ ball (0:SpatialPoint) R →
      (∑ k, ∫ x, flux (x, _root_.gradient f x) k * partialD k φ x) =
        ∫ x, source x * φ x) : HigherHolder (n+3) f := by
  refine ⟨hf.first, fun i => ?_⟩
  have a : HigherHolder (n+1) (jointFluxPrincipal flux f) := hcoeff.comp (g:=Prod.fst) contDiffAt_fst
  let B := fun x => jointFluxSpatial flux f i x + source x • spatialDirection i
  have b : HigherHolder (n+1) B := by
    have w := hcoeff.comp (g:=fun p : (SpatialPoint →L[ℝ] SpatialPoint) ×
      (SpatialIndex → SpatialPoint) => -p.2 i) (contDiffAt_pi.mp contDiffAt_snd i).neg
    apply w.congr
    exact Eventually.of_forall fun x => (neg_neg (B x)).symm
  have h := joint_differentiated_tests hR reg flux source hflux hsource eq i
  have test := h.to_center a.first b.first (hf.partial i).first
    (show (fun x => jointFluxPrincipal flux f x (_root_.gradient (partialD i f) x) + B x)
      =ᶠ[𝓝 0] _ from EventuallyEq.rfl)
  exact test.gain a b (hf.partial i) (HigherHolder.smooth n contDiffAt_const)
    (eventually_of_mem (ball_mem_nhds _ hR) pos)

end JSPPenrose.FixedProfileJet.ExhaustionData
