import JSPPenrose.ContractedCapillary

/-! Joint continuity of both terms used in the second derivative estimate when the homotopy and the prescription vary. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000
namespace JSPPenrose.CoupledWarp
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open CompactFlatHessian

theorem joint_capillary_data {I : Type*} [TopologicalSpace I]
    (n : ℝ) (hn : 0 < n) (τ : ℝ) (D : Set SpatialPoint)
    (g : TensorField) (K : I → TensorField) (Z u : I → SpatialPoint → ℝ)
    (hg : ∀ x ∈ D, ContDiffAt ℝ ∞ g x) (pos : ∀ x ∈ D, (g x).PosDef)
    (hk : ∀ k l, ContinuousOn (fun z : I × SpatialPoint => K z.1 z.2 k l) (univ ×ˢ D))
    (hz : ContinuousOn (Function.uncurry Z) (univ ×ˢ D))
    (hu : ContinuousOn (Function.uncurry u) (univ ×ˢ D))
    (hd : ContinuousOn (fun z : I × SpatialPoint => gradient (u z.1) z.2) (univ ×ˢ D))
    (eq : ∀ j x, x ∈ D → weakPrincipalValue (capillaryPrincipal n hn g (Z j) (u j))
      (classicalSecond (u j)) x = capillaryLower g (K j) (capillaryPrincipal n hn g (Z j) (u j))
        (u j) (capillaryWeight n hn g (Z j) (u j) x) τ x) :
    let a := fun j => capillaryPrincipal n hn g (Z j) (u j)
    (∀ k l, ContinuousOn (fun z : I × SpatialPoint => a z.1 z.2 k l) (univ ×ˢ D)) ∧
    ContinuousOn (fun z : I × SpatialPoint =>
      weakPrincipalValue (a z.1) (classicalSecond (u z.1)) z.2) (univ ×ˢ D) := by
  let S : Set (I × SpatialPoint) := univ ×ˢ D
  let a := fun j => capillaryPrincipal n hn g (Z j) (u j)
  let w (z : I × SpatialPoint) := capillaryWeight n hn g (Z z.1) (u z.1) z.2
  let G (z : I × SpatialPoint) := (g z.2)⁻¹
  have snd : MapsTo (@Prod.snd I SpatialPoint) S D := fun _ hx => hx.2
  have inv : ContinuousOn (fun x => (g x)⁻¹) D := fun x hx =>
    (contDiffAt_tensor_inverse (hg x hx) (pos x hx).det_pos.ne').continuousAt.continuousWithinAt
  have gp (z : I × SpatialPoint) (hz : z ∈ S) : (G z).PosDef := (pos _ hz.2).inv
  obtain ⟨_,hw,ha⟩ := rawCoordinate_fields_continuousOn n hn S G (Function.uncurry Z)
    (fun z => gradient (u z.1) z.2) (inv.comp continuous_snd.continuousOn snd) hz hd (by
      intro z hz'
      rw [← positiveMatrixFrame_norm_sq _ (gp z hz').posSemidef]
      positivity)
  have HA : ContinuousOn (fun z : I × SpatialPoint => a z.1 z.2) S := by
    simpa only [a,capillaryPrincipal,G,Function.uncurry] using ha
  have ca (k l : SpatialIndex) : ContinuousOn (fun z : I × SpatialPoint => a z.1 z.2 k l) S :=
    continuousOn_pi.mp (continuousOn_pi.mp HA k) l
  have cw : ContinuousOn w S := by
    simpa only [w,capillaryWeight,G,Function.uncurry] using hw
  have pw (z : I × SpatialPoint) (hz : z ∈ S) : 0 < w z :=
    rawCoordinateFluxWeight_pos n hn _ (gp z hz) _ _
  have conn (k i j : SpatialIndex) : ContinuousOn (fun x => coordinateChristoffel g x k i j) D :=
    fun x hx => (contDiffAt_coordinateChristoffel (hg x hx)
      (pos x hx).det_pos.ne' k i j).continuousAt.continuousWithinAt
  refine ⟨ca,?_⟩
  have lower : ContinuousOn (fun z : I × SpatialPoint =>
      capillaryLower g (K z.1) (a z.1) (u z.1) (w z) τ z.2) S := by
    unfold capillaryLower
    apply ContinuousOn.div _ cw (fun z hz => (pw z hz).ne')
    apply ContinuousOn.sub _ (continuousOn_const.mul hu)
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    apply (ca i j).mul
    apply (hk i j).sub
    apply cw.mul
    apply continuousOn_finsetSum
    intro k _
    exact ((conn k i j).comp continuous_snd.continuousOn snd).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_continuousOn hd)
  exact lower.congr (fun z hz => eq z.1 z.2 hz.2)

end JSPPenrose.CoupledWarp
