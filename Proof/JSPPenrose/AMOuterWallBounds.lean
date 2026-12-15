import JSPPenrose.AMOuterWallPatch

/-! Uniform control of volume density and total variation on an interior chart up to the physical boundary. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

namespace Minimum
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    {D : SmoothInitialData M} {c : SmoothCoordinateChart M} {E T S K : Set M} {p : M}
    {u v f g F a b η ψ : M → ℝ} {α β ν m δ ε L C B : ℝ}
attribute [local instance] minMeasurable minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
open JSPPenrose.AMOuter SmoothInitialData

namespace Wall
open Robinson.Cuts
local notation "V" => SpatialPoint
local notation "dV" => (volume : Measure SpatialPoint)
variable {z : BoundaryPoint M} {x y : SpatialPoint} {R r t s : ℝ} {U W : Set SpatialPoint}
    {A : ℝ} {χ : SpatialPoint → ℝ} {G : ℕ → M → ℝ} {κ : ℕ → ℝ}

open BoundaryPoint

def jac (D : SmoothInitialData M) (z : BoundaryPoint M) :=
  (ch z).volumeDensity D

structure Bounds (D : SmoothInitialData M) (z : BoundaryPoint M) (R A : ℝ) : Prop where
  patch : Patch z R
  pos : 0 < A
  upper : ∀ x ∈ disk z R, jac D z x ≤ A
  lower : ∀ x ∈ disk z R, 1 ≤ A * jac D z x
  to_chart : ∀ f : M → ℝ, C∞ f → ∀ x ∈ disk z R,
    ‖fderiv ℝ (f ∘ (ext z).symm) x‖ ≤ A * speed D f ((ext z).symm x)
  from_chart : ∀ f : M → ℝ, C∞ f → ∀ x ∈ disk z R,
    speed D f ((ext z).symm x) ≤ A * ‖fderiv ℝ (f ∘ (ext z).symm) x‖

theorem Patch.volume_bounds (h : Patch z R) (D : SmoothInitialData M) :
    ∃ A > (0:ℝ), ∀ x ∈ disk z R, jac D z x ≤ A ∧ 1 ≤ A * jac D z x := by
  let J := fun x => Real.sqrt (metricInBoundaryCoordinates z D x).det
  have hc : ContinuousOn J (cap z R) :=
    Real.continuous_sqrt.comp_continuousOn
      ((continuous_id.matrix_det : Continuous fun m : CovariantTensor => m.det).comp_continuousOn
        ((metricInBoundaryCoordinates_continuousOn z D).mono h.target))
  have hp (x) (hx : x ∈ cap z R) : 0 < J x :=
    Real.sqrt_pos.mpr (metricInBoundaryCoordinates_posDef z D (h.target hx)).det_pos
  obtain ⟨a,ha,hl⟩ := (compact_cap z R).exists_isMinOn ⟨_,h.center⟩ hc
  obtain ⟨b,hb,hu⟩ := (compact_cap z R).exists_isMaxOn ⟨_,h.center⟩ hc
  have ha' := hp _ ha
  refine ⟨max (J b) (J a)⁻¹,lt_max_of_lt_left (hp _ hb),?_⟩
  intro x hx
  have hj : jac D z x = J x := by
    unfold J
    rw [metricInBoundaryCoordinates_eq_interior z D (h.interior hx)]
    rfl
  rw [hj]
  exact ⟨(hu (disk_subset hx)).trans (le_max_left _ _),
    (inv_mul_cancel₀ ha'.ne').symm.le.trans
      (mul_le_mul (le_max_right _ _) (hl (disk_subset hx)) ha'.le
        (le_max_of_le_left (hp _ hb).le))⟩

theorem Patch.deriv_bounds (h : Patch z R) (D : SmoothInitialData M) :
    ∃ A > (0:ℝ), ∀ f : M → ℝ, C∞ f → ∀ x ∈ disk z R,
      ‖fderiv ℝ (f ∘ (ext z).symm) x‖ ≤ A * speed D f ((ext z).symm x) ∧
      speed D f ((ext z).symm x) ≤ A * ‖fderiv ℝ (f ∘ (ext z).symm) x‖ := by
  let P := coordinatePrincipal (metricInBoundaryCoordinates z D)
  obtain ⟨a,ha,hl⟩ := principal_uniformlyElliptic_on_compact z D (cap z R)
    (compact_cap z R) ⟨_,h.center⟩ h.target
  have hc : ContinuousOn P (cap z R) :=
    RegularizedNorm.matrixOperatorMap.continuous.comp_continuousOn
      (tensorInverse_continuousOn ((metricInBoundaryCoordinates_continuousOn z D).mono h.target)
        (fun _ hx => (metricInBoundaryCoordinates_posDef z D (h.target hx)).det_pos.ne'))
  obtain ⟨b,hb⟩ := (compact_cap z R).exists_bound_of_continuousOn hc
  have hb' : 0 ≤ b := (norm_nonneg _).trans (hb _ h.center)
  let A := max a⁻¹ b
  have hA : 0 < A := lt_max_of_lt_left (inv_pos.mpr ha)
  refine ⟨Real.sqrt A,Real.sqrt_pos.mpr hA,?_⟩
  intro f hf x hx
  let u := _root_.gradient (f ∘ (ext z).symm) x
  have he : ‖fderiv ℝ (f ∘ (ext z).symm) x‖ = ‖u‖ :=
    ((InnerProductSpace.toDual ℝ SpatialPoint).symm.norm_map _).symm
  have hn : 0 ≤ speed D f ((ext z).symm x) := D.tangentNorm_nonneg _ _
  have hi : speed D f ((ext z).symm x) ^ 2 = ⟪P x u,u⟫ := by
    have h' := (ch z).gradientNorm_sq_eq_coordinate_inner_at D f (h.interior hx)
      (hf.mdifferentiableAt (by simp))
    have ht : P x = coordinatePrincipal ((ch z).metricInCoordinates D) x := by
      unfold P coordinatePrincipal
      rw [metricInBoundaryCoordinates_eq_interior z D (h.interior hx)]
    rw [ht]
    exact h'
  rw [he]
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hA.le]
    apply le_trans _ (mul_le_mul_of_nonneg_right (show a⁻¹ ≤ A from le_max_left _ _) (sq_nonneg _))
    rw [hi,le_inv_mul_iff₀ ha]
    exact hl.coercive x (disk_subset hx) u
  apply (sq_le_sq₀ hn (by positivity)).mp
  rw [hi,mul_pow,Real.sq_sqrt hA.le,sq,← mul_assoc]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (((P x).le_opNorm u).trans (mul_le_mul_of_nonneg_right
      ((hb x (disk_subset hx)).trans (le_max_right _ _)) (norm_nonneg _))) (norm_nonneg _))

theorem Patch.bounds (h : Patch z R) (D : SmoothInitialData M) : ∃ A, Bounds D z R A := by
  obtain ⟨A,hA,ha⟩ := h.volume_bounds D
  obtain ⟨B,hB,hb⟩ := h.deriv_bounds D
  refine ⟨max A B,h,lt_max_of_lt_left hA,fun x hx => (ha x hx).1.trans (le_max_left _ _),
    fun x hx => (ha x hx).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      ((ch z).volumeDensity_nonneg _ _)),?_,?_⟩
  · exact fun f hf x hx => (hb f hf x hx).1.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (D.tangentNorm_nonneg _ _))
  exact fun f hf x hx => (hb f hf x hx).2.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end Wall

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
