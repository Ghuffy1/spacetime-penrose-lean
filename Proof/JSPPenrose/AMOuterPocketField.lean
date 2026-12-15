import JSPPenrose.AMOuterPocketSign

/-! A localized scalar flux with strictly positive integrand along the regular zero set. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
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

open Robinson.Cuts
theorem pocket_field (D : SmoothInitialData M) (hF : C∞ F) (hc : IsCompact K)
    (hr : ∀ x, F x = 0 → mvfderiv (I:=𝓡∂ 3) F x ≠ 0) (hs : ∀ x ∈ K, F x ≤ 0) :
    ∃ g : M → ℝ, C∞ g ∧ (∀ x ∈ K, 0 ≤ D.scalarGreenIntegrand F g x) ∧
      ∀ x ∈ K, F x = 0 → 0 < D.scalarGreenIntegrand F g x := by
  obtain ⟨δ,hδ,ha⟩ := pocket_coefficient D hF hc hr
  let V := {x | 0 < δ+F x ∧ 0 < (δ+F x)*D.laplacian F x + speed D F x ^ 2}
  have ho : IsOpen V := (isOpen_lt (continuous_const (y:=(0:ℝ))) ((continuous_const (y:=δ)).add hF.continuous)).inter
    (isOpen_lt (continuous_const (y:=(0:ℝ))) ((((continuous_const (y:=δ)).add hF.continuous).mul
      (lap_cont D hF)).add (speed_pow_smooth D hF).continuous))
  have hv (x) (hx : x ∈ K) (he : F x = 0) : x ∈ V := by
    change 0 < δ + F x ∧ _
    rw [he,add_zero]
    exact ⟨hδ,ha x hx he⟩
  obtain ⟨χ,hχ,hm,hh,h₀,hz⟩ := BrayHalf.Diffuse.select_cut (hc.inter_right ho.isClosed_compl)
    hF.continuous (fun x hx => (hs x hx.1).lt_of_ne (fun he => hx.2 (hv x hx.1 he)))
  let g := (fun s => (δ+s)*χ s) ∘ F
  have hg : C∞ g := ((contDiff_const.add contDiff_id).mul hχ).comp_contMDiff hF
  have hp (x) (hx : x ∈ V) :
      χ (F x) * ((δ+F x)*D.laplacian F x + speed D F x ^ 2) ≤
        D.scalarGreenIntegrand F g x := by
    unfold g
    rw [pocket_value D hF hχ]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hx.1.le hm.deriv_nonneg) (sq_nonneg _))
  refine ⟨g,hg,?_,?_⟩
  · intro x hx
    by_cases hx' : x ∈ V
    · exact (mul_nonneg (hh _).1 hx'.2.le).trans (hp x hx')
    have hgz : x ∉ tsupport g := by
      apply notMem_tsupport_iff_eventuallyEq.mpr
      filter_upwards [hz x ⟨hx,hx'⟩] with y hy
      exact show (δ+F y)*χ (F y) = 0 by rw [show χ (F y) = 0 from hy,mul_zero]
    exact (D.scalarGreenIntegrand_eq_zero_of_notMem_tsupport F g hgz).ge
  intro x hx he
  exact (mul_pos (by rwa [he] : 0 < χ (F x)) (hv x hx he).2).trans_le (hp x (hv x hx he))

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
