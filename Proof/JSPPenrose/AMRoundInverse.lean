import JSPPenrose.AMRoundMetric
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! A full-rank smooth map between boundaryless surfaces is a local diffeomorphism. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Patch
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold RealInnerProductSpace Classical

local notation "I₃" => (𝓡∂ 3)
local notation "I₂" => (𝓡 2)
local notation "I₁" => 𝓘(ℝ,ℝ)
local notation "V" => SpatialPoint
local notation "W" => SurfacePoint
local notation "Iₑ" => 𝓘(ℝ,SpatialPoint)
local notation "δ" => mvfderiv (I:=𝓡 2)
local notation "δ₃" => mvfderiv (I:=𝓡∂ 3)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
  [IsManifold (𝓡∂ 3) ∞ X] {d : SmoothInitialData X} {A : X → Kruskal.Space} {m : ℝ}

section SurfaceInverse

variable {Y Z : Type*}
  [TopologicalSpace Y] [ChartedSpace W Y] [IsManifold I₂ ∞ Y]
  [TopologicalSpace Z] [ChartedSpace W Z] [IsManifold I₂ ∞ Z]
  {f : Y → Z} (hf : ContMDiff I₂ I₂ ∞ f)
  (hi : ∀ p, Function.Injective (mfderiv I₂ I₂ f p))

include hf hi

private lemma surface_inverse_jet {C : OpenPartialHomeomorph Y W}
    {D : OpenPartialHomeomorph Z W} (hc : C ∈ atlas W Y) (hd : D ∈ atlas W Z)
    {u : W} (hu : u ∈ C.target) (hv : f (C.symm u) ∈ D.source) :
    ContDiffAt ℝ ∞ (D ∘ f ∘ C.symm) u ∧
    (fderiv ℝ (D ∘ f ∘ C.symm) u).IsInvertible := by
  have hC : ContMDiffAt I₂ I₂ ∞ C.symm u :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc) hu
  have hD : ContMDiffAt I₂ I₂ ∞ D (f (C.symm u)) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hd) hv
  have hC' : C.MDifferentiable I₂ I₂ := mdifferentiable_of_mem_atlas hc
  have hD' : D.MDifferentiable I₂ I₂ := mdifferentiable_of_mem_atlas hd
  have hF := (hf (C.symm u)).comp u hC
  refine ⟨(hD.comp u hF).contDiffAt,?_⟩
  have hj : Function.Injective (mfderiv I₂ I₂ (D ∘ f ∘ C.symm) u) := by
    rw [mfderiv_comp u (hD.mdifferentiableAt (by simp)) (hF.mdifferentiableAt (by simp)),
      mfderiv_comp u (hf.mdifferentiable (by simp) _) (hC.mdifferentiableAt (by simp))]
    exact (hD'.mfderiv_injective hv).comp ((hi _).comp (hC'.symm.mfderiv_injective hu))
  let L := (fderiv ℝ (D ∘ f ∘ C.symm) u).toLinearMap
  have hj' : Function.Injective L := by
    rw [mfderiv_eq_fderiv] at hj
    exact hj
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hj'
  exact ⟨(LinearEquiv.ofBijective L ⟨hj',hs⟩).toContinuousLinearEquiv,rfl⟩

/-- The Euclidean inverse function theorem, transferred through regular
surface charts. The restriction ensures that the image lies in the target chart. -/
theorem surface_local_diffeomorph : IsLocalDiffeomorph I₂ I₂ ∞ f := by
  intro p
  let C := chartAt W p
  let D := chartAt W (f p)
  have hc : C ∈ atlas W Y := chart_mem_atlas W p
  have hd : D ∈ atlas W Z := chart_mem_atlas W (f p)
  have hp : p ∈ C.source := mem_chart_source W p
  have hq : f p ∈ D.source := mem_chart_source W (f p)
  let g := D ∘ f ∘ C.symm
  have hG : ContDiffAt ℝ ∞ g (C p) ∧ (fderiv ℝ g (C p)).IsInvertible :=
    surface_inverse_jet hf hi hc hd (C.map_source hp) (by rw [C.left_inv hp]; exact hq)
  obtain ⟨hg,B,hB⟩ := hG
  have hb : HasFDerivAt g (B : W →L[ℝ] W) (C p) := by
    rw [hB]
    exact (hg.differentiableAt (by simp)).hasFDerivAt
  let E := hg.toOpenPartialHomeomorph g hb (by simp)
  have he : C p ∈ E.source := hg.mem_toOpenPartialHomeomorph_source hb (by simp)
  let L := C.trans (E.trans D.symm)
  let R := L.restrOpen (f ⁻¹' D.source) (D.open_source.preimage hf.continuous)
  have hpR : p ∈ R.source := by
    refine ⟨⟨hp,he,?_⟩,hq⟩
    change D (f (C.symm (C p))) ∈ D.target
    rw [C.left_inv hp]
    exact D.map_source hq
  have heq : EqOn f R R.source := by
    intro x hx
    have hxC : x ∈ C.source := hx.1.1
    have hxD : f x ∈ D.source := hx.2
    change f x = D.symm (D (f (C.symm (C x))))
    rw [C.left_inv hxC,D.left_inv hxD]
  have hR : ContMDiffOn I₂ I₂ ∞ R R.source := hf.contMDiffOn.congr heq.symm
  have hS : ContMDiffOn I₂ I₂ ∞ R.symm R.target := by
    intro y hy
    have hyD : y ∈ D.source := hy.1.1.1
    have hyE : D y ∈ E.target := hy.1.1.2
    have hyC : E.symm (D y) ∈ C.target := hy.1.2
    have hxf : f (C.symm (E.symm (D y))) ∈ D.source := (R.map_target hy).2
    have hG' : ContDiffAt ℝ ∞ g (E.symm (D y)) ∧
        (fderiv ℝ g (E.symm (D y))).IsInvertible :=
      surface_inverse_jet hf hi hc hd hyC hxf
    obtain ⟨hg',B',hB'⟩ := hG'
    have he' : ContDiffAt ℝ ∞ E.symm (D y) := by
      refine E.contDiffAt_symm (f₀' := B') hyE ?_ hg'
      rw [hB']
      exact (hg'.differentiableAt (by simp)).hasFDerivAt
    have hC : ContMDiffAt I₂ I₂ ∞ C.symm (E.symm (D y)) :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc) hyC
    have hD : ContMDiffAt I₂ I₂ ∞ D y :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hd) hyD
    exact (hC.comp y (he'.contMDiffAt.comp y hD)).contMDiffWithinAt
  exact ⟨⟨R.toPartialEquiv,R.open_source,R.open_target,hR,hS⟩,hpR,heq⟩

end SurfaceInverse

end JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Patch
