import JSPPenrose.BrayHalfTiltDensity

/-! A compactly supported logarithmic tilt with prescribed inward derivative. -/
noncomputable section
namespace JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold TopologicalSpace
open scoped ContDiff Manifold Matrix.Norms.Elementwise
open OuterAtlas SheetDouble
open JSPPenrose.BrayHalf JSPPenrose.BrayHalf.Diffuse JSPPenrose.BrayHalf.Diffuse.Capacity
open JSPPenrose.BrayHalf.Transport

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {data : SmoothInitialData M} {U V W O K L : Set M} {p : M}
  {s t : Bool} {f g : M → ℝ}

local instance BrayHalfTiltPatchMeas : MeasurableSpace M := borel M
local instance BrayHalfTiltPatchBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}
open FixedProfileJet.Exterior
local notation "E₃" => 𝓘(ℝ, SpatialPoint)
variable {x y z : SpatialPoint} {i j k : Fin 3}

open JSPPenrose.BrayHalf.Shell
variable {F G : SpatialPoint → ℝ} {m C ε t ρ E q u l : ℝ} {D : SmoothInitialData M}

namespace Tilt
open SmoothPositivePartApproximation
variable {φ ψ η v w : M → ℝ} {Ω H : Set M} {δ k₀ : ℝ}
variable {χ : M → ℝ}

structure CollarWeight (g η χ : M → ℝ) (O K : Set M) : Prop where
  smooth : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ η
  bounds : ∀ x, η x ∈ Icc (0:ℝ) 1
  supported : tsupport η ⊆ O
  regular : regularOn g η
  one : ∀ x, g x = 0 → η x = 1
  cutoff : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ χ
  compact : tsupport χ ⊆ K
  cover : ∀ x ∈ tsupport η, χ x = 1

theorem weights [T2Space M] [SigmaCompactSpace M] (hg : OuterCut D Ω H k₀ g) (hH : IsCompact H)
    (ho : IsOpen O) (hO : H ⊆ O) (hk : O ⊆ K) (hK : IsCompact K) :
    ∃ η χ, CollarWeight g η χ O K := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  let Z := {x | g x = 0}
  have hz : IsCompact Z := hH.of_isClosed_subset
    (isClosed_eq hg.smooth.continuous continuous_const) hg.wall
  let P := O ∩ {x | 0 < speed D g x}
  have hp : IsOpen P := ho.inter
    (isOpen_lt continuous_const (D.defining_gradient_norm_continuous _ hg.smooth))
  have hs : Z ⊆ P := fun x hx => ⟨hO (hg.wall hx), D.gradient_norm_pos (hg.regular x hx)⟩
  obtain ⟨L,hL,h₁,h₂⟩ := exists_compact_between hz hp hs
  obtain ⟨η,he,hn,hb⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I₃ hz.isClosed h₁
    (n:=(⊤ : ℕ∞))
  have hη : tsupport (η : M → ℝ) ⊆ P :=
    (closure_minimal (fun x (hx : x ∈ support (η : M → ℝ)) => Classical.byContradiction fun hy => hx (hn x hy))
      hL.isClosed).trans h₂
  obtain ⟨χ,hχ,h₀,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I₃
    (isClosed_tsupport (η : M → ℝ)) ((hη.trans inter_subset_left).trans
      (ho.interior_eq.ge.trans (interior_mono hk))) (n:=(⊤ : ℕ∞))
  refine ⟨η,χ,η.contMDiff,hb,hη.trans inter_subset_left,?_,?_,χ.contMDiff,
    closure_minimal (fun x hx => Classical.byContradiction fun hy => hx (h₀ x hy)) hK.isClosed,?_⟩
  · intro x hx ht
    exact (show 0 < speed D g x from (hη hx).2).ne'
      ((D.tangentNorm_eq_zero_iff _ _).mpr ((D.gradient_eq_zero_iff _ _).mpr ht))
  · exact fun x hx => (he.filter_mono (nhds_le_nhdsSet (show x ∈ Z from hx))).self_of_nhds
  exact fun x hx => (hχ.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds

def factor (D : SmoothInitialData M) (k : ℝ) (g η : M → ℝ) (x : M) : ℝ :=
  Real.exp (-k * (g x * normalWeight D g η x))

theorem factor_positive (D : SmoothInitialData M) (k : ℝ) (g η : M → ℝ) (x : M) :
    0 < factor D k g η x := Real.exp_pos _

theorem factor_one (D : SmoothInitialData M) (k : ℝ) (g : M → ℝ)
    {x : M} (hx : x ∉ tsupport η) : factor D k g η x = 1 := by
  simp [factor,normalWeight,image_eq_zero_of_notMem_tsupport hx]

theorem factor_smooth (D : SmoothInitialData M) (k : ℝ) (hg : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ g)
    (h : CollarWeight g η χ O K) : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ (factor D k g η) :=
  (Real.contDiff_exp.contMDiff.comp
    (contMDiff_const.mul (hg.mul (Diffuse.weight_smooth D hg h.smooth h.regular))))

theorem factor_grad [T2Space M] (D : SmoothInitialData M) (k : ℝ) (hg : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ g)
    (h : CollarWeight g η χ O K) (x : M) :
    D.gradient (factor D k g η) x =
      (factor D k g η x * -k) •
        (g x • D.gradient (normalWeight D g η) x + normalWeight D g η x • D.gradient g x) := by
  have hw := Diffuse.weight_smooth D hg h.smooth h.regular
  let a := fun y : ℝ => Real.exp (-k*y)
  have ha : ContDiff ℝ ∞ a := (contDiff_const.mul contDiff_id).exp
  have hd (y) : deriv a y = a y * -k :=
    ((((hasDerivAt_id' y).const_mul (-k)).exp).deriv.trans (by simp [a]))
  rw [show factor D k g η = a ∘ (g * normalWeight D g η) from rfl,
    D.gradient_smooth_scalar_comp ha (hg.mul hw),hd]
  exact congrArg (_ • ·) (D.gradient_mul _ _ _
    (hg.mdifferentiable (by simp) _) (hw.mdifferentiable (by simp) _))

end Tilt
end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
