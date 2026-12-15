import JSPPenrose.SchwarzExampleBase
import JSPPenrose.SmoothEnclosingSurface

/-! Every enclosing cut is met by every exterior ray. The image
of the complement of the interior of the enclosure is closed by
properness, including at the initial point of the ray. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.FixedProfileJet.ExhaustionData.SchwarzExample
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal RealInnerProductSpace
local notation "V" => SpatialPoint
local notation "W" => EuclideanSpace ℝ (Fin 2)
local notation "I₃" => 𝓡∂ 3
local notation "δ" => mvfderiv (I:=𝓡∂ 3)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
    [IsManifold (𝓡∂ 3) ∞ X]

def direction (z : V) : V := ‖z‖⁻¹ • z

namespace Base
variable (B : Base X)

def shadow (p : X) : V := direction (B.x p)

variable [T2Space X]

theorem ray_hits {D : Set X} (hd : IsCompact D)
    (hb : (I₃).boundary X ⊆ D) {z : V} (hz : ‖z‖ = 1) :
    ∃ p ∈ frontier D, B.shadow p = z := by
  let ray : ℝ → V := fun r => r • z
  have hc : Continuous ray := continuous_id.smul continuous_const
  have hn {r : ℝ} (hr : 1 ≤ r) : ‖ray r‖ = r := by
    rw [show ray r = r • z from rfl,norm_smul,hz,mul_one,Real.norm_eq_abs,
      abs_of_pos (zero_lt_one.trans_le hr)]
  have hx {r : ℝ} (hr : 1 ≤ r) : ∃ p ∈ B.C, B.x p = ray r :=
    B.bij.surjOn (show ray r ∈ {z : V | 1 ≤ ‖z‖} from hr.trans_eq (hn hr).symm)
  let A := ray ⁻¹' (B.x '' (B.C ∩ D))
  let G := ray ⁻¹' (B.x '' (B.C ∩ (interior D)ᶜ))
  have hA : IsClosed A :=
    (B.proper.isClosedMap _ (B.clopen.isClosed.inter hd.isClosed)).preimage hc
  have hG : IsClosed G :=
    (B.proper.isClosedMap _ (B.clopen.isClosed.inter isOpen_interior.isClosed_compl)).preimage hc
  have hall : Ici (1:ℝ) ⊆ A ∪ G := by
    intro r hr
    obtain ⟨p,hp,he⟩ := hx hr
    by_cases h : p ∈ D
    · exact Or.inl ⟨p,⟨hp,h⟩,he⟩
    exact Or.inr ⟨p,⟨hp,fun h' => h (interior_subset h')⟩,he⟩
  have ha : (Ici (1:ℝ) ∩ A).Nonempty := by
    obtain ⟨p,hp,he⟩ := hx (le_refl 1)
    refine ⟨1,mem_Ici.mpr le_rfl,p,⟨hp,hb ?_⟩,he⟩
    rw [B.boundary]
    exact ⟨hp,by simp only [mem_ofPred_eq,he,hn le_rfl]⟩
  have hg : (Ici (1:ℝ) ∩ G).Nonempty := by
    obtain ⟨R,hR⟩ := hd.exists_bound_of_continuousOn B.regular.continuous.continuousOn
    obtain ⟨r,hr⟩ := exists_gt (max 1 R)
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hr
    obtain ⟨p,hp,he⟩ := hx h₁.le
    refine ⟨r,h₁.le,p,⟨hp,?_⟩,he⟩
    intro hint
    have hu := hR p (interior_subset hint)
    rw [he,hn h₁.le] at hu
    exact h₂.not_ge hu
  obtain ⟨r,hr,⟨p,⟨hp,hpD⟩,he⟩,⟨q,⟨hq,hqD⟩,he'⟩⟩ :=
    isPreconnected_closed_iff.mp isPreconnected_Ici A G hA hG hall ha hg
  have hEq := B.bij.injOn hp hq (he.trans he'.symm)
  subst q
  refine ⟨p,⟨subset_closure hpD,hqD⟩,?_⟩
  have h₁ : 1 ≤ r := hr
  rw [shadow,direction,he,hn h₁]
  exact inv_smul_smul₀ (zero_lt_one.trans_le h₁).ne' z

theorem shadow_covers {S : SmoothClosedSurface X}
    (h : S.Encloses ((I₃).boundary X)) :
    Metric.sphere (0 : V) 1 ⊆ B.shadow '' S.carrier := by
  obtain ⟨D,hd,hb,_,hf⟩ := h
  intro z hz
  rw [mem_sphere,dist_zero_right] at hz
  obtain ⟨p,hp,he⟩ := B.ray_hits hd hb hz
  exact ⟨p,hf hp,he⟩

end Base

end JSPPenrose.FixedProfileJet.ExhaustionData.SchwarzExample
