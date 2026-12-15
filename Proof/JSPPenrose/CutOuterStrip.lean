import JSPPenrose.CutFamily
import JSPPenrose.SmoothCollarDefiningFamily
import JSPPenrose.CollarRegionMembership
import JSPPenrose.EndEnclosure

/-! A signed defining function with unit gradient on the actual enclosing cut. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts
open AMOuter.Minimum
open scoped RealInnerProductSpace
variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {E K : Set X} {f g u v : X → ℝ} {x : X} {t a b ε : ℝ}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

variable {η : X → ℝ}

open SmoothPositivePartApproximation

variable {G H : Set X} {F Q : ℕ → X → ℝ}
    {κ : ℕ → ℝ}

variable {Z : ℕ → Set X} {W : CompactExhaustion X} {φ : ℕ → ℕ}


variable {C : ClosedSurface X} {e : AsymptoticEnd X}
variable {R : EndEnclosure C ((𝓡∂ 3).boundary X) e}


structure Strip (d : SmoothInitialData X) (R : EndEnclosure C ((𝓡∂ 3).boundary X) e)
    (g : X → ℝ) (U K : Set X) (r : ℝ) : Prop where
  smooth : C∞ g
  support : HasCompactSupport g
  radius : 0 < r
  opened : IsOpen U
  compact : IsCompact K
  inside : U ⊆ (𝓡∂ 3).interior X
  core : K ⊆ U
  side : ∀ x ∈ U, x ∈ R.region ↔ g x ≤ 0
  values : ∀ x ∈ U, g x ∈ Icc (0:ℝ) r → x ∈ K
  carrier : ∀ x ∈ U, g x = 0 → x ∈ C.carrier
  front : C.carrier ⊆ K
  normal : ∀ x : C.carrier, d.gradient g x.val = (R.outwardNormal d).value x

theorem strip [ConnectedSpace X] (D : SmoothInitialData X) (R : EndEnclosure C ((𝓡∂ 3).boundary X) e)
    (hb : ((𝓡∂ 3).boundary X).Nonempty) :
    ∃ (g : X → ℝ) (U K : Set X) (r : ℝ), Strip D R g U K r := by
  let : SigmaCompactSpace X := e.sigmaCompactSpace
  have : Nonempty C.carrier :=
    (R.carrier_nonempty_of_region_nonempty (hb.mono R.boundary_subset)).to_subtype
  obtain ⟨g,hg,hc,a,ha,c,hs,hz,_,_,hi,_,hl,_,hn,hv⟩ :=
    (R.outwardNormal D).exists_smooth_regular_defining_family R.isInterior
      (fun _ => 1) contMDiff_const (fun _ => one_pos)
  have he : frontier R.region = Set.range C.embedded.map :=
    R.frontier_eq.trans C.range_embedded.symm
  have hside (x : X) (hx : x ∈ c.target) : x ∈ R.region ↔ (c.symm x).1 ≤ 0 := by
    have h := C.embedded.collar_mem_region_iff D R.region R.regular he R.isInterior
      c a ha hs hz (fun _ => 1) (fun _ => one_pos) hv (c.map_target hx)
    rwa [c.right_inv hx] at h
  have hcoord (x : X) (hx : x ∈ c.target) : g x = (c.symm x).1 := by
    have hsx := c.map_target hx
    rw [hs] at hsx
    have h := hl (c.symm x).1 (abs_lt.mpr hsx.1) (c.symm x).2
    rw [Prod.mk.eta,c.right_inv hx] at h
    exact h
  let T := Icc (0:ℝ) (a/2) ×ˢ (univ : Set C.carrier)
  have ht : T ⊆ c.source := by
    rw [hs]
    exact fun _ h => ⟨⟨by linarith [h.1.1],by linarith [h.1.2]⟩,h.2⟩
  have hk : IsCompact T := isCompact_Icc.prod isCompact_univ
  refine ⟨g,c.target,c '' T,a/2,hg,hc,by positivity,c.open_target,
    hk.image_of_continuousOn (c.continuousOn.mono ht),hi,
    image_subset_iff.mpr (fun _ h => c.map_source (ht h)),?_,?_,?_,?_,?_⟩
  · intro x hx
    rw [hcoord x hx]
    exact hside x hx
  · intro x hx ht'
    rw [hcoord x hx] at ht'
    exact ⟨c.symm x,⟨ht',mem_univ _⟩,c.right_inv hx⟩
  · intro x hx hx'
    rw [hcoord x hx] at hx'
    have hy : c ((c.symm x).1,(c.symm x).2) = x := c.right_inv hx
    rw [hx',hz] at hy
    rw [← C.range_embedded]
    exact ⟨_,hy⟩
  · intro x hx
    exact ⟨(0,⟨x,hx⟩),⟨⟨le_rfl,by positivity⟩,mem_univ _⟩,hz _⟩
  intro x
  have hn' := (hn x).1
  rw [inv_one,one_smul] at hn'
  exact hn'


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
