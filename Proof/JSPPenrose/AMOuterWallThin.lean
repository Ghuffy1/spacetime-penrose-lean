import JSPPenrose.AMOuterWallMismatch

/-! Uniform variation bound forces small interior gradient mass in sufficiently thin strips, away from the wall. -/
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

def strip (z : BoundaryPoint M) (R δ t : ℝ) :=
  closedBall (base z) (3*R/4) ∩ {x : V | δ ≤ x 0} ∩ {x | x 0 ≤ t}

def above (z : BoundaryPoint M) (R δ : ℝ) := disk z R ∩ {x : V | δ ≤ x 0}

theorem strip_compact (z : BoundaryPoint M) (R δ t : ℝ) : IsCompact (strip z R δ t) :=
  ((isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (0:SpatialIndex)).continuous)).inter_right
      (isClosed_le (EuclideanSpace.proj (0:SpatialIndex)).continuous continuous_const)

theorem strip_convex (z : BoundaryPoint M) (R δ t : ℝ) : Convex ℝ (strip z R δ t) :=
  ((convex_closedBall _ _).inter
    (convex_halfSpace_ge (EuclideanSpace.proj (𝕜:=ℝ) (0:SpatialIndex)).toLinearMap.isLinear δ)).inter
    (convex_halfSpace_le (EuclideanSpace.proj (𝕜:=ℝ) (0:SpatialIndex)).toLinearMap.isLinear t)

theorem strip_sub (hR : 0 < R) (hδ : 0 < δ) : strip z R δ t ⊆ disk z R :=
  fun _ h => ⟨closedBall_subset_ball (by linarith : 3*R/4 < R) h.1.1,hδ.trans_le h.1.2⟩

theorem above_meas (z : BoundaryPoint M) (R δ : ℝ) : MeasurableSet (above z R δ) :=
  (open_disk _ _).measurableSet.inter
    (isClosed_le continuous_const (EuclideanSpace.proj (0:SpatialIndex)).continuous).measurableSet

theorem bounds_thin {g : ℕ → V → ℝ} (hR : 0 < R)
    (hi : ∀ n, IntegrableOn (g n) (disk z R) dV) (hn : ∀ n x, 0 ≤ g n x)
    (hb : ∃ B : ℝ, ∀ᶠ n in atTop, (∫ x in disk z R, g n x) ≤ B)
    (he : 0 < ε) :
    ∃ t > (0:ℝ), ∀ δ > (0:ℝ),
      ∃ᶠ n in atTop, (∫ x in strip z R δ t, g n x) < ε := by
  by_contra h
  have hs (t : ℝ) (ht : 0 < t) : ∃ δ > (0:ℝ),
      ∀ᶠ n in atTop, ε ≤ ∫ x in strip z R δ t, g n x := by
    by_contra h'
    apply h
    refine ⟨t,ht,?_⟩
    intro δ hd
    exact fun hh => h' ⟨δ,hd,hh.mono fun _ hn => not_lt.mp hn⟩
  have hl (k : ℕ) : ∃ a > (0:ℝ),
      ∀ᶠ n in atTop, (k:ℝ)*ε ≤ ∫ x in above z R a, g n x := by
    induction k with
    | zero =>
      exact ⟨1,one_pos,Eventually.of_forall fun n => by simpa only [Nat.cast_zero,zero_mul] using
        (integral_nonneg (μ:=(dV).restrict (above z R 1)) (hn n))⟩
    | succ k ih =>
      obtain ⟨a,ha,hb⟩ := ih
      obtain ⟨δ,hδ,hs⟩ := hs (a/2) (half_pos ha)
      have hsub := strip_sub (z:=z) (t:=a/2) hR hδ
      have hd : Disjoint (above z R a) (strip z R δ (a/2)) :=
        disjoint_left.mpr fun _ hx hy => (half_lt_self ha).not_ge
          (le_trans (show a ≤ _ from hx.2) hy.2)
      have hu : above z R a ∪ strip z R δ (a/2) ⊆ above z R (min a δ) := by
        rintro x (hx|hx)
        · exact ⟨hx.1,(min_le_left a δ).trans (show a ≤ x 0 from hx.2)⟩
        exact ⟨hsub hx,(min_le_right a δ).trans (show δ ≤ x 0 from hx.1.2)⟩
      refine ⟨min a δ,lt_min ha hδ,?_⟩
      filter_upwards [hb,hs] with n hn' hs'
      rw [Nat.cast_succ,add_mul,one_mul]
      apply (add_le_add hn' hs').trans
      rw [← setIntegral_union hd (strip_compact _ _ _ _).measurableSet
        ((hi n).mono_set inter_subset_left) ((hi n).mono_set hsub)]
      exact setIntegral_mono_set ((hi n).mono_set inter_subset_left)
        (Eventually.of_forall (hn n)) (Eventually.of_forall hu)
  obtain ⟨B,hB⟩ := hb
  obtain ⟨k,hk⟩ := exists_nat_gt (B/ε)
  rw [div_lt_iff₀ he] at hk
  obtain ⟨a,_,ha⟩ := hl k
  obtain ⟨n,hn',hB'⟩ := (ha.and hB).exists
  exact hk.not_ge (hn'.trans ((setIntegral_mono_set (hi n)
    (Eventually.of_forall (hn n)) (Eventually.of_forall inter_subset_left)).trans hB'))

end Wall

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
