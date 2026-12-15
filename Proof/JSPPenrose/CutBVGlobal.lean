import JSPPenrose.CutBVBump
import JSPPenrose.CutBVCover
import JSPPenrose.CutBVBound

/-! An intrinsic bound on scalar transition cost yields almost everywhere compactness. -/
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


open BrayHalf.Slice
open scoped Matrix.Norms.Elementwise
local notation "V" => SpatialPoint
variable {c : SmoothCoordinateChart X} {B : Set V} {z : V} {χ : V → ℝ}


theorem on_patch (hF : ∀ n, Admissible (F n))
    (hb : ∀ n, total d (F n) ≤ b) (hi : c.chart.source ⊆ (𝓡∂ 3).interior X)
    {ρ : ContDiffBump z} (hs : tsupport ρ ⊆ c.chart.target) :
    Extract d.volume F (c.chart.source ∩ c.chart ⁻¹' ball z ρ.rIn) := by
  have hk : IsCompact (tsupport ρ) := by rw [ρ.tsupport_eq]; exact isCompact_closedBall _ _
  have hne : (tsupport ρ).Nonempty := by
    rw [ρ.tsupport_eq]
    exact ⟨z,mem_closedBall_self ρ.rOut_pos.le⟩
  obtain ⟨A,hA,hcoord⟩ := coordinate_bound d hk hne hs hi
  obtain ⟨R,hR⟩ := hk.isBounded.subset_closedBall 0
  intro φ hφ
  let T := fun n => F (φ n) ∘ c.chart.symm
  let L := fun n => (ρ : V → ℝ) * T n
  let M := A * b + ∫ y in tsupport ρ, ‖fderiv ℝ ρ y‖
  have ht (n : ℕ) (p : V) (hp : p ∈ tsupport ρ) : ContDiffAt ℝ ∞ (T n) p :=
    c.scalar_contDiffAt _ (hF _).unit.1 (hs hp)
  have hu (n : ℕ) (p : V) : T n p ∈ Icc (0:ℝ) 1 := (hF _).unit.2 _
  have hu' (n : ℕ) (p : V) : L n p ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg ρ.nonneg (hu n p).1,(mul_le_of_le_one_left (hu n p).1 ρ.le_one).trans (hu n p).2⟩
  have hm (n : ℕ) : (∫ y, ‖fderiv ℝ (L n) y‖) ≤ max M 0 :=
    (Euclidean.bump (hu n) (ht n)).trans ((add_le_add
      ((hcoord _ (hF (φ n))).trans (mul_le_mul_of_nonneg_left (hb (φ n)) hA.le)) le_rfl).trans
        (le_max_left M 0))
  obtain ⟨ψ,hψ,hp⟩ := Euclidean.sequence (F:=L) (le_max_right M 0)
    (fun n => Euclidean.smooth (ht n)) hu'
    (fun n => tsupport_mul_subset_left.trans hR) hm
  refine ⟨ψ,hψ,?_⟩
  filter_upwards [ae_chart d hi hp] with x hx
  rintro ⟨hxs,hxt⟩
  obtain ⟨t,ht'⟩ := hx hxs
  refine ⟨t,ht'.congr' (Eventually.of_forall fun n => ?_)⟩
  have he : ρ (c.chart x) = 1 := ρ.one_of_mem_closedBall (ball_subset_closedBall hxt)
  simp [L,T,he,c.chart.left_inv hxs]

theorem extract (e : AsymptoticEnd X) (hF : ∀ n, Admissible (F n))
    (hb : ∀ n, total d (F n) ≤ b) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂d.volume, HasLimit F φ x := by
  apply from_windows e
  intro x hx
  let c := interiorSmoothCoordinateChart x
  have hs : x ∈ c.chart.source := mem_interiorSmoothCoordinateChart_source hx
  have hi : c.chart.source ⊆ (𝓡∂ 3).interior X := interiorEuclideanChart_source_subset_interior x
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    (c.chart.open_target.mem_nhds (c.chart.map_source hs))
  let ρ : ContDiffBump (c.chart x) := ⟨r/2,r,by positivity,by linarith⟩
  have ht : tsupport ρ ⊆ c.chart.target := by rw [ρ.tsupport_eq]; exact hsub
  have hm : c.chart x ∈ ball (c.chart x) ρ.rIn := mem_ball_self ρ.rIn_pos
  have H := on_patch (c:=c) (z:=c.chart x) (ρ:=ρ) (d:=d) (F:=F) (b:=b) hF hb hi ht
  refine ⟨c.chart.source ∩ c.chart ⁻¹' ball (c.chart x) ρ.rIn,?_,?_,H⟩
  · exact c.chart.isOpen_inter_preimage isOpen_ball
  exact ⟨hs,hm⟩


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
