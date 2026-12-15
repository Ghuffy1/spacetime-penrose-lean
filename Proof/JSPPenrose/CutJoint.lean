import JSPPenrose.CutResponseBound
import JSPPenrose.CutVolume

/-! Joint limits of local indicators and first variations at the minimum area in the original data. -/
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
    {U : Set X} {r : ℝ}

open scoped Classical


variable {p p' : Filled e} {P : ℕ → Filled e}
open Moments Moments.Parallel Moments.Velocity Moments.Velocity.AreaChange
open ContinuousLinearMap
variable {A L : Operator X} {M : ℝ}

open TopologicalSpace

def footprint (d : SmoothInitialData X) (W : CompactExhaustion X) (p : Filled e) :=
  record d W p.region p.domain.isCompact.measurableSet

abbrev Pair (d : SmoothInitialData X) (W : CompactExhaustion X) :=
  Records d W × (Operator X → ℝ)

def full (d : SmoothInitialData X) (W : CompactExhaustion X) (p : Filled e) :
    ℝ × Pair d W := (Filled.area d p,footprint d W p,response d p)

def joint (d : SmoothInitialData X) (e : AsymptoticEnd X) (W : CompactExhaustion X) :
    Set (Pair d W) :=
  {t | (d.minimumSmoothEnclosingArea,t) ∈ closure (Set.range (full (e:=e) d W))}

lemma closed_joint (d : SmoothInitialData X) (e : AsymptoticEnd X) (W : CompactExhaustion X) :
    IsClosed (joint d e W) :=
  isClosed_closure.preimage (f:=fun t : Pair d W => (d.minimumSmoothEnclosingArea,t))
    (continuous_const.prodMk continuous_id)

namespace Joint

variable {t s : joint d e W}
def along (t : joint d e W) : Filter (Filled e) :=
  Filter.comap (full d W) (𝓝 (d.minimumSmoothEnclosingArea,t.val))

instance nonempty_along (t : joint d e W) : (along t).NeBot := by
  apply Filter.comap_neBot
  intro V hV
  obtain ⟨_,hv,p,rfl⟩ := mem_closure_iff_nhds.mp t.property V hV
  exact ⟨p,hv⟩

lemma all_limits (t : joint d e W) :
    Tendsto (full (e:=e) d W) (along t) (𝓝 (d.minimumSmoothEnclosingArea,t.val)) :=
  tendsto_comap

lemma area_limit (t : joint d e W) :
    Tendsto (Filled.area d) (along t) (𝓝 d.minimumSmoothEnclosingArea) :=
  (all_limits t).fst_nhds

lemma footprint_limit (t : joint d e W) :
    Tendsto (footprint d W) (along t) (𝓝 t.val.1) :=
  (all_limits t).snd_nhds.fst_nhds

lemma test_limit (t : joint d e W) (A : Operator X) :
    Tendsto (fun p => response d p A) (along t) (𝓝 (t.val.2 A)) :=
  tendsto_pi_nhds.mp (all_limits t).snd_nhds.snd_nhds A

lemma test_value (t : joint d e W) (h : A ∈ tests d) :
    Tendsto (fun p => cutFirst d A p.cut) (along t) (𝓝 (t.val.2 A)) :=
  (test_limit t A).congr' (Eventually.of_forall fun p => response_eq p h)

lemma sample {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    (t : joint d e W) {f : Filled e → Y} {y : Y} (hf : Tendsto f (along t) (𝓝 y)) :
    ∃ P : ℕ → Filled e, Tendsto (f ∘ P) atTop (𝓝 y) := by
  have : NeBot (Filter.comap f (𝓝 y)) :=
    (show NeBot (along t) from inferInstance).mono hf.le_comap
  obtain ⟨P,hP⟩ := Filter.exists_seq_tendsto (Filter.comap f (𝓝 y))
  exact ⟨P,tendsto_comap_iff.mp hP⟩

end Joint


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
