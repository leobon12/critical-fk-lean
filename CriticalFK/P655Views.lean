import CriticalFK.P912Rim
import CriticalFK.P493Spatial
import CriticalFK.P484View

/-! P655: the closed cells of a limit fan as measurable compact sets. -/
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Classical
namespace CriticalFK.P655
open S48 S07 ST3

local instance closedsMS_views : MeasurableSpace (Closeds Sphere) := borel _
local instance closedsBS_views : BorelSpace (Closeds Sphere) := ⟨rfl⟩

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- What is used of almost every fan. -/
def Typical (Φ : FanSpace T Z) (z : Z) : Prop :=
  ∀ a, P660.GoodStep T (Φ.node z a) ∧ Φ.path z a ∈ P660.RankSet

theorem typical_ae {Φ : FanSpace T Z} (h : IsFan Φ) : ∀ᵐ z ∂Φ.law, Typical Φ z := by
  filter_upwards [P660.fan_good h, P912.paths_ae h] with z h1 h2 a
  exact ⟨h1 a, (h2 a).2⟩

theorem nice_comp {V W : Z → ℂ → ℂ} (hV : P484.NiceView V) (hW : P484.NiceView W) : P484.NiceView fun z => V z ∘ W z :=
  ⟨fun z => (hV.1 z).comp (hW.1 z), fun u => hV.joint.comp (measurable_id.prodMk (hW.2 u))⟩

theorem nice_nmap (hT : IsDiskTree T) {N : Z → Ω} (hN : Measurable N) {n : Z → ℕ} (hn : Measurable n) :
    P484.NiceView fun z => P484.nmap T (N z) (n z) := by
  refine ⟨fun z => (T.shut (N z) (n z)).continuous.comp P484.continuous_retr, fun u => ?_⟩
  have h : Measurable fun p : Ω × ℕ => P484.nmap T p.1 p.2 u :=
    measurable_from_prod_countable_left fun m => hT.2.2.2.2.1 m (P484.retr u)
  exact h.comp (hN.prodMk hn)

/-- The chart of a cell, made total and measurable. -/
def vmap (Φ : FanSpace T Z) (z : Z) : List ℕ → List ℕ → ℂ → ℂ
  | _, [] => id
  | b, i :: a => P484.nmap T (Φ.node z b) (P912.rankM (Φ.path z b) i) ∘ vmap Φ z (b ++ [i]) a

theorem measurable_path {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) : Measurable fun z => Φ.path z a :=
  h.1.2.2.1.comp (h.2.2.2.2.1 a)

theorem nice_vmap {Φ : FanSpace T Z} (h : IsFan Φ) : ∀ a b, P484.NiceView fun z => vmap Φ z b a
  | [], _ => ⟨fun _ => continuous_id, fun _ => measurable_const⟩
  | i :: a, b => nice_comp (nice_nmap h.1 (h.2.2.2.2.1 b) ((P912.measurable_rankM i).comp (measurable_path h b)))
      (nice_vmap h a (b ++ [i]))

theorem view_maps {Φ : FanSpace T Z} {z : Z} (h : Typical Φ z) :
    ∀ a b, MapsTo (Φ.viewFrom z b a) (Metric.closedBall 0 1) (Metric.closedBall 0 1)
  | [], _ => mapsTo_id _
  | i :: a, b => (P484.map_mapsTo (h b).1.1 ((h b).1.1.2.2.2.2.2.2.2.2.1 _ ((h b).1.2.2 i))).comp (view_maps h a (b ++ [i]))

theorem view_eq {Φ : FanSpace T Z} {z : Z} (h : Typical Φ z) : ∀ a b, EqOn (Φ.viewFrom z b a) (vmap Φ z b a) (Metric.closedBall 0 1)
  | [], _ => fun _ _ => rfl
  | i :: a, b => fun u hu => by
      have h1 := view_maps h a (b ++ [i]) hu
      change T.map (Φ.node z b) (bySize (Φ.path z b) i) (Φ.viewFrom z (b ++ [i]) a u) =
        P484.nmap T (Φ.node z b) (P912.rankM (Φ.path z b) i) (vmap Φ z (b ++ [i]) a u)
      rw [P484.nmap_eq T _ _ h1, view_eq h a (b ++ [i]) hu, P912.bySize_eq (h b).2]

/-- The closed cell at an address on the sphere. -/
def cellK (Φ : FanSpace T Z) (a : List ℕ) (z : Z) : Closeds Sphere :=
  if h : Continuous (vmap Φ z [] a) then P493.compactRange (K := S07.ClosedDisk)
    ⟨fun u => OnePoint.some (vmap Φ z [] a u), OnePoint.continuous_coe.comp (h.comp continuous_subtype_val)⟩ else ⊥

theorem cellK_coe {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) (z : Z) :
    (cellK Φ a z : Set Sphere) = OnePoint.some '' (vmap Φ z [] a '' Metric.closedBall 0 1) := by
  rw [cellK, dite_eq_left ((nice_vmap h a []).1 z)]
  ext w
  constructor
  · rintro ⟨u, rfl⟩; exact ⟨_, ⟨u, u.2, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨⟨u, hu⟩, rfl⟩

theorem measurable_cellK {Φ : FanSpace T Z} (h : IsFan Φ) (a : List ℕ) : Measurable (cellK Φ a) := by
  have hn := nice_vmap h a []
  have e : cellK Φ a = fun z => P493.compactRange (K := S07.ClosedDisk)
      ⟨fun u => OnePoint.some (vmap Φ z [] a u), OnePoint.continuous_coe.comp ((hn.1 z).comp continuous_subtype_val)⟩ := by
    funext z; rw [cellK, dite_eq_left (hn.1 z)]
  rw [e]
  refine P493.continuous_compactRange.measurable.comp (ContinuousMap.measurable_iff_eval.mpr fun u => ?_)
  exact OnePoint.continuous_coe.measurable.comp (hn.2 u)

/-- On typical fans this is the cell of the definition. -/
theorem cellK_eq {Φ : FanSpace T Z} (h : IsFan Φ) {z : Z} (hz : Typical Φ z) (a : List ℕ) :
    (cellK Φ a z : Set Sphere) = OnePoint.some '' (Φ.view z a '' Metric.closedBall 0 1) := by
  rw [cellK_coe h, (view_eq hz a []).image_eq]

end CriticalFK.P655
#print axioms CriticalFK.P655.cellK_eq
#print axioms CriticalFK.P655.measurable_cellK
