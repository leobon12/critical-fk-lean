import CriticalFK.P889Plan
import CriticalFK.P611Nodes
import CriticalFK.P612Pull
import CriticalFK.P468Nodes

/-! Occurrence injections along a single cut tree. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P1008
open S49 ST3

/-- An occurrence injection retaining the actual spherical chart. -/
def Lift (Γ Δ : LoopCollection) (F : SphereMap) : Prop :=
  ∃ e : Occurrence Δ ↪ Occurrence Γ,
    ∀ j, (occurrenceLoop (e j)).trace = F '' (occurrenceLoop j).trace

theorem lift_id (Γ : LoopCollection) : Lift Γ Γ id :=
  ⟨Function.Embedding.refl _, fun _ => (image_id _).symm⟩

theorem lift_comp {Γ Δ Θ : LoopCollection} {F G : SphereMap}
    (h : Lift Γ Δ F) (h' : Lift Δ Θ G) : Lift Γ Θ (F ∘ G) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨d, hd⟩ := h'
  exact ⟨d.trans e, fun j => by
    change (occurrenceLoop (e (d j))).trace = _
    rw [he, hd, image_comp]⟩

theorem lift_of_loopsBy {Γ Δ : LoopCollection} {F : SphereMap} {A U : Set Sph}
    (h : LoopsBy F A U Γ Δ) : Lift Γ Δ F := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.toEmbedding.trans (Function.Embedding.subtype _), fun j => (he j).2.2⟩

theorem bead_lift {R : Reader} {x : S44.Duo}
    (hs : ∀ s σ v, S44.bead s x σ = some v →
      SplitLoops (R.node s σ.length v.duo) (nodeLists s σ.length v)
        (R.piece s σ.length v))
    (s : Side) (σ : List ℕ) {v : S44.Node} (hv : S44.bead s x σ = some v) :
    Lift (R.disk x) (R.node s σ.length v.duo) v.chart := by
  induction σ generalizing v with
  | nil =>
    simp only [S44.bead, Option.some.injEq] at hv
    subst v
    exact lift_id _
  | cons k σ ih =>
    rw [S49.bead_cons] at hv
    obtain ⟨u, hu, huv⟩ := Option.bind_eq_some_iff.1 hv
    have hn : P611.IsNext s σ.length u (if σ.length = 0 then s else s.opp) k v := by
      simpa only [List.length_eq_zero_iff] using P611.isNext_map huv
    have h := lift_of_loopsBy ((hs s σ u hu).1 _ k hn.1)
    rw [P611.node_next hn] at h
    simpa only [List.length_cons, hn.2.2] using lift_comp (ih hu) h

theorem cell_lift {R : Reader} {x : S44.Duo}
    (hs : ∀ s σ v, S44.bead s x σ = some v →
      SplitLoops (R.node s σ.length v.duo) (nodeLists s σ.length v)
        (R.piece s σ.length v))
    {s : Side} {σ : List ℕ} {v : S44.Node} (hv : S44.cell s x σ = some v) :
    Lift (R.disk x) (R.cell s σ.length v.duo) v.chart := by
  obtain ⟨hσ, u, k, hu, huv⟩ := P468.cell_entry hv
  have hn : σ.length ≠ 0 := fun h => hσ (List.length_eq_zero_iff.mp h)
  have hnext : P611.IsNext s σ.length u s k v := by
    apply P611.isNext_map
    simpa only [S44.Node.piece, nodeLists, if_neg hn] using huv
  have h := lift_of_loopsBy ((hs s σ u hu).1 s k hnext.1)
  rw [P611.cell_next hn hnext] at h
  simpa only [hnext.2.2] using lift_comp (bead_lift hs s σ hu) h

theorem cell_lift_ae {R : Reader} (hR : Reads R) :
    ∀ᵐ x ∂S44.duoLaw, ∀ s σ v, S44.cell s x σ = some v →
      Lift (R.disk x) (R.cell s σ.length v.duo) v.chart := by
  filter_upwards [hR.split] with x hx s σ v hv
  exact cell_lift (fun s σ v hv => (hx s σ v hv).2) hv

end CriticalFK.P1008

#print axioms CriticalFK.P1008.cell_lift_ae
