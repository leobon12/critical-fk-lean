import CriticalFK.P467Base
import CriticalFK.P611Nodes
import CriticalFK.P468Nodes

/-! P609: the pieces of the nodes of S44: charts, canonical radius 1, good fields, next bead, disk. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P609
open CriticalFK.S44 (Duo Node bead cell nodeLine)
open CriticalFK.S49
open P467 (md G0 NodeOK)
open P611 (IsNext isNext_map)

theorem piece_facts {s t : Side} {n k : ℕ} {v : Node} (hk : ((nodeLists s n v t).out k).isSome) :
    ((nodeLists s n v t).piece k).F '' half = ((nodeLists s n v t).piece k).U ∧
      ContinuousOn ((nodeLists s n v t).piece k).F (closure half) ∧ ((nodeLists s n v t).piece k).U ⊆ half := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hk
  have h := (P468.cutList_entry hp).1
  have h1 := (h.2 .left).1.1
  exact ⟨h1.1.2.2.1.image_eq, h1.2, S13S1.sub_half h⟩

theorem piece_one {s t : Side} {c : Curve} {v w : Node} {k : ℕ} (hw : v.piece s t c k = some w) : md w.duo.1 = 1 := by
  unfold S44.Node.piece at hw
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hw
  have hs : ((S44.cutList s t v.duo c).out k).isSome := by rw [hp]; rfl
  have h := ((P468.cutList_spec hs).2 k hs).1
  have e : fieldAt (S44.cutList s t v.duo c).out k = p.2 := by simp [fieldAt, hp]
  rwa [e] at h

theorem bead_one {s : Side} {x : Duo} {σ : List ℕ} {v : Node} (hσ : σ ≠ []) (hv : bead s x σ = some v) : md v.duo.1 = 1 := by
  obtain ⟨k, τ, rfl⟩ := List.exists_cons_of_ne_nil hσ
  obtain ⟨u, -, h⟩ := Option.bind_eq_some_iff.1 hv
  exact piece_one h

theorem cell_one {s : Side} {x : Duo} {σ : List ℕ} {v : Node} (hv : cell s x σ = some v) : md v.duo.1 = 1 := by
  obtain ⟨-, u, k, -, h⟩ := P468.cell_entry hv
  exact piece_one h

theorem piece_G0 {s s' : Side} {n k : ℕ} {v w : Node} (h : NodeOK s n v.duo) (hw : v.piece s' s.opp (nodeLine s n v.duo.2) k = some w) :
    w.duo.1 ∈ G0 := by
  have h1 := h.piece s' k
  rw [hw] at h1
  have h2 := P467.row_can h.gc (h.side s') k
  obtain ⟨e, -, -, -, h4, h5⟩ := P467.row_spec h.gc (h.side s')
  rw [← h1, h4] at h2
  exact h5 k (w.label, w.duo.1) h2.symm

theorem cell_G0 {s : Side} {x : Duo} {σ : List ℕ} {v w : Node} (hv : bead s x σ = some v) (h : NodeOK s σ.length v.duo)
    (hw : cell s x σ = some w) : w.duo.1 ∈ G0 := by
  obtain ⟨-, u, k, hu, hp⟩ := P468.cell_entry hw
  obtain rfl : v = u := Option.some.inj (hv.symm.trans hu)
  exact piece_G0 h hp

theorem lists_zero (s t : Side) (v : Node) : nodeLists s 0 v t = nodeLists t 0 v t := by
  simp [nodeLists, S44.nodeLine]

theorem piece_zero (R : Reader) (s t : Side) (v : Node) (k : ℕ) : R.piece s 0 v t k = R.piece t 0 v t k := by
  unfold Reader.piece
  simp only [lists_zero s t v, ite_true]

theorem next_in {s : Side} {x : Duo} {σ : List ℕ} {v : Node} {k : ℕ} (hv : bead s x σ = some v)
    (hk : ((nodeLists s σ.length v (if σ = [] then s else s.opp)).out k).isSome) :
    ∃ w, bead s x (k :: σ) = some w ∧ IsNext s σ.length v (if σ = [] then s else s.opp) k w := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hk
  have e := S49.bead_cons s x k σ
  rw [hv, Option.bind_some] at e
  simp only [hp, Option.map_some] at e
  exact ⟨_, e, isNext_map (by rw [hp]; rfl)⟩

theorem cell_of {s : Side} {x : Duo} {σ : List ℕ} {v : Node} {k : ℕ} (h : NodeOK s σ.length v.duo) (hσ : σ ≠ [])
    (hv : bead s x σ = some v) (hk : ((nodeLists s σ.length v s).out k).isSome) : ∃ w, cell s x σ = some w ∧ IsNext s σ.length v s k w := by
  have hl : σ.length ≠ 0 := fun h => hσ (List.length_eq_zero_iff.1 h)
  have e : ∀ k, v.piece s s.opp (nodeLine s σ.length v.duo.2) k = ((nodeLists s σ.length v s).out k).map (fun p =>
      (⟨p.1, (p.2, S41.psiIn ((nodeLists s σ.length v s).piece k) v.duo.2), v.chart ∘ ((nodeLists s σ.length v s).piece k).F⟩ : Node)) := fun k => by
    unfold nodeLists; rw [ite_eq_right hl]; rfl
  have hk' : (v.piece s s.opp (nodeLine s σ.length v.duo.2) k).isSome := by rw [e]; simpa using hk
  obtain rfl : k = 0 := (h.one hl k).1 ((h.isSome s k).1 hk')
  have H : ∃ k, (v.piece s s.opp (nodeLine s σ.length v.duo.2) k).isSome := ⟨0, hk'⟩
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hk'
  refine ⟨w, ?_, isNext_map (by rw [← e]; exact hw)⟩
  unfold S44.cell
  rw [ite_eq_right hσ, hv, Option.bind_some]
  show (if H : ∃ k, (v.piece s s.opp (nodeLine s σ.length v.duo.2) k).isSome then v.piece s s.opp (nodeLine s σ.length v.duo.2) (Nat.find H) else none) = _
  rw [dite_eq_left H, (Nat.find_eq_zero H).2 hk', hw]

end CriticalFK.P609
