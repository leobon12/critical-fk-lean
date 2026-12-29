import CriticalFK.P865Owner
import CriticalFK.P1118Pieces

/-! P1404: every request of a live chart takes at least one dart or one triangle, and nothing of it lies in a retained disk of another
request. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1404
open I01 S03 P873 P872 P865

variable {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks}

theorem state_sub {a : S12.Address} {c} (hc : mosaicCaller x a = some c) {i j : ℕ} (h : i ≤ j)
    (hi : (mosaicState x a i).isSome) : St x a j ⊆ St x a i := by
  rintro d ⟨z, hz, hd⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hi
  exact ⟨y, hy, (state_anti hc h hy hz).2 hd⟩

/-- A request which takes something. -/
def Plain (r : MosaicRequest) : Prop := ¬ IsCentral r ∧ ∀ a, r ≠ .fresh a

theorem core (A : Adm x P q m) {i r} (hi : q[i]? = some r) (hr : Plain r)
    (hl : r.isSweep = true → ∃ e ∈ (readMosaicPiece x P q m i r).events, 0 < e.child.filling.1) :
    ∃ d ∈ stuff (readMosaicPiece x P q m i r), d ∈ St x r.address (readMosaicPiece x P q m i r).first := by
  have hv := A.valid i r hi
  obtain ⟨c, hc⟩ := caller_of hv hr.1
  cases r with
  | fresh a => exact absurd rfl (hr.2 a)
  | central u v => exact absurd ⟨u, v, rfl⟩ hr.1
  | terminal a t =>
    obtain ⟨z, hz, hp⟩ := A.alive i a t hi
    refine ⟨z.disk.dart (P656.slotDart z.disk hp 0), Or.inl ?_, z, hz, ⟨_, rfl⟩⟩
    unfold MosaicPiece.ownedDarts
    rw [request_eq]
    simp only [hz]
    exact ⟨_, rfl⟩
  | sweep a t u =>
    obtain ⟨e, he, hp⟩ := hl rfl
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp he
    have h1 : (readMosaicPiece x P q m i (.sweep a t u)).events = ((mosaicTrace x a).drop
      (readMosaicPiece x P q m i (.sweep a t u)).first).take ((readMosaicPiece x P q m i (.sweep a t u)).last -
        (readMosaicPiece x P q m i (.sweep a t u)).first) := rfl
    rw [h1, List.getElem?_take, List.getElem?_drop] at hn
    split_ifs at hn
    have hd : e.child.dart (P656.slotDart e.child hp 0) ∈ range e.child.dart := ⟨_, rfl⟩
    refine ⟨_, Or.inl ?_, state_sub hc (Nat.le_add_right _ n) hv.2.1 (at_sub _ (child_at hc hn hd))⟩
    unfold MosaicPiece.ownedDarts
    rw [request_eq]
    exact ⟨e, he, hd⟩
  | bridge a ε =>
    obtain ⟨e, s, j, hev, -, -, he⟩ := bridge_kind hv
    obtain ⟨z, hz, hpe, -, hsp, -⟩ := step_data hc he
    obtain ⟨d, hd, hd'⟩ := boundary_dart (P874.active_boundary hpe.1)
    refine ⟨d, Or.inl ?_, z, hz, hd⟩
    have hb : (readMosaicPiece x P q m i (.bridge a ε)).before = some z := by
      have hv1 := hv.2.1
      revert hz hv1
      simp only [readMosaicPiece]
      split <;> intro hz hv1
      · simp at hv1
      · exact hz
    unfold MosaicPiece.ownedDarts
    rw [request_eq]
    refine ⟨⟨z, hb, hd⟩, fun e' he' => ?_⟩
    rw [hev, List.mem_singleton] at he'
    subst he'
    exact ⟨fun h => hsp.slot d (Or.inl h) hd', fun h => hsp.slot d (Or.inr h) hd'⟩
  | face a ε | chunk a ε t u =>
    obtain ⟨c', e, z, side, runs, -, he, hz, -, hl0, hs, hlt, hle, hcell⟩ := ring_read rfl hv
    obtain ⟨z', hz', hpe, hx, -, -⟩ := step_data hc he
    obtain rfl := Option.some.inj (hz.symm.trans hz')
    obtain ⟨t0, ht0⟩ := ring_letter hpe hx hs (o := (readMosaicPiece x P q m i _).outerStart) (hlt.trans_le hle)
    refine ⟨.inl t0, Or.inr ⟨t0, ?_, rfl⟩, at_sub _ (exposed_at hc he hz ?_).1⟩
    · rcases hcell with h | ⟨-, -, h⟩ <;> rw [mem_ofPred_eq, h]
      · exact ht0.trans (slice_mono _ le_rfl hlt)
      · exact ht0.trans (slice_outer hs _ _)
    · unfold exposedOperation
      rw [hs]
      exact Or.inl (slice_outer hs _ _ (ht0 ⟨P874.centre, rfl⟩))

end CriticalFK.P1404
