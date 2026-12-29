import CriticalFK.P1118Keys
import CriticalFK.P873Rename
import CriticalFK.P564DiskCode

/-! P1118: every disk of a block comes from one retained piece, and from one step of it if the
piece is a sweep. Different places give disks without a common dart. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1118
open I01 S03

variable {x : PalmSample}

theorem descendMosaic_injective (a : List ℕ) :
    ∀ {c d : FanCaller (ST1.representative x.2.1.1.1)}, Function.Injective c.disk.dart →
      descendMosaicCaller x c a = some d → Function.Injective d.disk.dart := by
  induction a with
  | nil => intro c d hc h; cases Option.some.inj h; exact hc
  | cons i a ih =>
    intro c d hc h
    unfold descendMosaicCaller at h
    obtain ⟨⟨f, q, r⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split_ifs at h
    obtain ⟨j, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
    refine ih ?_ h
    rw [P505.detachedCaller_disk]
    exact (P505.callerTrace_injective x.2.1 c (List.mem_of_getElem? he)).1

theorem mosaicCaller_fit {a : S12.Address} {c} (h : mosaicCaller x a = some c) : Fit c.disk := by
  refine ⟨P872.exact_mosaic h, ?_⟩
  unfold mosaicCaller at h
  obtain ⟨pair, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨h1, h2⟩ := P505.embeddedCut_injective _ hp
  rcases a with _ | ⟨_ | i, a⟩
  · cases Option.some.inj h; exact h1
  · exact descendMosaic_injective a (c := freshCaller x.2.1 pair.2 true) h2 h
  · exact descendMosaic_injective (i :: a) (c := freshCaller x.2.1 pair.1 true) h1 h

theorem caller_of_trace {a : S12.Address} {i : ℕ} {e} (h : (mosaicTrace x a)[i]? = some e) :
    ∃ c, mosaicCaller x a = some c := by
  cases hc : mosaicCaller x a with
  | none => simp [mosaicTrace, hc] at h
  | some c => exact ⟨c, rfl⟩

theorem caller_of_state {a : S12.Address} {i : ℕ} {z} (h : mosaicState x a i = some z) :
    ∃ c, mosaicCaller x a = some c := by
  cases hc : mosaicCaller x a with
  | none => simp [mosaicState, hc] at h
  | some c => exact ⟨c, rfl⟩

theorem child_fit {a : S12.Address} {i : ℕ} {e} (h : (mosaicTrace x a)[i]? = some e) :
    Fit e.child := by
  obtain ⟨c, hc⟩ := caller_of_trace h
  obtain ⟨z, -, hv, hx, -, -⟩ := P872.step_data hc h
  exact ⟨(P872.exact_event hx hv).1, (P505.isPeelEvent_injective hv).1⟩

theorem state_fit {a : S12.Address} {i : ℕ} {z} (h : mosaicState x a i = some z) :
    Fit z.disk := by
  obtain ⟨c, hc⟩ := caller_of_state h
  refine ⟨(P872.state_anti hc (Nat.zero_le i) (P874.requestState_zero hc) h).1, ?_⟩
  rw [P874.requestState_eq hc] at h
  unfold P874.stateAt at h
  split_ifs at h
  · cases h; exact (mosaicCaller_fit hc).injective
  · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨y, -, hv, -⟩ := P872.step_data hc he
    exact hv.2.1.1

section reroot
variable {n : ℕ+} {M : ST1.Decorated n}

theorem rerootAt_fit {D : EmbeddedDisk M} (hD : Fit D) (i : ℕ) : Fit (D.rerootAt i) := by
  unfold EmbeddedDisk.rerootAt
  split
  · rename_i h
    obtain ⟨r, -, hf, hn, hc, -⟩ := h.choose_spec.choose_spec
    refine ⟨⟨fun a => ?_, fun a => ?_, fun a ha => ?_⟩, hD.injective.comp (Equiv.injective _)⟩
    · exact (congrArg D.dart (hf a)).trans (hD.exact.1 _)
    · exact (hc a).trans (hD.exact.2.1 _)
    · exact (congrArg D.dart (hn a)).trans (hD.exact.2.2 _ ((hc a).1 ha))
  · exact hD

theorem rerootAt_range (D : EmbeddedDisk M) (i : ℕ) :
    range (D.rerootAt i).dart = range D.dart := by
  have key : ∀ E, E = D.rerootAt i → range E.dart = range D.dart := by
    intro E hE
    unfold EmbeddedDisk.rerootAt at hE
    split at hE
    · subst hE
      exact (Equiv.surjective _).range_comp _
    · rw [hE]
  exact key _ rfl
end reroot

/-- The place of a disk: a terminal with its number, or a sweep with its rank and a step. -/
abbrev Place := ℕ ⊕ (ℕ × ℕ)

variable (x) in
/-- The disk `D` stands at the place `s`. -/
def At (P : ℝ) (h : ℕ) (m : MosaicMarks) (D : EmbeddedDisk (ST1.representative x.2.1.1.1)) :
    Place → Prop
  | .inl j => ∃ p a t, (finiteMosaicPieces x P h m)[j]? = some p ∧ p.request = .terminal a t ∧
      p.terminalCell = some D
  | .inr (r,k) => ∃ p e, pieceWithSweep (finiteMosaicPieces x P h m) r = some p ∧
      p.events[k]? = some e ∧ e.child = D

variable {P : ℝ} {h : ℕ} {m : MosaicMarks} {D E : EmbeddedDisk (ST1.representative x.2.1.1.1)}

theorem piece_get {j : ℕ} {p : MosaicPiece x} (hp : (finiteMosaicPieces x P h m)[j]? = some p) :
    p = readMosaicPiece x P (mosaicRequests h) m j p.request := by
  unfold finiteMosaicPieces at hp
  rw [List.getElem?_map] at hp
  obtain ⟨⟨q, i⟩, hq, rfl⟩ := Option.map_eq_some_iff.mp hp
  rw [List.getElem?_zipIdx] at hq
  obtain ⟨q', -, hq'⟩ := Option.map_eq_some_iff.mp hq
  simp only [Prod.mk.injEq, Nat.zero_add] at hq'
  obtain ⟨rfl, rfl⟩ := hq'
  dsimp only
  rw [P873.read_request]

theorem terminal_darts {p : MosaicPiece x} {j : ℕ} {a t}
    (hp : (finiteMosaicPieces x P h m)[j]? = some p) (hr : p.request = .terminal a t)
    (hD : p.terminalCell = some D) : Fit D ∧ range D.dart = p.ownedDarts := by
  have hg := piece_get hp
  obtain ⟨z, hz, hD⟩ := Option.map_eq_some_iff.mp hD
  have hs : ∃ l, mosaicState x a l = some z := by
    rw [hg, hr] at hz
    exact ⟨_, hz⟩
  obtain ⟨l, hs⟩ := hs
  have ho : p.ownedDarts = range z.disk.dart := by
    unfold MosaicPiece.ownedDarts
    rw [hr, hz]
    rfl
  rw [ho]
  split_ifs at hD
  · subst hD; exact ⟨state_fit hs, rfl⟩
  · subst hD; exact ⟨rerootAt_fit (state_fit hs) _, rerootAt_range _ _⟩

theorem sweep_piece {r : ℕ} {p : MosaicPiece x}
    (hp : pieceWithSweep (finiteMosaicPieces x P h m) r = some p) :
    p ∈ finiteMosaicPieces x P h m ∧ ∃ j a t u, p.request = .sweep a t u ∧
      p = readMosaicPiece x P (mosaicRequests h) m j (.sweep a t u) := by
  have hm := P564.withSweep_mem hp
  refine ⟨hm, ?_⟩
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
  have hs : p.request.isSweep = true := by
    unfold pieceWithSweep at hp
    simpa using (List.mem_filter.mp (List.mem_of_getElem? hp)).2
  have hg := piece_get hj
  cases hr : p.request with
  | sweep a t u => rw [hr] at hg; exact ⟨j, a, t, u, rfl, hg⟩
  | _ => rw [hr] at hs; cases hs

theorem sweep_event {p : MosaicPiece x} {j : ℕ} {a t u} {k : ℕ} {e}
    (hp : p = readMosaicPiece x P (mosaicRequests h) m j (.sweep a t u))
    (he : p.events[k]? = some e) : (mosaicTrace x a)[p.first + k]? = some e := by
  have h1 : p.events = ((mosaicTrace x a).drop p.first).take (p.last - p.first) := by
    rw [hp]; rfl
  rw [h1, List.getElem?_take, List.getElem?_drop] at he
  split_ifs at he
  exact he

theorem sweep_darts {p : MosaicPiece x} {a t u} {k : ℕ} {e} (hr : p.request = .sweep a t u)
    (he : p.events[k]? = some e) : range e.child.dart ⊆ p.ownedDarts := by
  intro d hd
  unfold MosaicPiece.ownedDarts
  rw [hr]
  exact ⟨e, List.mem_of_getElem? he, hd⟩

theorem At.fit {s : Place} (hD : At x P h m D s) : Fit D := by
  rcases s with j | ⟨r, k⟩
  · obtain ⟨p, a, t, hp, hr, hD⟩ := hD
    exact (terminal_darts hp hr hD).1
  · obtain ⟨p, e, hp, he, rfl⟩ := hD
    obtain ⟨-, j, a, t, u, -, hg⟩ := sweep_piece hp
    exact child_fit (sweep_event hg he)

/-- Disks at different places have no common dart. -/
theorem At.disjoint (hd : PiecesDisjoint x P h m) {s s' : Place}
    (hD : At x P h m D s) (hE : At x P h m E s') (hs : s ≠ s') :
    Disjoint (range D.dart) (range E.dart) := by
  have hall : ∀ p ∈ finiteMosaicPieces x P h m, ∀ q ∈ finiteMosaicPieces x P h m, p ≠ q →
      Disjoint p.ownedDarts q.ownedDarts := by
    intro p hp q hq hpq
    obtain ⟨i, h1, rfl⟩ := List.mem_iff_getElem.mp hp
    obtain ⟨j, h2, rfl⟩ := List.mem_iff_getElem.mp hq
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact List.pairwise_iff_getElem.mp hd.1 _ _ h1 h2 h
    · subst h; exact absurd rfl hpq
    · exact (List.pairwise_iff_getElem.mp hd.1 _ _ h2 h1 h).symm
  have mixed : ∀ {D E : EmbeddedDisk (ST1.representative x.2.1.1.1)} {j r k : ℕ},
      At x P h m D (.inl j) → At x P h m E (.inr (r,k)) →
        Disjoint (range D.dart) (range E.dart) := by
    rintro D E j r k ⟨p, a, t, hp, hr, hD⟩ ⟨q, e, hq, he, rfl⟩
    obtain ⟨hm, -, b, v, w, hr', -⟩ := sweep_piece hq
    have := hall p (List.mem_of_getElem? hp) q hm (by rintro rfl; rw [hr] at hr'; cases hr')
    rw [(terminal_darts hp hr hD).2]
    exact this.mono_right (sweep_darts hr' he)
  rcases s with j | ⟨r, k⟩ <;> rcases s' with j' | ⟨r', k'⟩
  · obtain ⟨p, a, t, hp, hr, hD⟩ := hD
    obtain ⟨q, b, u, hq, hr', hE⟩ := hE
    rw [(terminal_darts hp hr hD).2, (terminal_darts hq hr' hE).2]
    have hj : j ≠ j' := fun h => hs (by rw [h])
    obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.mp hp
    obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.mp hq
    rcases Nat.lt_or_gt_of_ne hj with h | h
    · exact List.pairwise_iff_getElem.mp hd.1 _ _ h1 h2 h
    · exact (List.pairwise_iff_getElem.mp hd.1 _ _ h2 h1 h).symm
  · exact mixed hD hE
  · exact (mixed hE hD).symm
  · obtain ⟨p, e, hp, he, rfl⟩ := hD
    obtain ⟨q, f, hq, hf, rfl⟩ := hE
    obtain ⟨-, j, a, t, u, hr, hg⟩ := sweep_piece hp
    obtain ⟨-, j', a', t', u', hr', hg'⟩ := sweep_piece hq
    by_cases hrr : r = r'
    · subst hrr
      obtain rfl : p = q := Option.some.inj (hp.symm.trans hq)
      have hk : k ≠ k' := fun h => hs (by rw [h])
      obtain ⟨rfl, -, -⟩ : a = a' ∧ t = t' ∧ u = u' := by
        rw [hr] at hr'; simpa using hr'
      have h1 := sweep_event hg he
      have h2 := sweep_event hg hf
      obtain ⟨c, hc⟩ := caller_of_trace h1
      exact (P872.at_disj hc (show p.first + k ≠ p.first + k' by omega)).mono
        (P872.child_at hc h1) (P872.child_at hc h2)
    · refine Disjoint.mono (sweep_darts hr he) (sweep_darts hr' hf) ?_
      have hfl := hd.1.filter (fun p => p.request.isSweep)
      unfold pieceWithSweep at hp hq
      obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.mp hp
      obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.mp hq
      rcases Nat.lt_or_gt_of_ne hrr with h | h
      · exact List.pairwise_iff_getElem.mp hfl _ _ h1 h2 h
      · exact (List.pairwise_iff_getElem.mp hfl _ _ h2 h1 h).symm

#print axioms At.fit
#print axioms At.disjoint
end CriticalFK.P1118
