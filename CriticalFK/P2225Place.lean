import CriticalFK.P2225Ring
import CriticalFK.P2128Step
import CriticalFK.P1649Step

/-! P2225: the place of a label on the sides of one caller. `Pl`: position p from the active slot. A label which is made at step l (`Born`) keeps its side, and its position is moved by a
number which depends on the step only (`moved`); the labels of one step are contiguous (`mid`); a label which is on the boundary later but not before is made by a ring (`born_exists`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2225
open I01 S03 S08 P872 P1649 P965 P2128 P2129

variable {x : PalmSample} {n : S12.Address} {l F L : ℕ} {s σ : F14.Side} {p q p' q' v v' : ℕ}

/-- v stands at the position p of the side s at state l, counted from the active slot. -/
def Pl (x : PalmSample) (n : S12.Address) (l : ℕ) (s : F14.Side) (p v : ℕ) : Prop :=
  (p = 0 ∧ IsA x n l v) ∨ ∃ g, g + p = sideLen x n l s ∧ On x n l s g v

theorem pl_iff {z} (hz : mosaicState x n l = some z) : Pl x n l s p v ↔ (v,p) ∈ sideLabels z.frame s := by
  rw [P1649.mem_sideLabels, ← sideLen_eq hz]
  refine or_congr (and_congr_right fun _ => ⟨?_, fun h => ⟨z, hz, h.symm⟩⟩) (exists_congr fun g => and_congr_right fun _ => ⟨?_, fun h => ⟨z, hz, h⟩⟩)
  · rintro ⟨z', hz', h⟩; cases hz.symm.trans hz'; exact h.symm
  · rintro ⟨z', hz', h⟩; cases hz.symm.trans hz'; exact h

theorem pl_stk {z} (hz : mosaicState x n l = some z) : Pl x n l s p v ↔ (stk z.frame s)[p]? = some v := by
  rw [pl_iff hz]; exact List.mem_zipIdx_iff_getElem?

theorem Pl.val {z} (hz : mosaicState x n l = some z) (h : Pl x n l s p v) (h' : Pl x n l s p v') : v = v' :=
  Option.some.inj (((pl_stk hz).1 h).symm.trans ((pl_stk hz).1 h'))

theorem Pl.bd (H : Alive x n) (h : Pl x n l s p v) : Bd x n l v := h.elim (fun h => h.2.bd H) fun ⟨_, _, h⟩ => h.bd H

/-- **The same label at two states.** -/
theorem moved (H : Alive x n) (hFL : F ≤ L) (hL : ∃ w, mosaicState x n L = some w) (a : Pl x n F σ q v) (b : Pl x n L s p v) :
    (s = σ ∨ p = 0) ∧ q + sideLen x n L σ = p + sideLen x n F σ ∧ sideLen x n L σ ≤ low x n F L σ + p := by
  rcases hFL.lt_or_eq with hlt | rfl
  · rcases a with ⟨-, a⟩ | ⟨g, hg, a⟩
    · exact absurd (b.bd H) (a.gone H hlt)
    · have ht : ∃ z, mosaicState x n F = some z := a.imp fun _ h => h.1
      rcases b with ⟨rfl, b⟩ | ⟨g', hg', b⟩
      · obtain ⟨h1, h2⟩ := (a.later H hlt hL).2 b
        exact ⟨.inr rfl, by omega, by omega⟩
      · obtain ⟨h1, h2⟩ := b.old H hFL ht
        have h3 := h1.1 (a.bd H)
        obtain ⟨rfl, rfl⟩ := a.uniq H (h2 h3)
        exact ⟨.inl rfl, by omega, by omega⟩
  · rw [low_self]
    rcases a with ⟨rfl, a⟩ | ⟨g, hg, a⟩ <;> rcases b with ⟨rfl, b⟩ | ⟨g', hg', b⟩
    · exact ⟨.inr rfl, by omega, by omega⟩
    · exact absurd a (b.not_a H)
    · exact absurd b (a.not_a H)
    · obtain ⟨rfl, rfl⟩ := a.uniq H b
      exact ⟨.inl rfl, by omega, by omega⟩

/-- **Contiguous.** Between two labels of one side which stood on one side before, all labels stood there before. -/
theorem mid (H : Alive x n) (hFL : F ≤ L) (hF : ∃ z, mosaicState x n F = some z) (hL : ∃ w, mosaicState x n L = some w) {p₁ v₁ : ℕ}
    (a : Pl x n F σ q v) (a' : Pl x n F σ q' v') (b : Pl x n L s p v) (b₁ : Pl x n L s p₁ v₁) (b' : Pl x n L s p' v') (h : p ≤ p₁) (h' : p₁ ≤ p') :
    ∃ q₁, q₁ ≤ q' ∧ Pl x n F σ q₁ v₁ := by
  obtain ⟨w, hw⟩ := hL
  obtain ⟨-, c2, c3⟩ := moved H hFL ⟨w, hw⟩ a b
  obtain ⟨c1', c2', -⟩ := moved H hFL ⟨w, hw⟩ a' b'
  rcases h.lt_or_eq with h1 | rfl
  swap
  · exact ⟨q, by omega, b.val hw b₁ ▸ a⟩
  obtain rfl := c1'.resolve_right (by omega)
  rcases b₁ with ⟨h2, -⟩ | ⟨g, hg, b₁⟩
  · omega
  · have h3 : g < low x n F L s := by omega
    have h4 := (b₁.old H hFL hF).2 h3
    have h5 := h4.len
    exact ⟨sideLen x n F s - g, by omega, .inr ⟨g, by omega, h4⟩⟩

/-- The label v is made at step l: by a ring, at the position q from the new active slot, on the side σ. -/
structure Born (x : PalmSample) (n : S12.Address) (l : ℕ) (e : Ev x) (σ : F14.Side) (runs : List ℕ) (q v : ℕ) : Prop where
  trace : (mosaicTrace x n)[l]? = some e
  face : e.step = .face σ runs
  lt : q + 1 < runs.length
  pl : Pl x n (l+1) σ q v

theorem mem_stk {b : SlotFrame} : v ∈ stk b s ↔ v = b.active ∨ v ∈ b.sideList s := by simp [stk]

theorem stk_bd (H : Alive x n) {z} (hz : mosaicState x n l = some z) (h : v ∈ stk z.frame s) : Bd x n l v := by
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 h
  exact ((pl_stk hz).2 hp).bd H

/-- A label which is new after one step. -/
theorem born_step (H : Alive x n) {e} (he : (mosaicTrace x n)[l]? = some e) (h : Bd x n (l+1) v) (h0 : ¬ Bd x n l v) : ∃ σ runs q, Born x n l e σ runs q v := by
  obtain ⟨⟨c, hc⟩, -⟩ := id H
  obtain ⟨z, hz, hv, -, -, hw⟩ := step_data hc he
  -- off the target the label is on a side
  have h1 : ∃ s, v ∈ stk e.after.frame s := by
    rcases (bd_iff H).1 h with ⟨w, hw', h⟩ | h | ⟨s, g, w, hw', h⟩
    · cases hw.symm.trans hw'; exact ⟨.left, mem_stk.2 (.inl h.symm)⟩
    · exact absurd (((isT_iff H ⟨z, hz⟩ ⟨_, hw⟩).2 h).bd H) h0
    · cases hw.symm.trans hw'; exact ⟨s, mem_stk.2 (.inr (List.mem_of_getElem? h))⟩
  have old : ∀ {s}, v ∉ stk z.frame s := fun h => h0 (stk_bd H hz h)
  -- it is on the side of the step
  have side : ∀ σ : F14.Side, e.after.frame.sideList σ.other = z.frame.sideList σ.other → v ∈ stk e.after.frame σ := by
    intro σ ho
    obtain ⟨s, h1⟩ := h1
    rcases side_cases σ s with rfl | rfl
    · exact h1
    · rcases mem_stk.1 h1 with h2 | h2
      · exact mem_stk.2 (.inl h2)
      · exact absurd (mem_stk.2 (.inr (ho ▸ h2))) (old (s := σ.other))
  cases hs : e.step with
  | bridge σ j =>
    obtain ⟨-, h2, h3, -⟩ := bridge_stk hv hs
    have := side σ h3
    rw [h2] at this
    exact absurd (List.mem_of_mem_drop this) old
  | face σ runs =>
    obtain ⟨R, hR, h2, h3⟩ := face_stk hv hs
    have := side σ h3
    rw [h2] at this
    rcases List.mem_append.1 this with h4 | h4
    · obtain ⟨q, hq, hq'⟩ := List.mem_iff_getElem.1 h4
      refine ⟨σ, runs, q, he, hs, by omega, (pl_stk hw).2 ?_⟩
      rw [h2, List.getElem?_append_left hq, List.getElem?_eq_getElem hq, hq']
    · exact absurd (List.mem_of_mem_drop h4) old

theorem born_exists (H : Alive x n) {f : ℕ} (hf : f ≤ L) (h0 : ¬ Bd x n f v) (h : Bd x n L v) : ∃ l e σ runs q, f ≤ l ∧ l < L ∧ Born x n l e σ runs q v := by
  induction L, hf using Nat.le_induction with
  | base => exact absurd h h0
  | succ L hf ih =>
    by_cases h1 : Bd x n L v
    · obtain ⟨l, e, σ, runs, q, h2, h3, h4⟩ := ih h1
      exact ⟨l, e, σ, runs, q, h2, by omega, h4⟩
    · obtain ⟨w, hw, -⟩ := id h
      have h2 := P1374.state_length (by rw [hw]; rfl)
      obtain ⟨σ, runs, q, h3⟩ := born_step H (List.getElem?_eq_getElem (show L < (mosaicTrace x n).length by omega)) h h1
      exact ⟨L, _, σ, runs, q, hf, Nat.lt_succ_self _, h3⟩

/-- The number of the base at position q. -/
def rk (σ : F14.Side) (N q : ℕ) : ℕ := if σ = .left then q + 1 else N - 1 - q

/-- The ring of the step l, with its flags and the ranks of its outer bases. -/
structure RingAt (x : PalmSample) (n : S12.Address) (l : ℕ) (z : PeelState (mp x)) (e : Ev x) (σ : F14.Side) (runs : List ℕ)
    (φ : Fin (facePanel x.2.1 z e).length → Bool → ST1.Flag (ST4.size x.1)) (R : Fin (facePanel x.2.1 z e).length → ℕ) : Prop where
  trace : (mosaicTrace x n)[l]? = some e
  state : mosaicState x n l = some z
  ev : IsPeelEvent x.2.1 z e
  face : e.step = .face σ runs
  ring : Ringed (facePanel x.2.1 z e) φ
  ranks : P1646.Ranks (facePanel x.2.1 z e).outerBase true R runs.length
  base : ∀ q v, q + 1 < runs.length → Pl x n (l+1) σ q v → ∃ j, (facePanel x.2.1 z e).outerBase j = true ∧ (facePanel x.2.1 z e).label j = some v ∧ R j = rk σ runs.length q

theorem Born.ringAt (H : Alive x n) {e runs} (B : Born x n l e σ runs q v) : ∃ z φ R, RingAt x n l z e σ runs φ R := by
  obtain ⟨⟨c, hc⟩, -⟩ := id H
  obtain ⟨z, hz, hv, hx, -, hw⟩ := step_data hc B.trace
  obtain ⟨φ, hφ⟩ := face_ringed hx hv B.face
  obtain ⟨ρ, -, G⟩ := P1646.face_ring hv.1.1 B.face (P1343.event_face hv B.face) (P874.valid_pos hv.1)
  obtain ⟨R, -, hR, -, -, -, -, h1, -⟩ := G.ex
  refine ⟨z, φ, R, B.trace, hz, hv, B.face, hφ, hR, fun q v hq hp => ?_⟩
  have h2 := (pl_stk hw).1 hp
  rw [face_new hx hv B.face hq] at h2
  have h3 : 0 < rk σ runs.length q ∧ rk σ runs.length q < runs.length ∧ rk σ runs.length q - 1 = if σ = .left then q else runs.length - 2 - q := by
    unfold rk; split_ifs <;> omega
  obtain ⟨j, hj, hj'⟩ := hR.surj _ h3.2.1
  refine ⟨j, hj, ?_, hj'⟩
  rw [h1 j hj, hj']
  rw [ite_eq_right (by omega), h3.2.2, h2]; rfl

/-- Labels of the ring are not on the boundary before the step. -/
theorem RingAt.off {z e runs φ R} (G : RingAt x n l z e σ runs φ R) {j v} (h : (facePanel x.2.1 z e).label j = some v) : ¬ Bd x n l v := by
  rintro ⟨z', hz', h'⟩
  cases G.state.symm.trans hz'
  exact (P1343.label_sits G.ev G.face h).1.off h'
end CriticalFK.P2225
