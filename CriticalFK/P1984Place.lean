import CriticalFK.P1984Play
import CriticalFK.P1984Code
import CriticalFK.P1983Use

/-! P1984: the designated jumps and the ends of the pieces are the same in both maps, so y is a good chart (`good`) with the same code. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1984
open I01 S08 S03 P799 P873 P872 P865 P1893
open P1302 (callers childStep readsTarget entered stopStep)
open P1598 (rq pc Item)
open P1980 (mapF lab)
open P1921 (ent)
open P965 (IsCut)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x y : PalmSample} {a a' b : S12.Address} {R : List ℕ} {I : S12.Address → ℕ → Item}
  {Z : S12.Address → Filling}

/-- The exchange keeps what the requests read: the ranks of the big jumps, and the inner numbers at the ends of the slices. -/
structure Keep (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (R : List ℕ) (I : S12.Address → ℕ → Item) : Prop where
  pick : ∀ a ∈ callers c, ∀ ε ∈ jumpCutoffs c, ∀ f, ∀ t < stopStep c x P m a, ∀ e, (mosaicTrace x a)[t]? = some e →
    (Counts (I a t).1 f (ε * P) ↔ Counts e.step f (ε * P))
  ring : ∀ i r, (rq c)[i]? = some r → isRing r = true → ∀ e s runs runs', (mosaicTrace x r.address)[(pc c x P m i r).first]? = some e →
    e.step = .face s runs → (I r.address (pc c x P m i r).first).1 = .face s runs' →
    (runs'.take ⌊(runs.length : ℝ) * (P1514.cuts m r).1⌋₊).sum = (runs.take ⌊(runs.length : ℝ) * (P1514.cuts m r).1⌋₊).sum ∧
    (runs'.take ⌊(runs.length : ℝ) * (P1514.cuts m r).2⌋₊).sum = (runs.take ⌊(runs.length : ℝ) * (P1514.cuts m r).2⌋₊).sum
  mid : ∀ (i : ℕ) (t u : MosaicTime), (rq c)[i]? = some (MosaicRequest.central t u) →
    (R.take ⌊(palmBlue x : ℝ) * mosaicTime m t⌋₊).sum = ((P1302.centralRuns x).take ⌊(palmBlue x : ℝ) * mosaicTime m t⌋₊).sum ∧
    (R.take ⌊(palmBlue x : ℝ) * mosaicTime m u⌋₊).sum = ((P1302.centralRuns x).take ⌊(palmBlue x : ℝ) * mosaicTime m u⌋₊).sum

/-- A designated step is a big jump. -/
theorem desig_of {w : PalmSample} {i : ℕ} (h : ∃ l, designatedStep w P (rq c) m a i = some l) : ∃ r ε f, (rq c)[i]? = some r ∧ r.isJump = true ∧ r.address = a ∧
    ε ∈ jumpCutoffs c ∧ ∀ z : PalmSample, designatedStep z P (rq c) m a i = (jumps ((mosaicTrace z a).map (·.step)) f (ε * P))[m.2[i]?.getD 0]? := by
  obtain ⟨l, h⟩ := h
  unfold designatedStep at h ⊢
  cases hr : (rq c)[i]? with
  | none => rw [hr] at h; cases h
  | some r =>
    have hm : r ∈ P1751.requests c := List.mem_of_getElem? hr
    rw [hr] at h
    cases r with
    | bridge b ε =>
      dsimp only at h ⊢
      split_ifs at h with h1
      exact ⟨_, ε, false, rfl, rfl, h1, ⟨_, hm, .inl ⟨b, .inl rfl⟩⟩, fun z => by rw [ite_eq_left h1, indices_jumps]⟩
    | face b ε =>
      dsimp only at h ⊢
      split_ifs at h with h1
      exact ⟨_, ε, true, rfl, rfl, h1, ⟨_, hm, .inl ⟨b, .inr rfl⟩⟩, fun z => by rw [ite_eq_left h1, indices_jumps]⟩
    | chunk b ε t u =>
      dsimp only at h ⊢
      split_ifs at h with h1
      exact ⟨_, ε, true, rfl, rfl, h1, ⟨_, hm, .inr ⟨b, t, u, rfl⟩⟩, fun z => by rw [ite_eq_left h1, indices_jumps]⟩
    | _ => cases h

namespace Game
variable (G : Game c P m x y R I Z) (K : Keep c P m x R I)
include G K

theorem desig (a : S12.Address) (i : ℕ) : designatedStep y P (rq c) m a i = designatedStep x P (rq c) m a i := by
  have key : ∀ {w}, (∃ l, designatedStep w P (rq c) m a i = some l) → designatedStep y P (rq c) m a i = designatedStep x P (rq c) m a i := by
    intro w h
    obtain ⟨r, ε, f, hi, hj, rfl, h1, h2⟩ := desig_of h
    have hx := P1921.piece_desig G.st hi hj
    obtain ⟨e, -, h3, h4, h5, ha⟩ := G.st.jump_data hi hj
    rw [hx]
    rw [h2] at hx ⊢
    refine jumps_prefix (N := stopStep c x P m r.address) (fun t ht => ?_) (by omega) hx
    obtain ⟨e, e', j1, j2, j3, -⟩ := G.step ha ht
    exact ⟨_, _, by rw [List.getElem?_map, j1]; rfl, by rw [List.getElem?_map, j2]; rfl, j3 ▸ K.pick _ ha ε h1 f t ht _ j1⟩
  cases h : designatedStep x P (rq c) m a i with
  | some l => exact (key ⟨l, h⟩).trans h
  | none =>
    cases h' : designatedStep y P (rq c) m a i with
    | none => rfl
    | some l => rw [← h', ← h]; exact key ⟨l, h'⟩

theorem time (a : S12.Address) {t : MosaicTime} (ht : t ≠ .stop) : requestStep y P (rq c) m a t = requestStep x P (rq c) m a t := by
  cases t with
  | stop => exact absurd rfl ht
  | start => rfl
  | beforeJump i => simp only [requestStep, G.desig K a i]
  | afterJump i => simp only [requestStep, G.desig K a i]
  | mark lo hi k => rfl

omit K in
theorem jump_desig {i r} (hi : (rq c)[i]? = some r) (hj : r.isJump = true) :
    designatedStep x P (rq c) m r.address i = some (pc c x P m i r).first := P1921.piece_desig G.st hi hj

omit G K in
/-- A cut of a valid chart is not the end of the trace. -/
theorem cut_stop (S : P1921.St c P m x) {t : MosaicTime} (h : IsCut c.key.requests a t) : t ≠ .stop := by
  have hv : ∀ {r}, r ∈ rq c → ∃ i, (rq c)[i]? = some r ∧ (pc c x P m i r).Valid P (rq c) m := fun hr => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
    exact ⟨i, hi, S.adm.valid i _ hi⟩
  cases h with
  | start => simp
  | before => simp
  | after => simp
  | sweep_first h => obtain ⟨i, -, h⟩ := hv h; have h := h.2.2.2; rw [req_eq] at h; exact h.1.2.1
  | sweep_last h => obtain ⟨i, -, h⟩ := hv h; have h := h.2.2.2; rw [req_eq] at h; exact h.2.1.2.1
  | stop h => obtain ⟨i, -, h⟩ := hv h; have h := h.2.2.2; rw [req_eq] at h; exact h.1.2.1

theorem stp_eq {t : MosaicTime} (h : IsCut c.key.requests a t) : requestStep y P (rq c) m a t = requestStep x P (rq c) m a t :=
  G.time K a (cut_stop G.st h)

theorem ends {i r} (hi : (rq c)[i]? = some r) : (pc c y P m i r).first = (pc c x P m i r).first ∧ (pc c y P m i r).last = (pc c x P m i r).last := by
  have h1 := P1983.ends (w := x) (P := P) (m := m) hi fun hj => by rw [G.jump_desig hi hj]; rfl
  have h2 := P1983.ends (w := y) (P := P) (m := m) hi fun hj => by rw [G.desig K, G.jump_desig hi hj]; rfl
  obtain ⟨c1, c2⟩ := P1983.cuts (h := c.key.requests) hi
  have e1 := G.stp_eq K c1
  have e2 := G.stp_eq K c2
  exact ⟨h2.1.trans (e1.trans h1.1.symm), h2.2.trans (e2.trans h1.2.symm)⟩

/-- The slices have the same outer numbers. -/
theorem outer {i r} (hi : (rq c)[i]? = some r) (hc : P1752.isCut r = true) : (pc c y P m i r).outerStart = (pc c x P m i r).outerStart ∧
    (pc c y P m i r).outerStop = (pc c x P m i r).outerStop ∧ (P1302.place (pc c y P m i r)).2 = (P1302.place (pc c x P m i r)).2 := by
  cases r with
  | central t u =>
    have hb := G.blue
    refine ⟨?_, ?_, ?_⟩
    · change ⌊(palmBlue y : ℝ) * _⌋₊ = ⌊(palmBlue x : ℝ) * _⌋₊; rw [hb]
    · change ⌊(palmBlue y : ℝ) * _⌋₊ = ⌊(palmBlue x : ℝ) * _⌋₊; rw [hb]
    · exact hb
  | chunk a ε t u =>
    have hx := G.jump_desig hi rfl
    obtain ⟨e, h1, -, -, -, -, -, h2⟩ := P1983.jump_of hi rfl hx
    obtain ⟨e', h1', -, -, -, -, -, h2'⟩ := P1983.jump_of hi rfl ((G.desig K _ i).trans hx)
    obtain ⟨-, -, -, h4, h5, ha⟩ := G.st.jump_data hi rfl
    obtain ⟨e₁, e₂, j1, j2, -, j3, -⟩ := G.step ha (t := (pc c x P m i (.chunk a ε t u)).first) (by omega)
    cases h1.symm.trans j1
    cases h1'.symm.trans j2
    rcases h2 with ⟨-, h2⟩ | ⟨s, runs, h2, -, -, h3⟩
    · cases h2
    rcases h2' with ⟨-, h2'⟩ | ⟨s', runs', h2', -, -, h3'⟩
    · cases h2'
    rw [h2, h2'] at j3
    obtain ⟨_, h6, h7⟩ := j3.child_face
    cases h6
    obtain ⟨g1, g2, g3⟩ := h3 a ε t u rfl
    obtain ⟨g1', g2', g3'⟩ := h3' a ε t u rfl
    rw [h7] at g1' g2' g3'
    exact ⟨g1'.trans g1.symm, g2'.trans g2.symm, g3'.trans g3.symm⟩
  | _ => cases hc

end Game
end CriticalFK.P1984
