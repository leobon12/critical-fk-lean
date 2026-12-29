import CriticalFK.P1695Chain
import CriticalFK.P1692Parts
import CriticalFK.P865Sums
import CriticalFK.P865Labels

/-! P1695: two requests which designate one jump of a caller are linked by the text of the chart. Finite part, one realization: two neighbouring slices of a
ring end and begin at two marks which differ by at most one over the length of the ring; chunks with a common mark have the same cutoff and rank. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1695
open I01 S08 P865 P873 P872 S03

variable {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {e : S12.Address}

/-- A jump request of a legal chart designates the first step of its piece. -/
theorem desig {i : ℕ} {r : MosaicRequest} (hr : q[i]? = some r) (hj : r.isJump = true) (ha : r.address = e)
    (hv : (readMosaicPiece x P q m i r).Valid P q m) : designatedStep x P q m e i = some (readMosaicPiece x P q m i r).first := by
  have key : ∀ ε f, (mosaicJump x e P ε f (m.2[i]?.getD 0)).isSome →
      ∃ j ev, mosaicJump x e P ε f (m.2[i]?.getD 0) = some (j, ev) ∧ (mosaicJumpIndices x e P ε f)[m.2[i]?.getD 0]? = some j := by
    intro ε f h
    obtain ⟨⟨j, ev⟩, h1⟩ := Option.isSome_iff_exists.1 h
    refine ⟨j, ev, h1, ?_⟩
    obtain ⟨j', h2, h3⟩ := Option.bind_eq_some_iff.1 h1
    obtain ⟨ev', -, h4⟩ := Option.bind_eq_some_iff.1 h3
    cases h4; exact h2
  have none_bad : ∀ ε f, mosaicJump x e P ε f (m.2[i]?.getD 0) = none → (readMosaicPiece x P q m i r).before = none →
      False := fun _ _ _ h => by have := hv.2.1; rw [h] at this; cases this
  subst ha
  unfold designatedStep
  rw [hr]
  cases r with
  | bridge a ε =>
    simp only [MosaicRequest.address] at key none_bad ⊢
    simp only [ite_true]
    cases h : mosaicJump x a P ε false (m.2[i]?.getD 0) with
    | none => exact (none_bad ε false h (by simp only [readMosaicPiece, MosaicRequest.address, h])).elim
    | some je =>
      obtain ⟨j, ev, h1, h2⟩ := key ε false (by rw [h]; rfl)
      rw [h2]; simp only [readMosaicPiece, MosaicRequest.address, h1]
  | face a ε | chunk a ε t u =>
    simp only [MosaicRequest.address] at key none_bad ⊢
    simp only [ite_true]
    cases h : mosaicJump x a P ε true (m.2[i]?.getD 0) with
    | none => exact (none_bad ε true h (by simp only [readMosaicPiece, MosaicRequest.address, h])).elim
    | some je =>
      obtain ⟨j, ev, h1, h2⟩ := key ε true (by rw [h]; rfl)
      rw [h2]; simp only [readMosaicPiece, MosaicRequest.address, h1]
  | _ => cases hj

/-- Two chunks with a common mark. -/
def Linked (q : MosaicRequests) (e : S12.Address) (a b : ℕ) : Prop :=
  ∃ ε t u ε' t' u' lo hi k, q[a]? = some (.chunk e ε t u) ∧ q[b]? = some (.chunk e ε' t' u') ∧
    .mark lo hi k ∈ [t, u] ∧ .mark lo hi k ∈ [t', u']

theorem Linked.symm {a b : ℕ} (h : Linked q e a b) : Linked q e b a := by
  obtain ⟨ε, t, u, ε', t', u', lo, hi, k, h1, h2, h3, h4⟩ := h
  exact ⟨ε', t', u', ε, t, u, lo, hi, k, h2, h1, h4, h3⟩

theorem Linked.step {a b : ℕ} (h : Linked q e a b) (hm : MarksSeparate q m) (x : PalmSample) (P : ℝ) :
    designatedStep x P q m e a = designatedStep x P q m e b := by
  obtain ⟨ε, t, u, ε', t', u', lo, hi, k, h1, h2, h3, h4⟩ := h
  have := (hm a b _ _ h1 h2 lo hi lo hi k h3 h4).2.2
  simp only [markAxis, Prod.mk.injEq, true_and] at this
  unfold designatedStep
  simp only [h1, h2, ite_true, this.1, this.2]

/-- The active dart of a bridge belongs to its request alone. -/
theorem bridge_own (A : Adm x P q m) {i i' : ℕ} {ε ε' : ℚ} (h : q[i]? = some (.bridge e ε)) (h' : q[i']? = some (.bridge e ε'))
    (hf : (readMosaicPiece x P q m i (.bridge e ε)).first = (readMosaicPiece x P q m i' (.bridge e ε')).first) : i = i' := by
  by_contra hne
  obtain ⟨z, ev, h1, h2, h3, h4⟩ := jump_before h rfl (A.valid _ _ h)
  obtain ⟨z', ev', h1', h2', h3', h4'⟩ := jump_before h' rfl (A.valid _ _ h')
  simp only [MosaicRequest.address] at h1 h2 h1' h2'
  rw [← hf, h1] at h1'; cases h1'
  rw [← hf, h2] at h2'; cases h2'
  obtain ⟨ev'', s, j, h5, h6, -⟩ := bridge_kind (A.valid _ _ h)
  rw [h4] at h5; cases h5
  obtain ⟨c, hc⟩ := caller_of (A.valid _ _ h) (by rintro ⟨_, _, h⟩; cases h)
  obtain ⟨z', hz', hv, -⟩ := step_data hc h2
  cases hz'.symm.trans h1
  have hinj := hv.1.1
  have key : ∀ D E : EmbeddedDisk (ST1.representative x.2.1.1.1), EmbeddedBridge z D E →
      ∃ d ∈ range z.disk.dart, d ∉ range D.dart ∧ d ∉ range E.dart := by
    rintro D E ⟨g, -, h1, h2, -⟩
    refine ⟨z.disk.dart (g (.inr false)), ⟨_, rfl⟩, ?_, ?_⟩
    · rintro ⟨a, ha⟩; rw [h1] at ha; cases g.injective (hinj ha)
    · rintro ⟨a, ha⟩; rw [h2] at ha; cases g.injective (hinj ha)
  obtain ⟨d, hd, hd1, hd2⟩ : ∃ d ∈ range z.disk.dart, d ∉ range ev.child.dart ∧ d ∉ range ev.after.disk.dart := by
    have h7 := hv.2.2.2.2
    rw [h6] at h7
    cases hi : ev.instruction with
    | face => rw [hi] at h7; exact h7.elim
    | bridge s' j' pr =>
      rw [hi] at h7
      have h8 := h7.2.2.2.1
      split_ifs at h8
      · exact key _ _ h8
      · obtain ⟨d, h9, h10, h11⟩ := key _ _ h8; exact ⟨d, h9, h11, h10⟩
  have own : ∀ {k : ℕ} {κ : ℚ}, (readMosaicPiece x P q m k (.bridge e κ)).before = some z → (readMosaicPiece x P q m k (.bridge e κ)).events = [ev] →
      d ∈ (readMosaicPiece x P q m k (.bridge e κ)).ownedDarts := by
    intro k κ g1 g2
    unfold MosaicPiece.ownedDarts
    rw [P865.request_eq]
    exact ⟨⟨z, g1, hd⟩, fun e' he => by rw [g2] at he; rw [List.mem_singleton.1 he]; exact ⟨hd1, hd2⟩⟩
  exact Set.disjoint_left.1 (A.apart _ _ _ _ h h' hne).1 (own h3 h4) (own h3' h4')

theorem flip_at {p : ℕ → Prop} {L a b : ℕ} (ha : a < L) (hb : b < L) (h : p a) (h' : ¬ p b) :
    ∃ o, o + 1 < L ∧ ¬ (p o ↔ p (o + 1)) := by
  by_contra hc
  push Not at hc
  have all : ∀ o < L, (p o ↔ p 0) := by
    intro o
    induction o with
    | zero => intro _; rfl
    | succ o ih => intro ho; exact (hc o ho).symm.trans (ih (by omega))
  exact h' ((all b hb).2 ((all a ha).1 h))

theorem floor_mark {L : ℕ} {t : MosaicTime} {o : ℕ} (hj : t.isJumpCut = false) (h0 : 0 < o) (h1 : o < L)
    (h : ⌊(L : ℝ) * mosaicTime m t⌋₊ = o) : (∃ lo hi k, t = .mark lo hi k) ∧ (o : ℝ) ≤ L * mosaicTime m t ∧ L * mosaicTime m t < o + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · cases t with
    | mark lo hi k => exact ⟨_, _, _, rfl⟩
    | start => simp [mosaicTime] at h; omega
    | stop => simp [mosaicTime] at h; omega
    | beforeJump i => cases hj
    | afterJump i => cases hj
  · rw [← h]
    refine Nat.floor_le ?_
    by_contra hc
    rw [Nat.floor_of_nonpos (not_le.1 hc).le] at h; omega
  · rw [← h]; exact Nat.lt_floor_add_one _

/-- **Two neighbouring slices.** If the ring of request i has slices with R and slices without R, then two of them, one with and one without R, meet at
two marks which differ by at most one over the length of the ring. -/
theorem neighbours (A : Adm x P q m) {i i' : ℕ} (hi : i ∈ rings q e) (hi' : i' ∈ rings q e) (hf : firstAt x P m q i' = firstAt x P m q i)
    {ev side runs} (he : (mosaicTrace x e)[firstAt x P m q i]? = some ev) (hs : ev.step = .face side runs) (R : ℕ → Prop) (h : R i) (h' : ¬ R i') :
    ∃ (a b : ℕ) (ε : ℚ) (t : MosaicTime) (ε' : ℚ) (u' : MosaicTime) (lo hi : ℚ) (k : ℕ) (lo' hi' : ℚ) (k' : ℕ),
      q[a]? = some (.chunk e ε t (.mark lo hi k)) ∧ q[b]? = some (.chunk e ε' (.mark lo' hi' k') u') ∧ ¬ (R a ↔ R b) ∧ 0 < runs.length ∧
      |mosaicTime m (.mark lo hi k) - mosaicTime m (.mark lo' hi' k')| ≤ 1 / runs.length := by
  have rd : ∀ {j r}, q[j]? = some r → isRing r = true → r.address = e → firstAt x P m q j = firstAt x P m q i →
      (readMosaicPiece x P q m j r).outerStart < (readMosaicPiece x P q m j r).outerStop ∧
      (readMosaicPiece x P q m j r).outerStop ≤ runs.length ∧ (readMosaicPiece x P q m j r).events = [ev] := by
    intro j r hj hr ha hfj
    subst ha
    obtain ⟨c, e', z, side', runs', -, h2, -, h3, -, h4, h5, h6, -⟩ := ring_read hr (A.valid j r hj)
    rw [← firstAt_eq hj, hfj, he] at h2; cases h2
    rw [hs] at h4; cases h4
    exact ⟨h5, h6, h3⟩
  have dis : ∀ {j j' r r'}, q[j]? = some r → isRing r = true → r.address = e → firstAt x P m q j = firstAt x P m q i →
      q[j']? = some r' → isRing r' = true → r'.address = e → firstAt x P m q j' = firstAt x P m q i → ∀ o,
      (readMosaicPiece x P q m j r).outerStart ≤ o → o < (readMosaicPiece x P q m j r).outerStop →
      (readMosaicPiece x P q m j' r').outerStart ≤ o → o < (readMosaicPiece x P q m j' r').outerStop → j = j' := by
    intro j j' r r' h1 h2 h3 h4 h1' h2' h3' h4' o g1 g2 g3 g4
    by_contra hne
    have := (compete A.toFine h1' h2' h1 (h3.trans h3'.symm) hne).2.2 h2 (by rw [← firstAt_eq h1, ← firstAt_eq h1', h4, h4'])
    omega
  obtain ⟨r, hr, r1, r2⟩ := mem_rings.1 hi
  obtain ⟨r', hr', r1', r2'⟩ := mem_rings.1 hi'
  obtain ⟨g1, g2, -⟩ := rd hr r1 r2 rfl
  obtain ⟨g1', g2', -⟩ := rd hr' r1' r2' hf
  let p : ℕ → Prop := fun o => ∃ j s, q[j]? = some s ∧ isRing s = true ∧ s.address = e ∧ firstAt x P m q j = firstAt x P m q i ∧
    (readMosaicPiece x P q m j s).outerStart ≤ o ∧ o < (readMosaicPiece x P q m j s).outerStop ∧ R j
  obtain ⟨o, h1, h2⟩ := flip_at (p := p) (lt_of_lt_of_le g1 g2) (lt_of_lt_of_le g1' g2') ⟨i, r, hr, r1, r2, rfl, le_rfl, g1, h⟩
    (by
      rintro ⟨j, s, s1, s2, s3, s4, s5, s6, s7⟩
      exact h' (dis s1 s2 s3 s4 hr' r1' r2' hf _ s5 s6 le_rfl g1' ▸ s7))
  obtain ⟨a, s, a1, a2, a3, a4, a5, a6⟩ := ring_full A hi he hs (show o < runs.length by omega)
  obtain ⟨b, s', b1, b2, b3, b4, b5, b6⟩ := ring_full A hi he hs h1
  have ra : R a ↔ p o := ⟨fun h => ⟨a, s, a1, a2, a3, a4, a5, a6, h⟩, fun ⟨j, w, s1, s2, s3, s4, s5, s6, s7⟩ =>
    dis s1 s2 s3 s4 a1 a2 a3 a4 _ s5 s6 a5 a6 ▸ s7⟩
  have rb : R b ↔ p (o + 1) := ⟨fun h => ⟨b, s', b1, b2, b3, b4, b5, b6, h⟩, fun ⟨j, w, s1, s2, s3, s4, s5, s6, s7⟩ =>
    dis s1 s2 s3 s4 b1 b2 b3 b4 _ s5 s6 b5 b6 ▸ s7⟩
  have hne : ¬ (R a ↔ R b) := fun h => h2 (ra.symm.trans (h.trans rb))
  have hab : a ≠ b := fun h => hne (by rw [h])
  have e1 : (readMosaicPiece x P q m a s).outerStop = o + 1 := by
    by_contra hc
    exact hab (dis a1 a2 a3 a4 b1 b2 b3 b4 (o + 1) (by omega) (by omega) b5 b6)
  have e2 : (readMosaicPiece x P q m b s').outerStart = o + 1 := by
    by_contra hc
    exact hab (dis a1 a2 a3 a4 b1 b2 b3 b4 o a5 a6 (by omega) (by omega))
  obtain ⟨-, -, a7⟩ := rd a1 a2 a3 a4
  obtain ⟨-, -, b7⟩ := rd b1 b2 b3 b4
  have cut : ∀ {j w}, q[j]? = some w → isRing w = true → w.address = e → (readMosaicPiece x P q m j w).events = [ev] →
      (∃ κ, w = .face e κ ∧ (readMosaicPiece x P q m j w).outerStart = 0 ∧ (readMosaicPiece x P q m j w).outerStop = runs.length) ∨
      ∃ κ y y', w = .chunk e κ y y' ∧ (readMosaicPiece x P q m j w).outerStart = ⌊(runs.length : ℝ) * mosaicTime m y⌋₊ ∧
        (readMosaicPiece x P q m j w).outerStop = ⌊(runs.length : ℝ) * mosaicTime m y'⌋₊ ∧ y.isJumpCut = false ∧ y'.isJumpCut = false := by
    intro j w hj hw ha hev
    have hv := A.valid _ _ hj
    cases w with
    | face b κ =>
      simp only [MosaicRequest.address] at ha; subst ha
      left
      cases hm : mosaicJump x b P κ true (m.2[j]?.getD 0) with
      | none => simp only [readMosaicPiece, MosaicRequest.address, hm] at hev; cases hev
      | some je =>
        simp only [readMosaicPiece, MosaicRequest.address, hm, List.cons.injEq, and_true] at hev
        refine ⟨κ, rfl, ?_, ?_⟩ <;> simp only [readMosaicPiece, MosaicRequest.address, hm, hev, hs]
    | chunk b κ y y' =>
      simp only [MosaicRequest.address] at ha; subst ha
      right
      have h3 := hv.2.2.2
      rw [P865.request_eq] at h3
      cases hm : mosaicJump x b P κ true (m.2[j]?.getD 0) with
      | none => simp only [readMosaicPiece, MosaicRequest.address, hm] at hev; cases hev
      | some je =>
        simp only [readMosaicPiece, MosaicRequest.address, hm, List.cons.injEq, and_true] at hev
        refine ⟨κ, y, y', rfl, ?_, ?_, h3.2.2.2.1, h3.2.2.2.2.1⟩ <;> simp only [readMosaicPiece, MosaicRequest.address, hm, hev, hs]
    | _ => simp [isRing] at hw
  rcases cut a1 a2 a3 a7 with ⟨κ, -, -, c1⟩ | ⟨κ, y, y', rfl, -, c1, -, c2⟩
  · omega
  rcases cut b1 b2 b3 b7 with ⟨κ', -, c3, -⟩ | ⟨κ', w, w', rfl, c3, -, c4, -⟩
  · omega
  obtain ⟨⟨lo, hi, k, rfl⟩, d1, d2⟩ := floor_mark (m := m) c2 (Nat.succ_pos o) h1 (c1.symm.trans e1)
  obtain ⟨⟨lo', hi', k', rfl⟩, d3, d4⟩ := floor_mark (m := m) c4 (Nat.succ_pos o) h1 (c3.symm.trans e2)
  have hL : 0 < runs.length := by omega
  refine ⟨a, b, κ, y, κ', w', lo, hi, k, lo', hi', k', a1, b1, hne, hL, ?_⟩
  have hL' : (0 : ℝ) < runs.length := by exact_mod_cast hL
  rw [abs_le, neg_le, le_div_iff₀ hL', le_div_iff₀ hL']
  constructor <;> nlinarith

end CriticalFK.P1695
#print axioms CriticalFK.P1695.neighbours
#print axioms CriticalFK.P1695.bridge_own
