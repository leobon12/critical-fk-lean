import CriticalFK.P1335Case
import CriticalFK.P1335Pick
import CriticalFK.P1335Facts

/-! P1335: a relation without neutral marks in a legal chart is a relation between the discrepancies of distinct long loops. -/
noncomputable section
open Set MeasureTheory Filter Topology CriticalFK.F07
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1335
open I01

section
variable {h : ℕ} {n : Fin (mosaicSchema (mosaicRequests h)).chunks → ℕ × MosaicRequest}
  {γ : IntVec (mosaicSchema (mosaicRequests h)).chunks} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

def Central (r : MosaicRequest) : Prop := ∃ t u, r = .central t u

/-- Two slices lie on one ring. -/
def OneRing (n : Fin (mosaicSchema (mosaicRequests h)).chunks → ℕ × MosaicRequest) (x : PalmSample) (P : ℝ) (m : MosaicMarks)
    (a b : Fin (mosaicSchema (mosaicRequests h)).chunks) : Prop :=
  (Central (n a).2 ∧ Central (n b).2) ∨ (¬ Central (n a).2 ∧ ¬ Central (n b).2 ∧ (n a).2.address = (n b).2.address ∧
    (readMosaicPiece x P (mosaicRequests h) m (n a).1 (n a).2).first = (readMosaicPiece x P (mosaicRequests h) m (n b).1 (n b).2).first)

/-- The cut of slice `a` at the time `t`. -/
def place (n : Fin (mosaicSchema (mosaicRequests h)).chunks → ℕ × MosaicRequest) (x : PalmSample) (P : ℝ) (m : MosaicMarks)
    (a : Fin (mosaicSchema (mosaicRequests h)).chunks) (t : MosaicTime) : ℕ := cutAt x P m (n a).2 (m.2[(n a).1]?.getD 0) t

theorem slice_at (hn : Chunks h n) (H : finiteMosaicAdmissible x P h m) (a) : Slice x P (mosaicRequests h) m (n a).1 (n a).2 :=
  slice_of (hn.chunk a) ((P865.fine_of H).valid _ _ (hn.get a))

theorem exposed_at (hn : Chunks h n) (H : finiteMosaicAdmissible x P h m) {a} (hc : ¬ Central (n a).2) :
    ∃ e side, Exposed x P (mosaicRequests h) m (n a).1 (n a).2 e side :=
  exposed_of (hn.chunk a) (fun t u h' => hc ⟨t, u, h'⟩) ((P865.fine_of H).valid _ _ (hn.get a))

theorem place_start (a) : place n x P m a .start = 0 := by simp [place, cutAt, mosaicTime]

/-- One mark, one place of one ring. -/
theorem same_mark (hn : Chunks h n) (H : finiteMosaicAdmissible x P h m) {a b} {t u : MosaicTime} {k : ℕ}
    (ht : t = (cuts (n a).2).1 ∨ t = (cuts (n a).2).2) (hu : u = (cuts (n b).2).1 ∨ u = (cuts (n b).2).2)
    (htk : markOf t = some k) (huk : markOf u = some k) : OneRing n x P m a b ∧ place n x P m a t = place n x P m b u := by
  obtain ⟨lo, hi, rfl, h1⟩ := mem_times ht htk
  obtain ⟨lo', hi', rfl, h2⟩ := mem_times hu huk
  obtain ⟨rfl, rfl, h3⟩ := H.1.2.2 _ _ _ _ (hn.get a) (hn.get b) lo hi lo' hi' k h1 h2
  have c1 := hn.chunk a
  have c2 := hn.chunk b
  unfold OneRing place
  generalize (n a).2 = r at *
  generalize (n b).2 = r' at *
  cases r <;> simp [MosaicRequest.times, MosaicRequest.isChunk] at h1 c1 <;>
    cases r' <;> simp [MosaicRequest.times, MosaicRequest.isChunk, markAxis] at h2 c2 h3
  · obtain ⟨rfl, rfl, h3⟩ := h3
    refine ⟨.inr ⟨by simp [Central], by simp [Central], rfl, ?_⟩, ?_⟩
    · simp only [readMosaicPiece, MosaicRequest.address, h3]
      split <;> rfl
    · unfold cutAt; rw [h3]; rfl
  · exact ⟨.inl ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩, rfl⟩

/-- Slices of one ring are disjoint. -/
theorem apart (hn : Chunks h n) (H : finiteMosaicAdmissible x P h m) {a b} (hab : a ≠ b) (hR : OneRing n x P m a b) :
    place n x P m a (cuts (n a).2).2 ≤ place n x P m b (cuts (n b).2).1 ∨
      place n x P m b (cuts (n b).2).2 ≤ place n x P m a (cuts (n a).2).1 := by
  have h1 := (P865.fine_of H).separate _ _ _ _ (hn.get a) (hn.get b) fun h' => hab (hn.inj h')
  have Sa := slice_at hn H a
  have Sb := slice_at hn H b
  unfold place
  rw [← Sa.start, ← Sa.stop, ← Sb.start, ← Sb.stop]
  have c1 := hn.chunk a
  have c2 := hn.chunk b
  have ea := fun hc => exposed_at hn H (a := a) hc
  have eb := fun hc => exposed_at hn H (a := b) hc
  unfold MosaicPiece.Separate at h1
  rw [P562.readMosaicPiece_request, P562.readMosaicPiece_request] at h1
  rcases hR with ⟨⟨t, u, h2⟩, ⟨t', u', h3⟩⟩ | ⟨h2, h3, h4, h5⟩
  · rw [h2, h3] at h1 ⊢; exact h1
  · obtain ⟨e, side, Ea⟩ := ea h2
    obtain ⟨e', side', Eb⟩ := eb h3
    have l1 := Ea.last
    have l2 := Eb.last
    generalize readMosaicPiece x P (mosaicRequests h) m (n a).1 (n a).2 = p at *
    generalize readMosaicPiece x P (mosaicRequests h) m (n b).1 (n b).2 = q at *
    have key : (n a).2.address = (n b).2.address → p.last ≤ q.first ∨ q.last ≤ p.first ∨
        (p.outerStop ≤ q.outerStart ∨ q.outerStop ≤ p.outerStart) := by
      clear Ea Eb ea eb Sa Sb
      generalize (n a).2 = r at *
      generalize (n b).2 = r' at *
      cases r <;> simp [MosaicRequest.isChunk] at c1 <;> cases r' <;> simp [MosaicRequest.isChunk] at c2 <;>
        first
          | exact absurd ⟨_, _, rfl⟩ h2
          | exact absurd ⟨_, _, rfl⟩ h3
          | (intro h6; rcases h1 h6 with h7 | h7 | h7
             · exact .inl h7
             · exact .inr (.inl h7)
             · exact .inr (.inr h7.2.2.2))
    rcases key h4 with h6 | h6 | h6
    · omega
    · omega
    · exact h6

theorem ends (hn : Chunks h n) (H : finiteMosaicAdmissible x P h m) (a) :
    ((cuts (n a).2).1 = .start ∨ (markOf (cuts (n a).2).1).isSome) ∧ ((cuts (n a).2).2 = .stop ∨ (markOf (cuts (n a).2).2).isSome) := by
  have S := slice_at hn H a
  constructor
  · rcases S.plain.1.cases with h1 | h1 | ⟨lo, hi, k, h1⟩
    · exact .inl h1
    · have h2 := S.lt.trans_le S.le
      rw [h1, cutAt_stop] at h2; omega
    · exact .inr (by rw [h1]; rfl)
  · rcases S.plain.2.cases with h1 | h1 | ⟨lo, hi, k, h1⟩
    · have h2 := S.lt
      rw [h1] at h2; simp [cutAt, mosaicTime] at h2
    · exact .inl h1
    · exact .inr (by rw [h1]; rfl)

/-- The whole rings of a relation; they depend on the code only. -/
def stops (n : Fin (mosaicSchema (mosaicRequests h)).chunks → ℕ × MosaicRequest) (γ : IntVec (mosaicSchema (mosaicRequests h)).chunks) :
    Finset (Fin (mosaicSchema (mosaicRequests h)).chunks) := Finset.univ.filter fun a => γ a ≠ 0 ∧ (cuts (n a).2).2 = .stop

theorem stops_nonempty (hn : Chunks h n) (H : finiteMosaicAdmissible x P h m) (h0 : ∀ k, coef n γ k = 0) (hγ : γ ≠ 0) : (stops n γ).Nonempty := by
  obtain ⟨a, h1, h2⟩ := exists_stop (g := γ) (T := fun a => (cuts (n a).2).1) (U := fun a => (cuts (n a).2).2) h0 hγ (fun a => (ends hn H a).2)
    (fun a => place n x P m a (cuts (n a).2).1) (fun a => place n x P m a (cuts (n a).2).2) (fun a => (slice_at hn H a).lt) (OneRing n x P m)
    (fun a => by unfold OneRing; tauto)
    (fun a b c h1 h2 => by
      rcases h1 with ⟨h1, h3⟩ | ⟨h1, h3, h4, h5⟩ <;> rcases h2 with ⟨h2, h6⟩ | ⟨h2, h6, h7, h8⟩
      · exact .inl ⟨h3, h6⟩
      · exact absurd h1 h2
      · exact absurd h2 h1
      · exact .inr ⟨h3, h6, h4.symm.trans h7, h5.symm.trans h8⟩)
    (fun a b hab hR => apart hn H hab hR)
    (fun a b k h1 h2 => same_mark hn H (.inr rfl) (.inr rfl) h1 h2)
    (fun a b k h1 h2 => same_mark hn H (.inr rfl) (.inl rfl) h1 h2)
  exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩⟩

/-- Only whole rings are left. -/
theorem comb_whole (hn : Chunks h n) (H : finiteMosaicAdmissible x P h m) (h0 : ∀ k, coef n γ k = 0) :
    comb n γ x P m = ∑ a ∈ stops n γ, γ a * reading x P m (n a).1 (n a).2 .stop := by
  let w : ℕ → ℤ := fun k => if E : ∃ q : Fin (mosaicSchema (mosaicRequests h)).chunks × MosaicTime,
      (q.2 = (cuts (n q.1).2).1 ∨ q.2 = (cuts (n q.1).2).2) ∧ markOf q.2 = some k then
    reading x P m (n E.choose.1).1 (n E.choose.1).2 E.choose.2 else 0
  have hw : ∀ a t k, (t = (cuts (n a).2).1 ∨ t = (cuts (n a).2).2) → markOf t = some k → reading x P m (n a).1 (n a).2 t = w k := by
    intro a t k h1 h2
    have E : ∃ q : Fin (mosaicSchema (mosaicRequests h)).chunks × MosaicTime,
      (q.2 = (cuts (n q.1).2).1 ∨ q.2 = (cuts (n q.1).2).2) ∧ markOf q.2 = some k := ⟨(a, t), h1, h2⟩
    simp only [w, dite_eq_left E]
    obtain ⟨h3, h4⟩ := E.choose_spec
    obtain ⟨lo, hi, e1, m1⟩ := mem_times h1 h2
    obtain ⟨lo', hi', e2, m2⟩ := mem_times h3 h4
    rw [e1, e2]
    exact mark_reading H.1.2.2 (hn.get a) (hn.get _) (hn.chunk a) (hn.chunk _) m1 m2 x P
  unfold comb
  rw [sum_whole (g := γ) (T := fun a => (cuts (n a).2).1) (U := fun a => (cuts (n a).2).2) (W := fun a t => reading x P m (n a).1 (n a).2 t)
    h0 (fun a => (ends hn H a).1) (fun a => (ends hn H a).2) (fun a => reading_start _ _ _ _ _) w (fun a k h1 => hw a _ k (.inl rfl) h1)
    (fun a k h1 => hw a _ k (.inr rfl) h1)]
  unfold stops
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h1 : (cuts (n a).2).2 = .stop <;> by_cases h2 : γ a = 0 <;> simp [h1, h2]

end
end CriticalFK.P1335
