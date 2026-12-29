import CriticalFK.P2022Chart

/-! P2022: every filling of a word of L₀ occurs, and the sum over the hidden data of one key and one choice of sides lies between two sums over words. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P2022
open I01 P1402 P1925
open P1302 (callers readsTarget)
open P1751 (rimLen recorded hiddenMass Hidden)
open P1893 (Generic Draft Loose ListsOk SameKind codeAt keyOf)
open H22 (pool layout TakenBy hiddenOf)

variable {c : FiniteChartCode} {D : Data c} {e : S12.Address → ℕ → ℝ} {d P : ℝ} {m m' : MosaicMarks} {x y : PalmSample}

theorem slotAt_of {b a : S12.Address} {v : ℕ} (h : May x b a v) : ∃ d, mosaicCaller x b = some d ∧ d.originalRim[v]? = some (slotAt x b v) := by
  obtain ⟨d, e, t, h1, -, h3, -⟩ := h
  refine ⟨d, h1, ?_⟩
  simp [slotAt, h1, h3]

namespace Sees

theorem filling_fit (h : Sees D e d P m x) {l : D.Birth → List ℕ} (hw : D.word e d P l ∈ D.L₀) (b : D.Birth) :
    Fit (D.pat b.1 (D.val x b)) (ins (D.pat b.1 (D.val x b)) (l b)) := by
  refine ins_fit _ _ fun i v hv => ?_
  obtain ⟨⟨a, ha, hb, rfl⟩, -⟩ := D.pat_get.1 hv
  have h1 := (hw.2.1 a ha).1
  have e1 : D.birth a (reads_caller ha) = b := Subtype.ext hb
  rw [e1, (h.read l b).1] at h1
  exact h1

/-- **THE FILLINGS.** -/
theorem filling (h : Sees D e d P m x) (hrel : P1893.Relist) (hmass : P1893.Mass) (hc : c.Separable) (hP : 1 < P) (hd : 0 ≤ d)
    (he : ∀ b ∈ callers c, ∀ i < D.n b, e b i < e b (i + 1)) {l : D.Birth → List ℕ} (hl : ∀ b, ∀ v ∈ l b, v < rimLen x b)
    (hw : D.word e d P l ∈ D.L₀) : (layout c P m x, (callers c).map (D.lists x l)) ∈ hiddenOf c P m (keyOf c P m x) := by
  choose r r1 r2 r3 r4 using h.own
  have hv : ∀ (b : D.Birth) i, D.val x b i = (r b)[i]? := fun b i => by simp [Data.val, r1 b]
  have hF := h.filling_fit hw
  have hR := h.read l
  set w := D.word e d P l with hwdef
  set q : D.Birth → List ℕ := fun b => ins (D.pat b.1 (D.val x b)) (l b) with hq
  obtain ⟨w1, w2, w3, ζ, w4, w5⟩ := hw
  have lt : ∀ (b : D.Birth) (i v : ℕ), (q b)[i]? = some v → v < rimLen x b := by
    intro b i v h1
    rcases (hR b).2 i v h1 with ⟨⟨-, h2⟩, -⟩ | ⟨h2, -⟩
    · rw [hv] at h2; exact r2 b v (List.mem_of_getElem? h2)
    · exact hl b v h2
  -- a slot which a may take: at a recorded place, or its letter is a cell of a
  have back : ∀ (b : D.Birth) a, a ∈ callers c → D.B a = b → ∀ (i v : ℕ), (q b)[i]? = some v → May x b a v →
      (i ∈ D.Rec b ∧ (r b)[i]? = some v) ∨ ∃ o, (D.full w b)[i]? = some o ∧ D.Hit a o := by
    intro b a ha hb i v h1 h2
    rcases (hR b).2 i v h1 with ⟨⟨h3, h4⟩, -⟩ | ⟨h3, h4⟩
    · exact .inl ⟨h3, by rw [← hv]; exact h4⟩
    · right
      have h5 := (h.hit hd he ha (v := v) (by rw [hb]; exact lt b i v h1)).2 (by rw [hb]; exact h2)
      rw [hb] at h5
      rcases h5 with h5 | h5
      · exact (w1 b (List.mem_map.2 ⟨v, h3, h5⟩)).elim
      · exact ⟨_, h4, h5⟩
  have readers : ∀ (b : D.Birth) a, readsTarget c a → D.B a = b → TakenBy x b a (q b) (D.f a) ∧ (q b)[D.f a]? = (r b)[D.f a]? := by
    intro b a ha hb
    obtain ⟨⟨v, h1, h2⟩, h3⟩ := takenBy_iff.1 (r3 b a ha hb)
    have h4 : (q b)[D.f a]? = some v := hF b _ v (D.pat_get.2 ⟨⟨a, ha, hb, rfl⟩, by rw [hv]; exact h1⟩)
    refine ⟨takenBy_iff.2 ⟨⟨v, h4, h2⟩, fun i' hi' v' h5 h6 => ?_⟩, h4.trans h1.symm⟩
    rcases back b a (reads_caller ha) hb i' v' h5 h6 with ⟨-, h7⟩ | ⟨o, h7, h8⟩
    · exact h3 i' hi' v' h7 h6
    · have e1 : D.birth a (reads_caller ha) = b := Subtype.ext hb
      have := (w2 a ha).2 i' hi' o
      rw [e1] at this
      exact this h7 h8
  have looses : ∀ (b : D.Birth) a, D.Lo a → D.B a = b → ∀ i z, D.Takes a (D.full w b) i z → ∃ v, (q b)[i]? = some v ∧ TakenBy x b a (q b) i ∧
      InCell (D.n b) (e b) P d v z := by
    intro b a ha hb i z hz
    have hlt : i < (q b).length := by rw [← (hR b).1]; exact (List.getElem?_eq_some_iff.1 hz.1).1
    obtain ⟨v, h1⟩ : ∃ v, (q b)[i]? = some v := ⟨_, List.getElem?_eq_getElem hlt⟩
    have h2 : letter D.q (D.n b) (e b) P d v = some z := by
      rcases (hR b).2 i v h1 with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [hz.1] at h2
      · cases h2
      · exact (Option.some.inj h2).symm
    have h3 : May x b a v := by
      have := (h.hit hd he ha.1 (v := v) (by rw [hb]; exact lt b i v h1)).1 (by rw [hb, h2]; exact hz.2.1)
      rwa [hb] at this
    refine ⟨v, h1, takenBy_iff.2 ⟨⟨v, h1, h3⟩, fun i' hi' v' h5 h6 => ?_⟩, (letter_some (he b b.2.1) hd).1 h2⟩
    rcases back b a ha.1 hb i' v' h5 h6 with ⟨⟨a', h7, h8, rfl⟩, h9⟩ | ⟨o, h7, h8⟩
    · have hab : poolBirth x a = b := (h.birth a ha.1).trans hb
      have := h.targets.apart a' a h7 (h.loose.2 ha) (by rw [hab, h.birth a' (reads_caller h7)]; exact h8) _ (by rw [hab]; exact r1 b) v' h9
      rw [hab] at this
      exact this h6
    · exact hz.2.2 i' hi' o h7 h8
  have key : ∀ a (ha : D.Lo a), ∃ i v, (q (D.birth a ha.1))[i]? = some v ∧ TakenBy x (D.B a) a (q (D.birth a ha.1)) i ∧ v < rimLen x (D.B a) ∧
      ζ a ∈ D.E a ∧ InCell (D.n (D.B a)) (e (D.B a)) P d v (ζ a) := by
    intro a ha
    obtain ⟨i, z, h1, h2⟩ := w4 a ha
    obtain ⟨v, h3, h4, h5⟩ := looses (D.birth a ha.1) a ha rfl i z h1
    obtain ⟨z', e1, -, h6⟩ := h1.2.1
    cases e1
    exact ⟨i, v, h3, h4, lt _ i v h3, h2 ▸ h6, h2 ▸ h5⟩
  choose! i τ k1 using key
  have lists_eq : ∀ b (hb : b ∈ callers c ∧ D.B b = b), D.lists x l b = some (rimLen x b, q ⟨b, hb⟩) := fun b hb => dite_eq_left hb
  have hok : ListsOk c x (D.lists x l) := by
    intro b hb
    rw [h.birth b hb]
    refine ⟨fun h1 => dite_eq_right fun h2 => h1 h2.2, fun h1 => ⟨q ⟨b, hb, h1⟩, lists_eq b ⟨hb, h1⟩, fun v hv => ?_, fun a ha hab hs => ?_, fun hne => ?_⟩⟩
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hv
      exact lt _ i v hi
    · rw [h.birth a ha] at hab
      by_cases hr : readsTarget c a
      · obtain ⟨h2, h3⟩ := readers ⟨b, hb, h1⟩ a hr hab
        refine ⟨_, h2, fun _ => ⟨h.targets.index a hr, fun q' hq' => ?_⟩⟩
        rw [r1 ⟨b, hb, h1⟩] at hq'
        cases hq'; exact h3
      · have hlo : D.Lo a := ⟨ha, fun h2 => hs.elim hr fun h3 => h3 (h2.symm.trans hab), hr⟩
        subst hab
        exact ⟨_, (k1 a hlo).2.1, fun h2 => (hr h2).elim⟩
    · have hne' : D.full w ⟨b, hb, h1⟩ ≠ [] := fun h2 => hne (List.length_eq_zero_iff.1 (by rw [← (hR _).1, h2]; rfl))
      obtain ⟨a, ha, hab, h2⟩ := w3 _ hne'
      refine ⟨a, ha, (h.birth a ha).trans hab, ?_⟩
      rw [(hR _).1] at h2
      rcases h2 with ⟨h2, h3⟩ | ⟨h2, i, z, h3, h4⟩
      · refine ⟨.inl h2, ?_⟩
        have := (readers ⟨b, hb, h1⟩ a h2 hab).1
        have e1 : (q ⟨b, hb, h1⟩).length - 1 = D.f a := by
          change _ = (q ⟨b, hb, h1⟩).length at h3
          omega
        rw [e1]; exact this
      · refine ⟨.inr fun h5 => h2.2.1 (by rw [hab]; exact h5.symm), ?_⟩
        obtain ⟨v, -, h5, -⟩ := looses ⟨b, hb, h1⟩ a h2 hab i z h4
        have e1 : (q ⟨b, hb, h1⟩).length - 1 = i := by
          change _ = (q ⟨b, hb, h1⟩).length at h3
          omega
        rw [e1]; exact h5
  obtain ⟨u, u1, u2, -, u3⟩ := hrel c hc P hP m x h.draft (D.lists x l) hok (fun a => slotAt x (poolBirth x a) (τ a)) (by
    intro a ha q' hq'
    have ha := h.loose.1 ha
    rw [h.birth a ha.1, lists_eq _ (D.hB a ha.1)] at hq'
    rw [h.birth a ha.1]
    cases hq'
    obtain ⟨h1, h2, -⟩ := k1 a ha
    obtain ⟨⟨v, h3, h4⟩, -⟩ := takenBy_iff.1 h2
    have e1 : v = τ a := Option.some.inj (h3.symm.trans h1)
    subst e1
    obtain ⟨d, h5, h6⟩ := slotAt_of h4
    exact ⟨_, _, d, h2, h1, h5, h6⟩)
  have hcode : codeAt c P m (P1302.setTape x u) = c := u3.trans ((h.good τ ζ fun a ha => (k1 a ha).2.2).2 w5)
  exact ⟨_, P1893.live_of hmass hc hP u1.draft hcode, u1.key, Prod.ext u1.layout u2⟩

end Sees
end CriticalFK.P2022
