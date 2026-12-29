import CriticalFK.P2022Data

/-! P2022: one chart. The own lists of a chart which follows the data have words in L₀ ∪ L₁, and every filling of a word of L₀ occurs. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P2022
open I01 P1402 P1925
open P1302 (callers readsTarget)
open P1751 (rimLen recorded hiddenMass)
open P1893 (Generic Draft Loose ListsOk SameKind codeAt keyOf)
open H22 (pool layout TakenBy hiddenOf)

variable {c : FiniteChartCode} {D : Data c} {e : S12.Address → ℕ → ℝ} {d P : ℝ} {m m' : MosaicMarks} {x y : PalmSample}

theorem taken_unique {b a : S12.Address} {l : List ℕ} {i i' : ℕ} (h : TakenBy x b a l i) (h' : TakenBy x b a l i') : i = i' := by
  rw [takenBy_iff] at h h'
  obtain ⟨⟨v, h1, h2⟩, h3⟩ := h
  obtain ⟨⟨v', h1', h2'⟩, h3'⟩ := h'
  rcases lt_trichotomy i i' with h | h | h
  · exact (h3' i h v h1 h2).elim
  · exact h
  · exact (h3 i' h v' h1' h2').elim

namespace Data
/-- Values of the recorded entries in the chart x. -/
def val (_D : Data c) (x : PalmSample) (b : S12.Address) (i : ℕ) : Option ℕ := (pool c x b).bind fun q => q.2[i]?

/-- The lists with the free entries l. -/
def lists (x : PalmSample) (l : D.Birth → List ℕ) (b : S12.Address) : Option (ℕ × List ℕ) :=
  if h : b ∈ callers c ∧ D.B b = b then some (rimLen x b, ins (D.pat b (D.val x b)) (l ⟨b, h⟩)) else none

def word (D : Data c) (e : S12.Address → ℕ → ℝ) (d P : ℝ) (l : D.Birth → List ℕ) (b : D.Birth) : List (Option (Fin D.q)) :=
  (l b).map (letter D.q (D.n b) (e b) P d)
end Data

namespace Sees

theorem loose (h : Sees D e d P m x) {a : S12.Address} : Loose c x a ↔ D.Lo a := by
  unfold Loose Data.Lo
  constructor <;> rintro ⟨h1, h2⟩
  · rw [h.birth a h1] at h2; exact ⟨h1, h2⟩
  · rw [← h.birth a h1] at h2; exact ⟨h1, h2⟩

/-- The own list of a birth. -/
theorem own (h : Sees D e d P m x) (b : D.Birth) : ∃ q, pool c x b = some (rimLen x b, q) ∧ (∀ v ∈ q, v < rimLen x b) ∧
    (∀ a, readsTarget c a → D.B a = b → TakenBy x b a q (D.f a)) ∧
    (q ≠ [] → ∃ a ∈ callers c, D.B a = b ∧ (readsTarget c a ∨ D.Lo a) ∧ TakenBy x b a q (q.length - 1)) := by
  obtain ⟨q, h1, h2, h3, h4⟩ := (h.targets.own b.1 b.2.1).2 ((h.birth _ b.2.1).trans b.2.2)
  refine ⟨q, h1, h2, fun a ha hb => ?_, fun hq => ?_⟩
  · obtain ⟨i, h5, h6⟩ := h3 a (reads_caller ha) ((h.birth _ (reads_caller ha)).trans hb) (.inl ha)
    have h7 := (h.targets.index a ha).symm.trans (h6 ha).1
    rw [Option.some.inj h7]; exact h5
  · obtain ⟨a, h5, h6, h7, h8⟩ := h4 hq
    rw [h.birth a h5] at h6
    refine ⟨a, h5, h6, ?_, h8⟩
    by_cases hr : readsTarget c a
    · exact .inl hr
    · exact .inr ⟨h5, fun h9 => h7.elim hr fun h => h (h9.symm.trans h6), hr⟩

theorem val_some (h : Sees D e d P m x) (b : D.Birth) : ∀ i ∈ D.Rec b, (D.val x b i).isSome := by
  rintro i ⟨a, ha, hb, rfl⟩
  obtain ⟨q, h1, -, h3, -⟩ := h.own b
  obtain ⟨⟨v, hv, -⟩, -⟩ := h3 a ha hb
  simp [Data.val, h1, hv]

theorem pat_word (h : Sees D e d P m x) (b : D.Birth) : (D.pat b (D.val x b)).map (Option.map fun _ => (none : Option (Fin D.q))) = D.pat b fun _ => some none :=
  D.pat_map none (h.val_some b)

/-- Entries of a list and letters of its word. -/
theorem read (h : Sees D e d P m x) (l : D.Birth → List ℕ) (b : D.Birth) :
    (D.full (D.word e d P l) b).length = (ins (D.pat b (D.val x b)) (l b)).length ∧
    ∀ i v, (ins (D.pat b (D.val x b)) (l b))[i]? = some v →
      ((i ∈ D.Rec b ∧ D.val x b i = some v) ∧ (D.full (D.word e d P l) b)[i]? = some none) ∨
        (v ∈ l b ∧ (D.full (D.word e d P l) b)[i]? = some (letter D.q (D.n b) (e b) P d v)) := by
  have := ins_word (letter D.q (D.n b) (e b) P d) none (D.pat b (D.val x b)) (l b)
  rw [h.pat_word b] at this
  exact ⟨this.1, fun i v hv => (this.2 i v hv).imp (fun h => ⟨D.pat_get.1 h.1, h.2⟩) fun h => h.2⟩

/-- A letter which a may take belongs to a slot which a may take, and conversely unless the letter is `none`. -/
theorem hit (h : Sees D e d P m x) (hd : 0 ≤ d) (he : ∀ b ∈ callers c, ∀ i < D.n b, e b i < e b (i + 1)) {a : S12.Address} (ha : a ∈ callers c) {v : ℕ}
    (hv : v < rimLen x (D.B a)) :
    (D.Hit a (letter D.q (D.n (D.B a)) (e (D.B a)) P d v) → May x (D.B a) a v) ∧
      (May x (D.B a) a v → letter D.q (D.n (D.B a)) (e (D.B a)) P d v = none ∨ D.Hit a (letter D.q (D.n (D.B a)) (e (D.B a)) P d v)) := by
  have he := he _ (D.hB a ha).1
  constructor
  · rintro ⟨z, h1, h2, h3⟩
    exact (h.may a ha v hv z ((letter_some he hd).1 h1)).2 h3
  · intro h1
    cases hz : letter D.q (D.n (D.B a)) (e (D.B a)) P d v with
    | none => exact .inl rfl
    | some z =>
      have h2 := (letter_some he hd).1 hz
      exact .inr ⟨z, rfl, h2.1, (h.may a ha v hv z h2).1 h1⟩

/-- **THE OWN LISTS.** y is a chart with the key of x and the same rims. -/
theorem own_word (h : Sees D e d P m x) (hy : Sees D e d P m' y) (hd : 0 ≤ d) (he : ∀ b ∈ callers c, ∀ i < D.n b, e b i < e b (i + 1))
    (hk : keyOf c P m' y = keyOf c P m x) (hr : ∀ b ∈ callers c, rimLen y b = rimLen x b) :
    ∃ l : D.Birth → List ℕ, (∀ b, ∀ v ∈ l b, v < rimLen x b) ∧ D.word e d P l ∈ D.L₀ ∪ D.L₁ ∧
      (callers c).map (pool c y) = (callers c).map (D.lists x l) ∧ ∀ b : D.Birth, Fit (D.pat b.1 (D.val x b)) (ins (D.pat b.1 (D.val x b)) (l b)) := by
  choose q q1 q2 q3 q4 using hy.own
  choose r r1 r2 r3 r4 using h.own
  have hfit : ∀ b : D.Birth, Fit (D.pat b.1 (D.val x b)) (q b) := by
    intro b i v hv
    obtain ⟨⟨a, ha, hb, rfl⟩, h2⟩ := D.pat_get.1 hv
    have := h.targets.same m' y hy.draft hy.code hk a ha (rimLen x b, r b) (rimLen y b, q b)
      (by rw [h.birth a (reads_caller ha), hb]; exact r1 b) (by rw [hy.birth a (reads_caller ha), hb]; exact q1 b)
    rw [this]
    simpa [Data.val, r1 b] using h2
  let l : D.Birth → List ℕ := fun b => del (D.pat b.1 (D.val x b)) (q b)
  have hl : ∀ b : D.Birth, ins (D.pat b.1 (D.val x b)) (l b) = q b := fun b => ins_del _ _ (hfit b)
  have hR := h.read l
  simp only [hl] at hR
  set w := D.word e d P l with hw
  have lt : ∀ (b : D.Birth) i v, (q b)[i]? = some v → v < rimLen y b := fun b i v hv => q2 b v (List.mem_of_getElem? hv)
  -- the letters before the entry which a takes
  have before : ∀ (b : D.Birth) a, a ∈ callers c → D.B a = b → ∀ i, TakenBy y b a (q b) i → ∀ i' < i, ∀ o, (D.full w b)[i']? = some o → ¬ D.Hit a o := by
    intro b a ha hb i hi i' hi' o ho hh
    have hlt : i' < (q b).length := by rw [← (hR b).1]; exact (List.getElem?_eq_some_iff.1 ho).1
    obtain ⟨v, hv⟩ : ∃ v, (q b)[i']? = some v := ⟨_, List.getElem?_eq_getElem hlt⟩
    refine (takenBy_iff.1 hi).2 i' hi' v hv ?_
    rcases (hR b).2 i' v hv with ⟨-, h2⟩ | ⟨-, h2⟩
    · obtain ⟨z, rfl, -⟩ := hh
      rw [ho] at h2; cases h2
    · rw [ho] at h2
      rw [Option.some.inj h2, ← hb] at hh
      have := (hy.hit hd he ha (v := v) (by rw [hb]; exact lt b i' v hv)).1 hh
      rwa [hb] at this
  have pos : ∀ (b : D.Birth), D.full w b ≠ [] → q b ≠ [] := fun b h1 h2 => h1 (List.length_eq_zero_iff.1 (by rw [(hR b).1, h2]; rfl))
  refine ⟨l, fun b v hv => ?_, ?_, ?_, fun b => by rw [hl]; exact hfit b⟩
  · rw [← hr b b.2.1]; exact q2 b v (del_mem _ _ _ hv)
  · by_cases hn : ∃ b, none ∈ w b
    · right
      refine ⟨fun b => ?_, hn⟩
      by_cases h0 : D.full w b = []
      · left
        have := D.full_length w b
        rw [h0] at this
        exact this.trans (Nat.zero_le _)
      · obtain ⟨a, ha, hb, h1, h2⟩ := q4 b (pos b h0)
        have hq0 := List.length_pos_iff.2 (pos b h0)
        refine D.late_at hb ?_
        rcases h1 with h1 | h1
        · left
          have := taken_unique h2 (q3 b a h1 hb)
          refine ⟨h1, ?_⟩
          rw [(hR b).1]; omega
        · right
          obtain ⟨i, h3, h4⟩ := h.cells a h1
          refine ⟨h1, ⟨⟨i, h3.trans_le (D.hn _ (D.hB a ha).1)⟩, _, rfl, h3, h4⟩, fun i' hi' => before b a ha hb _ h2 i' ?_⟩
          rw [(hR b).1] at hi'; omega
    · left
      push Not at hn
      obtain ⟨τ, t1, t2, t3⟩ := hy.targets.code
      -- the entry which a loose caller takes
      have takes : ∀ a (ha : D.Lo a), ∃ i z v, TakenBy y (D.B a) a (q (D.birth a ha.1)) i ∧ D.Takes a (D.full w (D.birth a ha.1)) i z ∧
          τ a = v ∧ v < rimLen y (D.B a) ∧ InCell (D.n (D.B a)) (e (D.B a)) P d v z := by
        intro a ha
        have hb := hy.birth a ha.1
        have hqb : pool c y (poolBirth y a) = some (rimLen y (D.B a), q (D.birth a ha.1)) := by rw [hb]; exact q1 (D.birth a ha.1)
        obtain ⟨i, h1, h2⟩ := t3 a (hy.loose.2 ha) _ hqb
        rw [hb] at h1
        dsimp only at h1 h2
        have hv := lt (D.birth a ha.1) i _ h2
        have hmay : May y (D.B a) a (τ a) := by
          obtain ⟨⟨v, h3, h4⟩, -⟩ := takenBy_iff.1 h1
          rw [h2] at h3; cases h3; exact h4
        rcases (hR (D.birth a ha.1)).2 i _ h2 with ⟨⟨⟨a', h3, h4, rfl⟩, -⟩, -⟩ | ⟨h3, h4⟩
        · have := hy.targets.apart a' a h3 (hy.loose.2 ha) (by rw [hb, hy.birth a' (reads_caller h3)]; exact h4) _ hqb _ h2
          rw [hb] at this
          exact (this hmay).elim
        · rcases (hy.hit hd he ha.1 hv).2 hmay with h5 | h5
          · exact (hn (D.birth a ha.1) (List.mem_map.2 ⟨_, h3, h5⟩)).elim
          · obtain ⟨z, h6, h7⟩ := id h5
            refine ⟨i, z, _, h1, ⟨?_, ⟨z, rfl, h7⟩, before _ a ha.1 rfl i h1⟩, rfl, hv, (letter_some (he _ (D.hB a ha.1).1) hd).1 h6⟩
            rw [h4]; exact congrArg some h6
      refine ⟨fun b => hn b, fun a ha => ⟨?_, ?_⟩, fun b h0 => ?_, ?_⟩
      · obtain ⟨⟨v, h1, -⟩, -⟩ := q3 (D.birth a (reads_caller ha)) a ha rfl
        rw [(hR _).1]
        exact (List.getElem?_eq_some_iff.1 h1).1
      · exact before _ a (reads_caller ha) rfl _ (q3 (D.birth a (reads_caller ha)) a ha rfl)
      · obtain ⟨a, ha, hb, h1, h2⟩ := q4 b (pos b h0)
        have hq0 := List.length_pos_iff.2 (pos b h0)
        refine ⟨a, ha, hb, ?_⟩
        rw [(hR b).1]
        rcases h1 with h1 | h1
        · exact .inl ⟨h1, by have := taken_unique h2 (q3 b a h1 hb); omega⟩
        · obtain ⟨i, z, v, h3, h4, -⟩ := takes a h1
          have e1 : D.birth a h1.1 = b := Subtype.ext hb
          rw [e1] at h3 h4
          rw [hb] at h3
          exact .inr ⟨h1, i, z, by have := taken_unique h2 h3; omega, h4⟩
      · choose! i z v h3 using takes
        refine ⟨fun a => if ha : D.Lo a then (z a ha).val else 0, fun a ha => ⟨i a, z a ha, (h3 a ha).2.1, dite_eq_left ha⟩, ?_⟩
        refine (hy.good τ _ fun a ha => ?_).1 t2
        obtain ⟨-, h4, h5, h6, h7⟩ := h3 a ha
        rw [dite_eq_left ha, h5]
        obtain ⟨-, ⟨z', e1, -, h8⟩, -⟩ := h4
        rw [Option.some.inj e1]
        exact ⟨h6, h8, Option.some.inj e1 ▸ h7⟩
  · refine List.map_congr_left fun b hb => ?_
    unfold Data.lists
    split_ifs with h1
    · rw [q1 ⟨b, h1⟩, hl ⟨b, h1⟩, hr b hb]
    · exact (hy.targets.own b hb).1 fun h2 => h1 ⟨hb, (hy.birth b hb).symm.trans h2⟩

end Sees
end CriticalFK.P2022
