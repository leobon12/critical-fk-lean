import CriticalFK.P2017Pair

/-! P2017. Interfaces on which neighbours stay neighbours: lists of slots (`Nice`), the interval on a side and the arc of a rim; interfaces which
miss neighbours far from all readings (`Miss`), for the inputs of the jumps. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2017
open I01 S08 P965 P873 P1514 P1649 P1989
open P1893 (Seen LooseSharp Loose)
open P1302 (callers readsTarget)
open P1925 (Step)

variable (c : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample)

/-- The slots t, t' are neighbours in the list, or both missing. -/
def Next (I : List ℕ) (t t' : ℕ) : Prop := (t ∉ I ∧ t' ∉ I) ∨ ∃ k, (I[k]? = some t ∧ I[k + 1]? = some t') ∨ (I[k]? = some t' ∧ I[k + 1]? = some t)

/-- Neighbours stay neighbours. -/
def Nice (I : ℕ → List ℕ) : Prop := ∀ v v', Pairs c Q M X v v' → ∀ᶠ j in atTop, Next (I j) (v j) (v' j)

/-- Neighbours are missing. -/
def Miss (I : ℕ → List ℕ) : Prop := ∀ v v', Pairs c Q M X v v' → ∀ᶠ j in atTop, v j ∉ I j ∧ v' j ∉ I j

variable {c Q M X} {n : S12.Address} {t u : MosaicTime} {v v' : ℕ → ℕ}

theorem Nice.congr {I J : ℕ → List ℕ} (H : Nice c Q M X I) (e : ∀ᶠ j in atTop, J j = I j) : Nice c Q M X J :=
  fun v v' h => ((H v v' h).and e).mono fun j h => by rw [h.2]; exact h.1
theorem Miss.congr {I J : ℕ → List ℕ} (H : Miss c Q M X I) (e : ∀ᶠ j in atTop, J j = I j) : Miss c Q M X J :=
  fun v v' h => ((H v v' h).and e).mono fun j h => by rw [h.2]; exact h.1
theorem Miss.nil : Miss c Q M X fun _ => [] := fun _ _ _ => .of_forall fun _ => by simp
theorem Nice.nil : Nice c Q M X fun _ => [] := fun _ _ _ => .of_forall fun _ => .inl (by simp)

theorem next_reverse {I : List ℕ} {a b : ℕ} (h : Next I a b) : Next I.reverse a b := by
  rcases h with h | ⟨k, h⟩
  · exact .inl (by simpa using h)
  have hk : k + 1 < I.length := by rcases h with h | h <;> exact (List.getElem?_eq_some_iff.1 h.2).1
  have e1 : I.reverse[I.length - 2 - k]? = I[k + 1]? := by rw [List.getElem?_reverse (by omega)]; congr 1; omega
  have e2 : I.reverse[I.length - 2 - k + 1]? = I[k]? := by rw [List.getElem?_reverse (by omega)]; congr 1; omega
  refine .inr ⟨I.length - 2 - k, ?_⟩
  rw [e1, e2]
  exact h.elim (fun h => .inr ⟨h.2, h.1⟩) fun h => .inl ⟨h.2, h.1⟩

theorem Nice.reverse {I : ℕ → List ℕ} (H : Nice c Q M X I) : Nice c Q M X fun j => (I j).reverse :=
  fun v v' h => (H v v' h).mono fun _ h => next_reverse h

/-- Two neighbouring places which are in the interval at the same time. -/
theorem reads_next {I : List ℕ} {A B : ℤ} {R : ℤ → ℕ → Prop} (H : Reads I A B R) {y y' : ℤ} {w w' : ℕ} (h : R y w) (h' : R y' w')
    (u1 : ∀ z, A ≤ z → z < B → R z w → z = y) (u2 : ∀ z, A ≤ z → z < B → R z w' → z = y') (ad : y' = y + 1 ∨ y = y' + 1)
    (hs : A ≤ y ∧ y < B ↔ A ≤ y' ∧ y' < B) : Next I w w' := by
  have get : ∀ {z x}, A ≤ z → z < B → R z x → I[(z - A).toNat]? = some x := fun {z x} h1 h2 h3 => by
    have hl : (z - A).toNat < I.length := by rw [H.1]; omega
    have := (H.2 _ _ (List.getElem?_eq_getElem hl) x).1 (by rwa [show A + ((z - A).toNat : ℤ) = z by omega])
    rw [List.getElem?_eq_getElem hl, this]
  have mem : ∀ {x}, x ∈ I → ∃ z, A ≤ z ∧ z < B ∧ R z x := fun {x} hx => by
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hx
    have hl := (List.getElem?_eq_some_iff.1 hk).1
    rw [H.1] at hl
    exact ⟨A + k, by omega, by omega, (H.2 k x hk x).2 rfl⟩
  by_cases hy : A ≤ y ∧ y < B
  · have hy' := hs.1 hy
    have g := get hy.1 hy.2 h
    have g' := get hy'.1 hy'.2 h'
    rcases ad with e | e
    · exact .inr ⟨(y - A).toNat, .inl ⟨g, by rw [show (y - A).toNat + 1 = (y' - A).toNat by omega]; exact g'⟩⟩
    · exact .inr ⟨(y' - A).toNat, .inr ⟨g', by rw [show (y' - A).toNat + 1 = (y - A).toNat by omega]; exact g⟩⟩
  · refine .inl ⟨fun hm => ?_, fun hm => ?_⟩
    · obtain ⟨z, h1, h2, h3⟩ := mem hm
      exact hy (by rw [← u1 z h1 h2 h3]; exact ⟨h1, h2⟩)
    · obtain ⟨z, h1, h2, h3⟩ := mem hm
      exact hy (hs.2 (by rw [← u2 z h1 h2 h3]; exact ⟨h1, h2⟩))

theorem reads_mem {I : List ℕ} {A B : ℤ} {R : ℤ → ℕ → Prop} (H : Reads I A B R) {w : ℕ} (h : w ∈ I) : ∃ z, R z w := by
  obtain ⟨k, hk⟩ := List.getElem?_of_mem h
  exact ⟨_, (H.2 k w hk w).2 rfl⟩

theorem dep_bd {x : PalmSample} (H : Alive x n) {l : ℕ} {s : F14.Side} {y : ℤ} {w : ℕ} (h : Dep x n l s y w) : Bd x n l w := by
  rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨g, -, h⟩
  exacts [h.bd H, h.bd H, h.bd H]

theorem dep_uniq {x : PalmSample} (H : Alive x n) {l : ℕ} {s : F14.Side} {y : ℤ} {σ : F14.Side} {g w : ℕ} (h : On x n l σ g w) (h' : Dep x n l s y w) :
    s = σ ∧ y = sideLen x n l s - g := by
  rcases h' with ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨g', e, h'⟩
  · exact absurd h' (h.not_a H)
  · exact absurd h' (h.not_t H)
  · obtain ⟨rfl, rfl⟩ := h'.uniq H h; exact ⟨rfl, by omega⟩

/-- **An interval on a side.** -/
theorem Nice.side (C : Ctx c Q M X) (hn : readsTarget c n) (ht : IsCut c.key.requests n t) (s : F14.Side) {A B : ℕ → ℤ} {I : ℕ → List ℕ}
    (hA0 : Seen c Q M X n A) (hB0 : Seen c Q M X n B)
    (hI : ∀ᶠ j in atTop, Reads (I j) (A j) (B j) (Dep (X j) n (stp c Q M X n t j) s)) : Nice c Q M X I := by
  intro v v' H
  obtain ⟨h1, h2⟩ := H.on n hn t ht
  have hs := seen_side (Q := Q) (M := M) (X := X) hn ht s
  filter_upwards [h1, h2 _ (hs.sub hA0), h2 _ (hs.sub hB0), hI, C.alive n hn] with j h1 a1 a2 hI a
  rcases h1 with ⟨h1, h2⟩ | ⟨σ, g, g', h1, h2, h3⟩
  · refine .inl ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨z, hz⟩ := reads_mem hI h; exact h1 (dep_bd a hz)
    · obtain ⟨z, hz⟩ := reads_mem hI h; exact h2 (dep_bd a hz)
  by_cases hσ : s = σ
  · subst hσ
    have b1 := a1 s g (.inl h1); have b2 := a1 s g' (.inr h2); have b3 := a2 s g (.inl h1); have b4 := a2 s g' (.inr h2)
    exact reads_next hI (y := sideLen (X j) n (stp c Q M X n t j) s - g) (y' := sideLen (X j) n (stp c Q M X n t j) s - g')
      (.inr (.inr ⟨g, by omega, h1⟩)) (.inr (.inr ⟨g', by omega, h2⟩)) (fun z _ _ hz => (dep_uniq a h1 hz).2) (fun z _ _ hz => (dep_uniq a h2 hz).2)
      (by omega) (by omega)
  · refine .inl ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨z, hz⟩ := reads_mem hI h; exact hσ (dep_uniq a h1 hz).1
    · obtain ⟨z, hz⟩ := reads_mem hI h; exact hσ (dep_uniq a h2 hz).1

/-- **An arc of the rim**; it may run over the slot 0 as its last place. -/
theorem Nice.arc (hn : n ∈ callers c) {A B : ℕ → ℤ} (hA : Seen c Q M X n A) (hB : Seen c Q M X n B)
    (hr : ∀ᶠ j in atTop, 0 ≤ A j ∧ B j ≤ rimLen (X j) n + 1 ∧ B j ≤ A j + rimLen (X j) n) {I : ℕ → List ℕ}
    (hI : ∀ᶠ j in atTop, Reads (I j) (A j) (B j) (RimZ (X j) n)) : Nice c Q M X I := by
  intro v v' H
  obtain ⟨h1, h2⟩ := H.rim n hn
  filter_upwards [h1, h2 _ hA, h2 _ hB, h2 _ (.const n 0), hr, hI] with j h1 a1 a2 a3 hr hI
  rcases h1 with ⟨h1, h2⟩ | ⟨p, p', h1, h2, h3⟩
  · refine .inl ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨z, p, -, hz⟩ := reads_mem hI h; exact h1 p hz
    · obtain ⟨z, p, -, hz⟩ := reads_mem hI h; exact h2 p hz
  have b1 := a1 p (.inl h1); have b2 := a1 p' (.inr h2); have b3 := a2 p (.inl h1); have b4 := a2 p' (.inr h2)
  have b5 := a3 p (.inl h1); have b6 := a3 p' (.inr h2)
  have l1 := rim_len h1; have l2 := rim_len h2
  have un : ∀ {w q z}, Rim (X j) n q w → (q : ℤ) ≠ 0 → A j ≤ z → z < B j → RimZ (X j) n z w → z = q := fun {w q z} hq h0 g1 g2 hz => by
    obtain ⟨q', hq', g3 | ⟨g3, rfl⟩⟩ := (rimZ_iff (by omega) (by omega)).1 hz
    · rw [← g3, rim_inj hq hq']
    · exact absurd (by rw [rim_inj hq hq']; rfl) h0
  exact reads_next hI (y := p) (y' := p') ((rimZ_iff (by omega) l1.le).2 ⟨p, h1, .inl rfl⟩) ((rimZ_iff (by omega) l2.le).2 ⟨p', h2, .inl rfl⟩)
    (fun z g1 g2 hz => un h1 b5 g1 g2 hz) (fun z g1 g2 hz => un h2 b6 g1 g2 hz) (by omega) (by omega)

/-! Interfaces which miss. -/

theorem Miss.active (C : Ctx c Q M X) (hn : readsTarget c n) (ht : IsCut c.key.requests n t) {I : ℕ → List ℕ}
    (hI : ∀ᶠ j in atTop, ∀ z, mosaicState (X j) n (stp c Q M X n t j) = some z → I j = [z.frame.active]) : Miss c Q M X I := by
  intro v v' H
  filter_upwards [(H.on n hn t ht).1, hI, C.state hn ht] with j h1 h3 ⟨a, z, hz⟩
  have e : IsA (X j) n (stp c Q M X n t j) z.frame.active := ⟨z, hz, rfl⟩
  rw [h3 z hz, List.mem_singleton, List.mem_singleton]
  rcases h1 with ⟨h1, h2⟩ | ⟨σ, g, g', h1, h2, -⟩
  · exact ⟨fun h => h1 (h ▸ e.bd a), fun h => h2 (h ▸ e.bd a)⟩
  · exact ⟨fun h => h1.not_a a (h ▸ e), fun h => h2.not_a a (h ▸ e)⟩

/-- The active slot and one more slot of a side. -/
theorem Miss.two (C : Ctx c Q M X) (hn : readsTarget c n) (ht : IsCut c.key.requests n t) (s : F14.Side) {y : ℕ → ℤ} (hy : Seen c Q M X n y) {I : ℕ → List ℕ}
    (hI : ∀ᶠ j in atTop, ∀ z, mosaicState (X j) n (stp c Q M X n t j) = some z → ∃ (g : ℕ) (v : ℕ), (g : ℤ) = y j ∧ (z.frame.sideList s)[g]? = some v ∧
      I j = [z.frame.active, v]) : Miss c Q M X I := by
  intro v v' H
  filter_upwards [Miss.active C hn ht (I := fun j => ((mosaicState (X j) n (stp c Q M X n t j)).map fun z => [z.frame.active]).getD [])
    (.of_forall fun j z hz => by rw [hz]; rfl) v v' H, (H.on n hn t ht).2 y hy, hI, C.state hn ht] with j h1 h2 h3 ⟨a, z, hz⟩
  obtain ⟨g, w, h4, h5, h6⟩ := h3 z hz
  rw [hz] at h1
  simp only [Option.map_some, Option.getD_some, List.mem_singleton] at h1
  have e : On (X j) n (stp c Q M X n t j) s g w := ⟨z, hz, h5⟩
  rw [h6]
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨⟨h1.1, fun h => h2 s g (.inl (h ▸ e)) h4⟩, h1.2, fun h => h2 s g (.inr (h ▸ e)) h4⟩

/-! From lists of slots to interfaces. -/

theorem step_next {L : List ℕ} {a b : ℕ} (h : Next L a b) : ∃ up, Step up L.zipIdx a b := by
  rcases h with h | ⟨k, h | h⟩
  · exact ⟨true, .inl fun i => ⟨fun q => h.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 q)), fun q => h.2 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 q))⟩⟩
  · exact ⟨true, .inr ⟨k, by simp only [ite_true]; exact ⟨List.mem_zipIdx_iff_getElem?.2 h.1, List.mem_zipIdx_iff_getElem?.2 h.2⟩⟩⟩
  · exact ⟨false, .inr ⟨k, by simp only [Bool.false_eq_true, ite_false]; exact ⟨List.mem_zipIdx_iff_getElem?.2 h.2, List.mem_zipIdx_iff_getElem?.2 h.1⟩⟩⟩

theorem step_miss {I : List (ℕ × ℕ)} {a b : ℕ} (h : a ∉ I.map Prod.fst ∧ b ∉ I.map Prod.fst) : ∃ up, Step up I a b :=
  ⟨true, .inl fun _ => ⟨fun q => h.1 (List.mem_map.2 ⟨_, q, rfl⟩), fun q => h.2 (List.mem_map.2 ⟨_, q, rfl⟩)⟩⟩

/-- **The new or lost slots of a sweep on one side.** -/
theorem step_sweep (C : Ctx c Q M X) (hn : readsTarget c n) (ht : IsCut c.key.requests n t) (hu : IsCut c.key.requests n u) (H : Pairs c Q M X v v') (s : F14.Side) :
    ∀ᶠ j in atTop, ∀ z w, mosaicState (X j) n (stp c Q M X n t j) = some z → mosaicState (X j) n (stp c Q M X n u j) = some w →
      ∃ up, Step up ((sideLabels z.frame s).filter fun a => a.1 ∉ w.disk.boundary) (v j) (v' j) := by
  filter_upwards [(H.on n hn t ht).1, (H.on n hn u hu).1, C.alive n hn] with j h1 h2 a z w hz hw
  have bu : v j ∈ w.disk.boundary ↔ v' j ∈ w.disk.boundary := by
    have e : ∀ x, x ∈ w.disk.boundary ↔ Bd (X j) n (stp c Q M X n u j) x := fun x => ⟨fun h => ⟨w, hw, h⟩, fun ⟨w', h, h'⟩ => by cases hw.symm.trans h; exact h'⟩
    rw [e, e]
    rcases h2 with h2 | ⟨σ, g, g', h2, h3, -⟩
    · exact iff_of_false h2.1 h2.2
    · exact iff_of_true (h2.bd a) (h3.bd a)
  by_cases hb : v j ∈ w.disk.boundary
  · exact ⟨true, .inl fun i => ⟨fun q => by simp [hb] at q, fun q => by simp [bu.1 hb] at q⟩⟩
  have hb' := mt bu.2 hb
  -- without the filter
  have R := side_reads s hz
  have N : Next (z.frame.active :: (z.frame.sideList s).reverse) (v j) (v' j) := by
    rcases h1 with ⟨h1, h2⟩ | ⟨σ, g, g', h1, h2, h3⟩
    · refine .inl ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨y, hy⟩ := reads_mem R h; exact h1 (dep_bd a hy)
      · obtain ⟨y, hy⟩ := reads_mem R h; exact h2 (dep_bd a hy)
    by_cases hσ : s = σ
    · subst hσ
      have := h1.len; have := h2.len
      exact reads_next R (y := sideLen (X j) n (stp c Q M X n t j) s - g) (y' := sideLen (X j) n (stp c Q M X n t j) s - g')
        (.inr (.inr ⟨g, by omega, h1⟩)) (.inr (.inr ⟨g', by omega, h2⟩)) (fun y _ _ hy => (dep_uniq a h1 hy).2) (fun y _ _ hy => (dep_uniq a h2 hy).2)
        (by omega) (iff_of_true (by constructor <;> push_cast <;> omega) (by constructor <;> push_cast <;> omega))
    · refine .inl ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨y, hy⟩ := reads_mem R h; exact hσ (dep_uniq a h1 hy).1
      · obtain ⟨y, hy⟩ := reads_mem R h; exact hσ (dep_uniq a h2 hy).1
  obtain ⟨up, h⟩ := step_next N
  refine ⟨up, ?_⟩
  have e : ∀ i, ((v j, i) ∈ (sideLabels z.frame s).filter (fun a => a.1 ∉ w.disk.boundary) ↔ (v j, i) ∈ (z.frame.active :: (z.frame.sideList s).reverse).zipIdx) ∧
      ((v' j, i) ∈ (sideLabels z.frame s).filter (fun a => a.1 ∉ w.disk.boundary) ↔ (v' j, i) ∈ (z.frame.active :: (z.frame.sideList s).reverse).zipIdx) := fun i => by
    simp [sideLabels, hb, hb']
  unfold Step
  simp only [e]
  exact h

end CriticalFK.P2017
