import CriticalFK.P1988Chart

/-! P1988: the slots which a caller may take as its target. A disk which is kept whole takes no slot which another caller of the same list
takes, and never the slot number 0 of the rim of its birth. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1988
open I01 S03 S08 P873 P872 P865 P1893 P1920 P1649
open P1302 (callers childStep readsTarget entered)
open P1514 (birthStep)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {a b : S12.Address} {v : ℕ}

/-- `v` is a slot of the list which is still on the rim of the caller a. -/
def Elig (x : PalmSample) (a : S12.Address) (v : ℕ) : Prop := ∃ d, mosaicCaller x a = some d ∧ v ∈ d.eligible
/-- The caller a may take the slot v as its target. -/
def May (x : PalmSample) (a : S12.Address) (v : ℕ) : Prop := ∃ d, mosaicCaller x a = some d ∧ v ∈ d.eligible ∧ v ≠ d.active

theorem May.elig (h : May x a v) : Elig x a v := h.imp fun _ h => ⟨h.1, h.2.1⟩

theorem Elig.rim (h : Elig x a v) : ∃ p, Rim x a p v := by
  obtain ⟨d, hd, h⟩ := h
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 ((caller_valid d hd).2.1 v h)
  exact ⟨p, d, hd, hp⟩

theorem Elig.lies (h : Elig x a v) : Lies x a v := by obtain ⟨p, h⟩ := h.rim; exact h.lies

theorem lies_under (h : Under a b) (hb : ∃ d, mosaicCaller x b = some d) (hv : Lies x b v) : Lies x a v := by
  obtain ⟨d, hd⟩ := hb
  obtain ⟨e, he, hv⟩ := hv
  exact ⟨e, (under_some h hd).choose_spec.2 he, hv⟩

theorem lies_apart (h : Disjoint (nameDarts x a) (nameDarts x b)) (h1 : Lies x a v) (h2 : Lies x b v) : False := by
  obtain ⟨d, hd, h1⟩ := h1
  obtain ⟨e, he, h2⟩ := h2
  exact disjoint_left.1 h hd (P656.sideNumber_injective (h1.trans h2.symm) ▸ he)

/-- The first active slot of a caller lies in no child. -/
theorem active_not_below (H : Alive x b) {s : ℕ} (hc : ∃ d, mosaicCaller x (child b s) = some d) (h : IsA x b 0 v) : ¬ Lies x (child b s) v := by
  intro hv
  obtain ⟨e, he, h1, h2, h3⟩ := child_rel H hc
  obtain ⟨h4, p, hp⟩ := (h1 v hv).1 0 (Nat.zero_le _) (h.bd H)
  rcases Nat.eq_zero_or_pos (birthStep x b s) with h0 | h0
  · cases hs : e.step with
    | face σ r => exact h2 σ r hs 0 v hv (h.bd H)
    | bridge σ k =>
      obtain ⟨-, -, -, h5⟩ := h3 σ k hs
      have := ((h5 p v).1 hp).2
      rw [h0] at this
      exact this.not_a H h
  · exact h.gone H h0 h4

/-- The target of a caller lies in no child. -/
theorem target_not_below (H : Alive x b) {s : ℕ} (hc : ∃ d, mosaicCaller x (child b s) = some d) (h : IsT x b 0 v) : ¬ Lies x (child b s) v := by
  intro hv
  obtain ⟨e, he, h1, -⟩ := child_rel H hc
  have hl := (List.getElem?_eq_some_iff.1 he).1
  have h2 := (isT_iff H (state_some H (Nat.zero_le _)) (state_some H (show birthStep x b s + 1 ≤ _ by omega))).1 h
  exact (h1 v hv).2 _ (Nat.lt_succ_self _) (h2.bd H)

theorem target_isT (H : Alive x b) {d} (hd : mosaicCaller x b = some d) (h : d.target x.2.1 = some v) : IsT x b 0 v := by
  obtain ⟨R, T, S, F⟩ := start_of H caller_valid
  have h1 := (P656.target_spec h).1
  have h2 : d.disk.boundary[d.disk.boundary.idxOf v]? = some v := List.getElem?_idxOf ((caller_valid d hd).2.1 v h1)
  have h3 : P965.targetAt x b = d.disk.boundary.idxOf v := by simp [P965.targetAt, hd, h]
  have h4 : T = d.disk.boundary.idxOf v := by have := F.tgt_eq; rw [h3] at this; exact_mod_cast this.symm
  exact (F.tgt v).2 ⟨d, hd, h4 ▸ h2⟩

theorem start_isA (_hd : ∃ d, mosaicCaller x b = some d) (H : Alive x b) : ∀ d, mosaicCaller x b = some d → IsA x b 0 d.active := by
  intro d hd
  obtain ⟨R, T, S, F⟩ := start_of H caller_valid
  have h3 : P965.sourceAt x b = d.sourceIndex := by simp [P965.sourceAt, hd]
  have h4 : S = d.sourceIndex := by have := F.src_eq; rw [h3] at this; exact_mod_cast this.symm
  obtain ⟨w, hw⟩ := F.ex F.hS
  refine (F.act _).2 ?_
  obtain ⟨d', hd', h5⟩ := hw
  cases hd.symm.trans hd'
  refine ⟨d, hd, ?_⟩
  rw [FanCaller.active, ← h4, h5]; rfl

section draft
variable (hx : Draft c P m x)
include hx

/-- A caller with a caller below it reads its target. -/
theorem reads_above {s : ℕ} (h : Under (child a s) b) (hb : b ∈ callers c) : readsTarget c a := by
  have up : ∀ {b : S12.Address}, Under (child a s) b → b ∈ callers c → child a s ∈ callers c := by
    intro b h
    induction h with
    | refl => exact id
    | tail _ h ih => obtain ⟨s, rfl⟩ := h; exact fun h => ih (P1596.child_mem h)
  have := parent_reads hx (up h hb) (P1596.child_ne a s).1 (P1596.child_ne a s).2
  rwa [P1596.child_drop] at this

/-- **A target which a request reads is not on the list of a disk which is kept whole.** -/
theorem reader_not_loose (ha : a ∈ callers c) (hl : ¬ readsTarget c a) (hb : readsTarget c b) {d} (hd : mosaicCaller x b = some d)
    (h : d.target x.2.1 = some v) : ¬ Elig x a v := by
  intro hv
  have H := reader_alive hx hb
  have hba : b ≠ a := fun e => hl (e ▸ hb)
  rcases apart_or hx (reads_mem hb) ha hba with ⟨s, hs⟩ | ⟨s, hs⟩ | hs
  · obtain ⟨e, he⟩ := caller_ex hx ha
    exact target_not_below H ((under_some hs he).imp fun _ h => h.1) (target_isT H hd h) (lies_under hs ⟨e, he⟩ hv.lies)
  · exact hl (reads_above hx hs (reads_mem hb))
  · exact lies_apart hs (Elig.lies ⟨d, hd, (P656.target_spec h).1⟩) hv.lies

/-- **Two disks which are kept whole have no slot in common.** -/
theorem loose_apart (ha : a ∈ callers c) (hl : ¬ readsTarget c a) (hb : b ∈ callers c) (hl' : ¬ readsTarget c b) (hab : a ≠ b)
    (h : Elig x a v) (h' : Elig x b v) : False := by
  rcases apart_or hx ha hb hab with ⟨s, hs⟩ | ⟨s, hs⟩ | hs
  · exact hl (reads_above hx hs hb)
  · exact hl' (reads_above hx hs ha)
  · exact lies_apart hs h.lies h'.lies

/-- **The slot number 0 of the birth is its source**, and no caller may take it. -/
theorem source_not {d} (ha : a ∈ callers c) (hd : mosaicCaller x a = some d) (h0 : d.originalRim[0]? = some v) : ¬ May x a v := by
  rintro ⟨d', hd', h1, h2⟩
  cases hd.symm.trans hd'
  have key : ∀ {b D u}, b ∈ callers c → mosaicCaller x b = some (freshCaller x.2.1 D u) → (freshCaller x.2.1 D u).originalRim[0]? = some v →
      v = (freshCaller x.2.1 D u).active := by
    intro b D u hb hB h
    have hp := rim_pos hx hb hB
    have hS := (caller_valid _ hB).2.2.resolve_right hp.ne'
    change (D.boundary.rotate (freshCaller x.2.1 D u).sourceIndex)[0]? = some v at h
    change v = D.boundary[(freshCaller x.2.1 D u).sourceIndex]?.getD 0
    have hl : D.boundary.length = D.filling.1 := P656.boundary_length D
    rw [List.getElem?_rotate (by rw [hl]; exact hp), zero_add, Nat.mod_eq_of_lt (by rw [hl]; exact hS)] at h
    rw [h]; rfl
  obtain ⟨c', k1, k2⟩ := whole_code hx
  have ha' := ha
  rw [← callers_congr k1] at ha'
  obtain ⟨g1, D, u, g2, g3, g4⟩ := P1598.birth_data k2.1 ha' hd
  rw [callers_congr k1] at g1
  rw [g4] at h0
  have h3 := key g1 g2 h0
  by_cases hf : poolBirth x a = a
  · rw [hf, hd] at g2
    rw [Option.some.inj g2] at h2
    exact h2 h3
  · -- strictly below its birth
    have hu : ∀ n, ∀ a ∈ callers c, a.length = n → poolBirth x a ≠ a → ∃ s, Under (child (poolBirth x a) s) a := by
      intro n
      induction n with
      | zero =>
        intro a ha hn hf
        exact absurd (List.eq_nil_of_length_eq_zero hn) (birth_parent hx ha hf).1
      | succ n ih =>
        intro a ha hn hf
        obtain ⟨p1, p2, p3⟩ := birth_parent hx ha hf
        obtain ⟨s, hs⟩ := P1596.child_of p1 p2
        by_cases h : poolBirth x a.dropLast = a.dropLast
        · exact ⟨s, by rw [p3, h, ← hs]; exact .refl⟩
        · obtain ⟨s', h'⟩ := ih _ (P1596.drop_mem ha p1 p2) (by rw [List.length_dropLast]; omega) h
          exact ⟨s', by rw [p3]; exact h'.tail ⟨s, hs⟩⟩
    obtain ⟨s, hs⟩ := hu _ a ha rfl hf
    have hr := reads_above hx hs ha
    have H := reader_alive hx hr
    refine active_not_below H ((under_some hs hd).imp fun _ h => h.1) (start_isA ⟨_, g2⟩ H _ g2) (lies_under hs ⟨d, hd⟩ ?_)
    rw [← h3]
    exact Elig.lies ⟨d, hd, h1⟩

end draft
end CriticalFK.P1988
