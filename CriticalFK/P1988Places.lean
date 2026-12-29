import CriticalFK.P1988Bands
import CriticalFK.P1988Lists
import CriticalFK.P1988Sharp

/-! P1988: the target of a caller with an inherited list as a place, and the inequalities which tell whether a place is allowed. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1988
open I01 S03 S08 P965 P1893 P1920 P1649
open P1302 (callers childStep readsTarget setTape)

section one
variable {x : PalmSample} {a : S12.Address}

theorem rim_inj {p p' v : ℕ} (h : Rim x a p v) (h' : Rim x a p' v) : p = p' := by
  obtain ⟨c, hc, h⟩ := h; obtain ⟨c', hc', h'⟩ := h'
  cases hc.symm.trans hc'
  have hn := P656.boundary_nodup _ (caller_valid c hc).1
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 h
  obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 h'
  exact (hn.getElem_inj_iff).1 (h2.trans h4.symm)

theorem target_bounds (x : PalmSample) (a : S12.Address) : 0 ≤ targetAt x a ∧ targetAt x a ≤ P965.rimLen x a := by
  unfold targetAt P965.rimLen
  cases mosaicCaller x a with
  | none => simp
  | some d => simpa using List.idxOf_le_length

/-- With source 0 the allowed slots are those of `Band` at the places after 0. -/
theorem may_iff (h0 : sourceAt x a = 0) {p v : ℕ} (hv : Rim x a p v) : May x a v ↔ 1 ≤ p ∧ Band x a p := by
  have hv0 := hv
  obtain ⟨d, hd, hp⟩ := hv
  have hs : d.sourceIndex = 0 := by simpa [sourceAt, hd] using h0
  have hac : Rim x a 0 d.active := by
    refine ⟨d, hd, ?_⟩
    have hl : 0 < d.disk.boundary.length := lt_of_le_of_lt (Nat.zero_le _) (List.getElem?_eq_some_iff.1 hp).1
    unfold FanCaller.active
    rw [hs, List.getElem?_eq_getElem hl]; rfl
  constructor
  · rintro ⟨d', hd', h1, h2⟩
    cases hd.symm.trans hd'
    refine ⟨?_, v, hv0, d, hd, h1⟩
    by_contra h3
    obtain rfl : p = 0 := by omega
    obtain ⟨d', hd', h4⟩ := hac
    cases hd.symm.trans hd'
    exact h2 (Option.some.inj (hp.symm.trans h4))
  · rintro ⟨h1, v', ⟨d', hd', hv'⟩, d'', hd'', h2⟩
    cases hd.symm.trans hd'
    cases hd.symm.trans hd''
    cases hp.symm.trans hv'
    refine ⟨d, hd, h2, fun h => ?_⟩
    have := rim_inj hv0 (h ▸ hac)
    omega

/-- No allowed slot: the target reads as 0. -/
theorem target_zero (h0 : sourceAt x a = 0) (h : ¬ ∃ v, May x a v) : targetAt x a = 0 := by
  unfold targetAt
  cases hd : mosaicCaller x a with
  | none => rfl
  | some d =>
    have hs : d.sourceIndex = 0 := by simpa [sourceAt, hd] using h0
    have ht : d.target x.2.1 = none := by
      cases ht : d.target x.2.1 with
      | none => rfl
      | some t => exact absurd ⟨t, d, hd, P656.target_spec ht⟩ h
    simp only [Option.map_some, Option.getD_some, ht, Option.getD_none, FanCaller.active, hs]
    cases d.disk.boundary with
    | nil => simp
    | cons b l => simp

/-- In a good chart an allowed slot is found. -/
theorem target_place {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} (D : Draft c P m x) (ha : a ∈ callers c) (h : ∃ v, May x a v) :
    ∃ p v : ℕ, Rim x a p v ∧ May x a v ∧ targetAt x a = p := by
  obtain ⟨v, d, hd, h1, h2⟩ := h
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (D.2.2.2.2.2.2.1 a ha d hd ⟨v, h1, h2⟩)
  obtain ⟨t, -, h4⟩ := P1595.target_eq _ ((P1598.index_eq hd).trans hj)
  have h5 := P656.target_spec h4
  refine ⟨d.disk.boundary.idxOf t, t, ⟨d, hd, List.getElem?_idxOf ((caller_valid d hd).2.1 t h5.1)⟩, ⟨d, hd, h5⟩, ?_⟩
  simp [targetAt, hd, h4]
end one

/-- A whole number between finitely many bounds. -/
theorem gap_iff (U V : List ℤ) (hU : U ≠ []) (h0 : ∃ r ∈ U, 0 ≤ r) : (∃ p : ℕ, (∀ r ∈ U, r ≤ p) ∧ ∀ r ∈ V, (p : ℤ) < r) ↔ ∀ r ∈ U, ∀ r' ∈ V, r < r' := by
  constructor
  · rintro ⟨p, h1, h2⟩ r hr r' hr'
    exact (h1 r hr).trans_lt (h2 r' hr')
  · intro h
    obtain ⟨m, hm, h1⟩ := U.toFinset.exists_max_image id (by simpa using hU)
    simp only [List.mem_toFinset, id] at hm h1
    obtain ⟨r0, h2, h3⟩ := h0
    obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le (h3.trans (h1 r0 h2))
    exact ⟨p, h1, fun r hr => h _ hm r hr⟩

theorem settles_list {A : Type*} {p : A → ℕ → Prop} : ∀ L : List A, (∀ a ∈ L, Settles (p a)) → Settles fun j => ∀ a ∈ L, p a j
  | [], _ => .inl (.of_forall fun _ _ h => absurd h List.not_mem_nil)
  | a :: L, h => ((h a List.mem_cons_self).and (settles_list L fun b hb => h b (List.mem_cons_of_mem _ hb))).congr
      (.of_forall fun j => by simp)

/-- As `sharp_sign`, from some place on. -/
theorem sharp_sign' {y : ℕ → ℤ} (h : Sharp y) (k : ℤ) (h1 : ∀ᶠ i in atTop, k ≤ y (2 * i)) : ∀ᶠ j in atTop, k ≤ y j := by
  rcases sharp_settles h k with h2 | h2
  · have he : Tendsto (fun i : ℕ => 2 * i) atTop atTop := (strictMono_nat_of_lt_succ fun n => by omega).tendsto_atTop
    obtain ⟨i, h3, h4⟩ := (h1.and (he.eventually h2)).exists
    exact absurd h4 (not_lt.2 h3)
  · exact h2.mono fun j h => not_lt.1 h

/-- The bounds of the allowed places of a caller with an inherited list. -/
def Span (c : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) (a : S12.Address) (U V : List (ℕ → ℤ)) : Prop :=
  (∀ r ∈ U, Seen c Q M X a r) ∧ (∀ r ∈ V, Seen c Q M X a r) ∧ ∀ᶠ j in atTop,
    (∀ p v : ℕ, Rim (X j) a p v → (May (X j) a v ↔ (∀ r ∈ U, r j ≤ p) ∧ ∀ r ∈ V, p < r j)) ∧
    (∀ p : ℕ, ((∀ r ∈ U, r j ≤ p) ∧ ∀ r ∈ V, p < r j) → ∃ v, Rim (X j) a p v) ∧
    ((∃ v, May (X j) a v) ↔ ∀ r ∈ U, ∀ r' ∈ V, r j < r' j)

variable {c : FiniteChartCode} {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample}

theorem span_ex (E : Firm c Q M X) {a : S12.Address} (ha : a ∈ callers c) (hf : poolBirth (X 0) a ≠ a) :
    (∀ j, sourceAt (X j) a = 0) ∧ ∃ U V, Span c Q M X a U V := by
  obtain ⟨U, V, ⟨h1, h2, h3⟩, h4, -⟩ := cuts_all E _ a rfl ha
  have h4 := h4 hf
  refine ⟨h4, (fun _ => 1) :: U, (fun j => P965.rimLen (X j) a) :: V, ?_, ?_, h3.mono fun j h3 => ?_⟩
  · intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact .const a 1
    · exact h1 r hr
  · intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact .rim a
    · exact h2 r hr
  have k1 : ∀ p v : ℕ, Rim (X j) a p v → (May (X j) a v ↔ (∀ r ∈ (fun _ : ℕ => (1 : ℤ)) :: U, r j ≤ p) ∧
      ∀ r ∈ (fun j => P965.rimLen (X j) a) :: V, p < r j) := by
    intro p v hv
    rw [may_iff (h4 j) hv, h3 p (rim_lt hv)]
    simp only [List.forall_mem_cons]
    have h5 : (1 : ℤ) ≤ p ↔ 1 ≤ p := by exact_mod_cast Iff.rfl
    have h6 := rim_lt hv
    rw [h5]; tauto
  have k2 : ∀ p : ℕ, ((∀ r ∈ (fun _ : ℕ => (1 : ℤ)) :: U, r j ≤ p) ∧ ∀ r ∈ (fun j => P965.rimLen (X j) a) :: V, p < r j) → ∃ v, Rim (X j) a p v :=
    fun p hp => rim_ex (hp.2 _ List.mem_cons_self)
  refine ⟨k1, k2, ?_⟩
  have := gap_iff (((fun _ : ℕ => (1 : ℤ)) :: U).map fun r => r j) (((fun j => P965.rimLen (X j) a) :: V).map fun r => r j) (by simp)
    ⟨1, by simp, by norm_num⟩
  simp only [List.forall_mem_map] at this
  rw [← this]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨p, hp⟩ := hv.elig.rim
    exact ⟨p, (k1 p v hp).1 hv⟩
  · rintro ⟨p, hp⟩
    obtain ⟨v, hv⟩ := k2 p hp
    exact ⟨v, (k1 p v hv).2 hp⟩

theorem span_settles (E : Firm c Q M X) {a : S12.Address} (ha : a ∈ callers c) {U V} (H : Span c Q M X a U V) : Settles fun j => ∃ v, May (X j) a v := by
  obtain ⟨h1, h2, h3⟩ := H
  refine Settles.congr ?_ (h3.mono fun j h => h.2.2)
  refine settles_list U fun r hr => settles_list V fun r' hr' => ?_
  refine (seen_settles E ha ((h1 r hr).sub (h2 r' hr')) 0).congr (.of_forall fun j => ?_)
  constructor <;> intro <;> omega

end CriticalFK.P1988
