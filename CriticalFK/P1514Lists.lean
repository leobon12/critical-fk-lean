import CriticalFK.P1514Finite

/-! P1514: finitely many names, listed steps and cuts; cuts are spread on long axes. -/
noncomputable section
open Set Filter
open scoped Classical
namespace CriticalFK.P1514
open I01 S03 P873 P872 P865

variable {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks}

theorem cut_finite : {θ | Cut m q θ}.Finite := by
  have h : {θ | Cut m q θ} ⊆ {0} ∪ ({1} ∪ ⋃ r ∈ q.toFinset, mosaicTime m '' {t | t ∈ r.times}) := by
    rintro θ (rfl | rfl | ⟨r, hr, t, ht, rfl⟩)
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (mem_iUnion₂.2 ⟨r, List.mem_toFinset.2 hr, t, ht, rfl⟩))
  refine ((finite_singleton 0).union ((finite_singleton 1).union (q.toFinset.finite_toSet.biUnion fun r _ => ?_))).subset h
  exact (List.finite_toSet r.times).image _

theorem spread_ev (m : MosaicMarks) (q : MosaicRequests) : ∀ᶠ N : ℕ in atTop, Spread m q N := by
  have key : ∀ θ ∈ {θ | Cut m q θ}, ∀ θ' ∈ {θ | Cut m q θ}, ∀ᶠ N : ℕ in atTop, 0 ≤ θ → θ < θ' →
      ⌊(N : ℝ) * θ⌋₊ < ⌊(N : ℝ) * θ'⌋₊ := by
    intro θ _ θ' _
    by_cases h : θ < θ'
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / (θ' - θ))] with N hN h0 _
      have h1 : 1 ≤ (N : ℝ) * (θ' - θ) := by
        rwa [div_le_iff₀ (sub_pos.2 h)] at hN
      have h2 : 0 ≤ (N : ℝ) * θ := mul_nonneg (Nat.cast_nonneg _) h0
      refine Nat.lt_of_succ_le ?_
      rw [Nat.succ_eq_add_one, ← Nat.floor_add_one h2]
      exact Nat.floor_mono (by linarith)
    · exact Eventually.of_forall fun N _ h' => (h h').elim
  have h := (cut_finite (m := m) (q := q)).eventually_all.2 fun θ hθ => (cut_finite (m := m) (q := q)).eventually_all.2 fun θ' hθ' => key θ hθ θ' hθ'
  exact h.mono fun N h θ θ' hθ hθ' => h θ hθ θ' hθ'

theorem named_finite (q : MosaicRequests) : {n | Named q n}.Finite := by
  have h : {n | Named q n} ⊆ {[]} ∪ ({[0]} ∪ ⋃ r ∈ q.toFinset, (fun i => r.address.take i) '' (Iic r.address.length)) := by
    rintro n (rfl | rfl | ⟨r, hr, -, hu⟩)
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (mem_iUnion₂.2 ⟨r, List.mem_toFinset.2 hr, n.length, hu.length.1, hu.length.2⟩))
  exact ((finite_singleton _).union ((finite_singleton _).union (q.toFinset.finite_toSet.biUnion fun r _ =>
    (finite_Iic _).image _))).subset h

theorem births_finite (q : MosaicRequests) (n : S12.Address) : {s | Occurs q (child n s)}.Finite := by
  refine Set.Finite.of_finite_image (f := child n) ((named_finite q).subset ?_) fun s _ s' _ h => child_inj h
  rintro _ ⟨s, hs, rfl⟩
  exact named_of_occurs hs

theorem lab_finite (q : MosaicRequests) (n : S12.Address) : {u | IsLab q n u}.Finite := by
  have h : {u | IsLab q n u} ⊆ {Lab.zero} ∪ (Lab.first '' Iio q.length ∪ (Lab.last '' Iio q.length ∪
      (Lab.birth '' {s | Occurs q (child n s)} ∪ Lab.after '' {s | Occurs q (child n s)}))) := by
    intro u hu
    cases u with
    | zero => exact .inl rfl
    | first i => obtain ⟨r, hr, -⟩ := hu; exact .inr (.inl ⟨i, (List.getElem?_eq_some_iff.mp hr).1, rfl⟩)
    | last i => obtain ⟨r, hr, -⟩ := hu; exact .inr (.inr (.inl ⟨i, (List.getElem?_eq_some_iff.mp hr).1, rfl⟩))
    | birth s => exact .inr (.inr (.inr (.inl ⟨s, hu, rfl⟩)))
    | after s => exact .inr (.inr (.inr (.inr ⟨s, hu, rfl⟩)))
  exact ((finite_singleton _).union (((finite_Iio _).image _).union (((finite_Iio _).image _).union
    (((births_finite q n).image _).union ((births_finite q n).image _))))).subset h

/-- What a valid jump piece says of the designated step. -/
theorem jump_first {i r} (hr : r.isJump = true) (hi : q[i]? = some r) (hv : (readMosaicPiece x P q m i r).Valid P q m) :
    designatedStep x P q m r.address i = some (readMosaicPiece x P q m i r).first ∧
      (readMosaicPiece x P q m i r).last = (readMosaicPiece x P q m i r).first + 1 := by
  cases r with
  | bridge a ε =>
    cases hj : mosaicJump x a P ε false (m.2[i]?.getD 0) with
    | none => simp [readMosaicPiece, MosaicRequest.address, hj, MosaicPiece.Valid] at hv
    | some je =>
      obtain ⟨l, h1, h⟩ := Option.bind_eq_some_iff.mp hj
      obtain ⟨e, h2, h⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj h
      simp only [readMosaicPiece, MosaicRequest.address, hj, designatedStep, hi, ite_true]
      exact ⟨h1, trivial⟩
  | face a ε =>
    cases hj : mosaicJump x a P ε true (m.2[i]?.getD 0) with
    | none => simp [readMosaicPiece, MosaicRequest.address, hj, MosaicPiece.Valid] at hv
    | some je =>
      obtain ⟨l, h1, h⟩ := Option.bind_eq_some_iff.mp hj
      obtain ⟨e, h2, h⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj h
      simp only [readMosaicPiece, MosaicRequest.address, hj, designatedStep, hi, ite_true]
      exact ⟨h1, trivial⟩
  | chunk a ε t u =>
    cases hj : mosaicJump x a P ε true (m.2[i]?.getD 0) with
    | none => simp [readMosaicPiece, MosaicRequest.address, hj, MosaicPiece.Valid] at hv
    | some je =>
      obtain ⟨l, h1, h⟩ := Option.bind_eq_some_iff.mp hj
      obtain ⟨e, h2, h⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj h
      simp only [readMosaicPiece, MosaicRequest.address, hj, designatedStep, hi, ite_true]
      exact ⟨h1, trivial⟩
  | _ => simp [MosaicRequest.isJump] at hr

end CriticalFK.P1514
