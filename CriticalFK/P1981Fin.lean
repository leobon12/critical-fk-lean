import CriticalFK.P1893Plan
import CriticalFK.P1983Main
import CriticalFK.P1986Marks
import CriticalFK.P1647Chain
import CriticalFK.P1648New

/-! P1981. One chart which is a draft: its callers and readers, the cuts of a clock, births of children, nesting of callers, and where a slot
can be seen again. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1981
open I01 S08 P799 P965 P872 P865 P1514 P1893
open P873 (IsCentral child nameDarts)
open P1302 (callers childStep readsTarget)
open P1751 (requests)
open P1647 (old_state old_mem slot_of mosaic_valid valid_state)

variable {ch : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {n n' : S12.Address}

theorem adm (D : Draft ch P m x) : Adm x P (requests ch) m := P1986.adm' D
theorem legal (D : Draft ch P m x) {i : ℕ} {r : MosaicRequest} (hi : (requests ch)[i]? = some r) : (readMosaicPiece x P (requests ch) m i r).Valid P (requests ch) m :=
  (adm D).valid i r hi
theorem caller (D : Draft ch P m x) (hn : n ∈ callers ch) : ∃ c, mosaicCaller x n = some c := (P1986.st' D).caller hn

theorem occurs (D : Draft ch P m x) (hn : n ∈ callers ch) : Occurs (requests ch) n := by
  obtain ⟨t, ht⟩ := D.2.2.1.2.1.1 n hn
  exact ⟨_, ht, (by rintro ⟨_, _, h⟩; cases h), .refl⟩

theorem mem_of {i : ℕ} {r : MosaicRequest} (hi : (requests ch)[i]? = some r) : r.address ∈ callers ch := P1983.address_mem hi

/-- A request which works moves its clock or stops it later. -/
theorem trace_req (D : Draft ch P m x) {i : ℕ} {r : MosaicRequest} (hi : (requests ch)[i]? = some r) (hc : ¬ IsCentral r) (hf : ∀ a, r ≠ .fresh a)
    (ht : ∀ a, r ≠ .terminal a .start) : 0 < (mosaicTrace x r.address).length := by
  have h1 := (P1986.st' D).last_le hi (fun t u h => hc ⟨t, u, h⟩)
  have h2 : 0 < (readMosaicPiece x P (requests ch) m i r).last := by
    cases r with
    | central t u => exact (hc ⟨t, u, rfl⟩).elim
    | fresh a => exact (hf a rfl).elim
    | terminal a t => exact (legal D hi).2.2.2.2 fun h => ht a (by rw [h])
    | sweep a t u => exact (Nat.zero_le _).trans_lt (P1986.move_lt D (.sweep hi)).1
    | _ => rw [(P1986.jump_stp D hi rfl).2.2]; exact Nat.succ_pos _
  exact h2.trans_le h1

/-- **A reader works.** -/
theorem trace_pos (D : Draft ch P m x) (hr : readsTarget ch n) : 0 < (mosaicTrace x n).length := by
  obtain ⟨q, h1, rfl, h2, h3⟩ := hr
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h1
  by_cases hf : ∃ a, q = .fresh a
  · obtain ⟨a, rfl⟩ := hf
    obtain ⟨c, -, -, -, -, r, g1, g2, g3, g4, g5⟩ := (legal D hi).2.2.2
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 g1
    have := trace_req D hj (fun ⟨t, u, h⟩ => g5 t u h) (fun b h => g3 (by subst h; cases g2; rfl)) (fun b h => g4 (by subst h; cases g2; rfl))
    rwa [g2] at this
  · exact trace_req D hi (fun ⟨t, u, h⟩ => h3 t u h) (fun a h => hf ⟨a, h⟩) (fun a h => h2 (by subst h; rfl))

theorem reads_jump {i : ℕ} {r : MosaicRequest} (hi : (requests ch)[i]? = some r) (hj : r.isJump = true) : readsTarget ch r.address :=
  ⟨r, List.mem_of_getElem? hi, rfl, (fun h => by rw [h] at hj; cases hj), (by rintro t u rfl; cases hj)⟩
theorem reads_sweep {i : ℕ} {t u : MosaicTime} (hi : (requests ch)[i]? = some (.sweep n t u)) : readsTarget ch n :=
  ⟨_, List.mem_of_getElem? hi, rfl, by simp, by simp⟩
theorem reads_stop {i : ℕ} {t : MosaicTime} (hi : (requests ch)[i]? = some (.terminal n t)) (ht : t ≠ .start) : readsTarget ch n :=
  ⟨_, List.mem_of_getElem? hi, rfl, by simpa using ht, by simp⟩

/-- A caller which is kept whole is no reader. -/
theorem whole_not (D : Draft ch P m x) {i : ℕ} (hi : (requests ch)[i]? = some (.terminal n .start)) : ¬ readsTarget ch n := by
  intro hr
  have key : ∀ {j : ℕ} {r : MosaicRequest}, (requests ch)[j]? = some r → r.address = n → ¬ IsCentral r → (∀ a, r ≠ .fresh a) → r ≠ .terminal n .start → False := by
    intro j r hj ha hc hf ht
    have hne : i ≠ j := by rintro rfl; exact ht (Option.some.inj (hj.symm.trans hi))
    have hs := (adm D).separate i _ j r hi hj hne
    unfold MosaicPiece.Separate at hs
    rw [request_eq, request_eq] at hs
    have h0 : (readMosaicPiece x P (requests ch) m i (.terminal n .start)).first = 0 := rfl
    have hl : ∀ {k : ℕ}, 0 < k → k ≤ (readMosaicPiece x P (requests ch) m i (.terminal n .start)).first → False := by rw [h0]; omega
    cases r with
    | central t u => exact hc ⟨t, u, rfl⟩
    | fresh a => exact hf a rfl
    | terminal a t => exact hs ha.symm
    | sweep a t u => exact hl ((Nat.zero_le _).trans_lt (P1986.move_lt D (.sweep hj)).1) (hs ha)
    | bridge | face | chunk =>
      refine hl ?_ (hs ha)
      rw [(P1986.jump_stp D hj rfl).2.2]; exact Nat.succ_pos _
  obtain ⟨q, h1, h2, h3, h4⟩ := hr
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 h1
  by_cases hf : ∃ a, q = .fresh a
  · obtain ⟨a, rfl⟩ := hf
    obtain rfl : a = n := h2
    obtain ⟨c, -, -, -, -, r, g1, g2, g3, g4, g5⟩ := (legal D hj).2.2.2
    obtain ⟨j', hj'⟩ := List.mem_iff_getElem?.1 g1
    exact key hj' g2 (fun ⟨t, u, h⟩ => g5 t u h) (fun b h => g3 (by subst h; cases g2; rfl)) g4
  · exact key hj h2 (fun ⟨t, u, h⟩ => h4 t u h) (fun a h => hf ⟨a, h⟩) h3

theorem cut_le (D : Draft ch P m x) {t : MosaicTime} (ht : IsCut ch.key.requests n t) : stp ch P m x n t ≤ (mosaicTrace x n).length := by
  rcases Nat.eq_zero_or_pos (stp ch P m x n t) with h | h
  · rw [h]; exact Nat.zero_le _
  · obtain ⟨i, l, u, h1, h2⟩ := P1986.cut_prev D ht h
    rw [← h2]; exact (P1986.move_lt D h1).2

/-- The state at a cut. -/
theorem state_at (D : Draft ch P m x) (hn : n ∈ callers ch) {t : MosaicTime} (ht : IsCut ch.key.requests n t) : ∃ z, mosaicState x n (stp ch P m x n t) = some z := by
  obtain ⟨c, hc⟩ := caller D hn
  exact Option.isSome_iff_exists.1 (P873.state_some hc (cut_le D ht))

/-! Births. -/

theorem kid_mem {s : ℕ} (hs : child n s ∈ callers ch) : n ∈ callers ch := P1983.up_mem (.single ⟨s, rfl⟩) hs

theorem kid_ne (n : S12.Address) (s : ℕ) : child n s ≠ [] ∧ child n s ≠ [0] := by
  unfold child; split_ifs with h
  · simp
  · refine ⟨by simp, fun h1 => h ?_⟩
    have := congrArg List.length h1
    simp at this
    exact this

/-- The child s of n leaves at the jump of request number i. -/
structure Kid (ch : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (n : S12.Address) (s i : ℕ) (r : MosaicRequest) : Prop where
  get : (requests ch)[i]? = some r
  jump : r.isJump = true
  addr : r.address = n
  born : ∃ z e, BornAt x P ch.key.requests m n (child n s) i z e ∧
    (if P1923.isUp r then ∃ s runs, e.step = .face s runs else ∃ s k, e.step = .bridge s k)
  step : stp ch P m x n (.beforeJump i) = birthStep x n s

theorem kid_by (D : Draft ch P m x) {s : ℕ} (hs : child n s ∈ callers ch) {i : ℕ} {r : MosaicRequest} (B : P1986.By ch P m x (child n s) i r) : Kid ch P m x n s i r := by
  obtain ⟨h1, h2⟩ := kid_ne n s
  have h3 := P1596.child_drop n s
  obtain ⟨z, e, g1, -, g2⟩ := P1986.by_born D hs h1 h2 B
  obtain ⟨-, l, -, -, k1, -⟩ := P1920.child_some (P1986.whole' D) hs h1 h2
  have k2 := B.step
  have k3 := B.addr
  rw [h3] at g1 k2 k3
  refine ⟨B.get, B.jump, k3, ⟨z, e, g1, g2⟩, ?_⟩
  rw [P1986.birth_child k1]
  have k4 : designatedStep x P (requests ch) m n i = some l := k2.symm.trans k1
  simp [stp, requestStep, k4]

theorem kid_ex (D : Draft ch P m x) {s : ℕ} (hs : child n s ∈ callers ch) : ∃ i r, Kid ch P m x n s i r := by
  obtain ⟨h1, h2⟩ := kid_ne n s
  obtain ⟨i, r, B⟩ := P1986.by_ex D hs h1 h2
  exact ⟨i, r, kid_by D hs B⟩

theorem kid_reads (D : Draft ch P m x) {s : ℕ} (hs : child n s ∈ callers ch) : readsTarget ch n := by
  obtain ⟨i, r, K⟩ := kid_ex D hs
  exact K.addr ▸ reads_jump K.get K.jump

/-- Different children leave at different steps. -/
theorem births (D : Draft ch P m x) {s s' : ℕ} (h : child n s ∈ callers ch) (h' : child n s' ∈ callers ch) (hb : birthStep x n s = birthStep x n s') : s = s' := by
  obtain ⟨d, hd⟩ := caller D h
  obtain ⟨d', hd'⟩ := caller D h'
  obtain ⟨e, -, -, he, h1, -⟩ := birth_data hd
  obtain ⟨e', -, -, he', h1', -⟩ := birth_data hd'
  rw [hb, he'] at he
  cases he
  exact child_inj ((adm D).unique _ _ (occurs D h) (occurs D h') _ _ hd hd' (by rw [h1, h1']))

theorem roots_apart {c} (hc : mosaicCaller x [] = some c) : Disjoint (nameDarts x []) (nameDarts x [0]) := by
  obtain ⟨pair, hp⟩ := cut_of hc
  rw [(root_darts hp).1, (root_darts hp).2]
  exact (P874.central_split x hp).1

/-- **Two callers**: equal, one strictly below the other, or without a common dart. -/
theorem nest (D : Draft ch P m x) (h : n ∈ callers ch) (h' : n' ∈ callers ch) :
    n = n' ∨ (∃ s, Under (child n s) n') ∨ (∃ s, Under (child n' s) n) ∨ Disjoint (nameDarts x n) (nameDarts x n') := by
  obtain ⟨c0, hc0⟩ := caller D (P1983.nil_mem D)
  have R := roots_apart hc0
  have sub : ∀ {a b}, Under a b → b ∈ callers ch → nameDarts x b ⊆ nameDarts x a := fun {a b} hu hb => by
    obtain ⟨d, hd⟩ := caller D hb
    exact (under_some hu hd).choose_spec.2
  rcases P1983.two_callers n n' with k | k | k | ⟨d, s, s', hs, k, k'⟩ | ⟨k, k'⟩ | ⟨k, k'⟩
  · exact .inl k
  · exact .inr (.inl k)
  · exact .inr (.inr (.inl k))
  · refine .inr (.inr (.inr ?_))
    obtain ⟨c, hc⟩ := caller D h
    obtain ⟨c', hc'⟩ := caller D h'
    obtain ⟨e, d1, hd, -, k1, k2⟩ := below_birth k hc
    obtain ⟨e', -, -, -, k1', k2'⟩ := below_birth k' hc'
    have hne : birthStep x d s ≠ birthStep x d s' := fun he => hs (births D (P1983.up_mem k h) (P1983.up_mem k' h') he)
    exact (at_disj hd hne).mono (k1.trans k2) (k1'.trans k2')
  · exact .inr (.inr (.inr (R.mono (sub k h) (sub k' h'))))
  · exact .inr (.inr (.inr (R.symm.mono (sub k h) (sub k' h'))))

/-! Where a slot can be seen again: the text of `P1647.none_above` and `P1648.new_seen`. -/

theorem none_above (D : Draft ch P m x) (hn : n ∈ callers ch) (hr : readsTarget ch n') {l' l r v : ℕ} {c z w y} (hc : mosaicCaller x n = some c)
    (hz : mosaicState x n l = some z) (hw : mosaicState x n r = some w) (hlr : l ≤ r) (hy : mosaicState x n' l' = some y)
    (h : (n' = n ∧ l' ≤ l) ∨ ∃ s, Under (child n' s) n) (h1 : v ∈ w.disk.boundary) (h2 : v ∈ y.disk.boundary) : v ∈ z.disk.boundary := by
  have h0 := trace_pos D hr
  have inj : ∀ {l'' y'} {c' : FanCaller (ST1.representative x.2.1.1.1)}, mosaicCaller x n' = some c' → mosaicState x n' l'' = some y' →
      OldBoundary y'.disk.boundary y'.disk := fun hc' hy' => oldBoundary_of_subset (valid_state hc' h0 hy').1 fun t ht => ht
  obtain ⟨d, hd, hdv⟩ := slot_of h1
  have hdz := (state_anti hc hlr hz hw).2 hd
  rcases h with ⟨rfl, h3⟩ | ⟨s, hu⟩
  · exact old_mem (old_state hc h3 hy hz (inj hc hy)) h2 ⟨d, hdz, hdv⟩
  · obtain ⟨c', hc'⟩ := caller D (kid_mem (P1983.up_mem hu hn))
    obtain ⟨e, c'', hc'', he, k1, k2⟩ := below_birth hu hc
    have hdn := k1 (st_sub hc _ ⟨z, hz, hdz⟩)
    rcases lt_or_ge (birthStep x n' s) l' with h3 | h3
    · obtain ⟨d', hd', hdv'⟩ := slot_of h2
      obtain rfl := P656.sideNumber_injective (hdv.trans hdv'.symm)
      exact (Set.disjoint_left.mp (at_st hc' h3) (k2 hdn) ⟨y, hy, hd'⟩).elim
    · obtain ⟨d0, hd0, -⟩ := under_some hu hc
      obtain ⟨c1, e1, h4, h5, rfl⟩ := P1647.birth_full hd0
      obtain ⟨z1, hz1, hpe, -⟩ := step_data h4 h5
      obtain ⟨f, hf, hfe⟩ := (P659.event_sub hpe).1
      have h6 := oldBoundary_sub (old_state h4 h3 hy hz1 (inj h4 hy)) hf hfe
      have h7 := P1647.old_under hu hd0 hc (by rw [P505.detachedCaller_disk]; exact h6)
      exact old_mem (old_state hc (Nat.zero_le _) (P874.requestState_zero hc) hz h7) h2 ⟨d, hdz, hdv⟩

/-- **A label which is new after the state `z` of `n`** is seen only below `n`, or at later states of `n`. -/
theorem new_seen (D : Draft ch P m x) (hn : n ∈ callers ch) {a : S12.Address} (ha : a ∈ callers ch) {l : ℕ} (h0 : l = 0 ∨ readsTarget ch a)
    {i0 : ℕ} {z} (hz : mosaicState x n i0 = some z) {d} (hd : d ∈ range z.disk.dart) (hv : sideNumber d ∉ z.disk.boundary)
    {w} (hw : mosaicState x a l = some w) (hm : sideNumber d ∈ w.disk.boundary) :
    (a = n ∧ i0 < l) ∨ ∃ s, Under (child n s) a := by
  obtain ⟨c, hc⟩ := caller D hn
  obtain ⟨ca, hca⟩ := caller D ha
  have hdn : d ∈ nameDarts x n := st_sub hc i0 ⟨z, hz, hd⟩
  have hwd : d ∈ range w.disk.dart := by
    obtain ⟨d', h1, h2⟩ := slot_of hm
    rwa [P656.sideNumber_injective h2] at h1
  have hda : d ∈ nameDarts x a := st_sub hca l ⟨w, hw, hwd⟩
  have hwi : OldBoundary w.disk.boundary w.disk := by
    refine oldBoundary_of_subset ?_ fun _ h => h
    rcases h0 with rfl | h0
    · obtain rfl := Option.some.inj ((P874.requestState_zero hca).symm.trans hw)
      exact (mosaic_valid hca).1
    · exact (valid_state hca (trace_pos D h0) hw).1
  have stop : OldBoundary w.disk.boundary z.disk → False := fun h => hv (old_mem h hm ⟨d, hd, rfl⟩)
  rcases nest D hn ha with rfl | ⟨s, hu⟩ | ⟨s, hu⟩ | h
  · refine .inl ⟨rfl, ?_⟩
    by_contra hl
    exact stop (old_state hc (not_lt.1 hl) hw hz hwi)
  · exact .inr ⟨s, hu⟩
  · exfalso
    obtain ⟨d', hd', hsub⟩ := under_some hu hc
    obtain ⟨c1, e, hc1, he, h1, -⟩ := P1648.birth_call hd'
    obtain rfl := Option.some.inj (hca.symm.trans hc1)
    obtain ⟨e', -, -, he', -, h2, h3, -⟩ := birth_data hd'
    rcases Nat.lt_or_ge (birthStep x a s) l with hl | hl
    · exact Set.disjoint_left.mp (at_st hca hl) (h3 (h2 ▸ hsub hdn)) ⟨w, hw, hwd⟩
    · obtain ⟨y, hy, -⟩ := step_data hca he
      have h4 := P1648.old_child hca hy he (old_state hca hl hw hy hwi)
      have h5 : OldBoundary w.disk.boundary d'.disk := by rw [h1, P505.detachedCaller_disk]; exact h4
      exact stop (P1648.old_run hc (P1648.old_down hd' h5 hu hc) hz)
  · exact (Set.disjoint_left.mp h hdn hda).elim

end CriticalFK.P1981
