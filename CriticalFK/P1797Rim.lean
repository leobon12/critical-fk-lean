import CriticalFK.P1797Near

/-! P1797: the rim of a disk at its birth, the way down, the reading of ports. The proofs are those of P1684; the weights need not be even
(`P1629.Full.zero` for `P1630.even`), and the discrepancy part of a formula is read too (`P1629.Full.reads`). -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1797

section rimFile
open I01 S03 P872 P873 P875 P1514 P1684 P1629.Full
open P1683 hiding Good even_glued even_piece good_birth good_bridge good_inner good_key good_outer good_slices good_sweep good_terminal good_two good_zero jump_change move_change ring_outer sweep_change terminal_row walk
open P865 hiding reqs
variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n : S12.Address}
/-- **The disk of a busy caller has a fair rim.** -/
theorem rim_fair (N : Nice c x P m) (hb : Busy c n) {d} (hd : mosaicCaller x n = some d) :
    Fair c x P m ((reqs c).length + 2) (full d.disk.boundary) := by
  have hch : ∀ i ∈ centrals (reqs c), ∃ r, (reqs c)[i]? = some r ∧ r.isChunk = true := fun i hi => by
    obtain ⟨t, u, h⟩ := mem_centrals.1 hi; exact ⟨_, h, rfl⟩
  obtain ⟨G1, G2⟩ := good_slices (x := x) (P := P) (m := m) hch
  have hl : (full d.disk.boundary).1 = d.disk.filling.1 := by simp [full, P656.boundary_length]
  rcases child_cases n with rfl | rfl | ⟨n, s, rfl⟩
  · obtain ⟨pair, hp⟩ := cut_of hd
    have hdd : d = freshCaller x.2.1 pair.1 true := by simpa [mosaicCaller, hp] using hd.symm
    refine ((fair_good G1).mono (by omega)).congr ?_ fun w _ => ?_
    · rw [hl, hdd]; dsimp only; rw [(central_lengths N.adm hp).1, ← (P874.central_split x hp).2.1]; rfl
    · dsimp only; rw [(root_slots N.adm hp w).1, hdd]; rfl
  · obtain ⟨pair, hp⟩ := cut_of hd
    have hdd : d = freshCaller x.2.1 pair.2 true := by simpa [mosaicCaller, hp, descendMosaicCaller] using hd.symm
    refine ((fair_good G2).mono (by omega)).congr ?_ fun w _ => ?_
    · rw [hl, hdd]; dsimp only; rw [(central_lengths N.adm hp).2, ← (P874.central_split x hp).2.2.1]; rfl
    · dsimp only; rw [(root_slots N.adm hp w).2, hdd]; rfl
  · obtain ⟨e, d', hd', he, hde, -⟩ := birth_data hd
    obtain ⟨k, r, hk, ha, hr, hf⟩ := hb.birth N
    refine (fair_good ((jump_change N.adm hk ha hr).2 e (hf ▸ he))).congr (by rw [hl, hde]) fun w _ => by rw [hde]; rfl

/-- The key of a mark which the chart records. -/
theorem mark_fair (N : Nice c x P m) {a : S12.Address} (h : (a, 0) ∈ c.key.marks) {d} (hd : mosaicCaller x a = some d) :
    Fair c x P m 0 (crn d.disk.boundary d.sourceIndex) := by
  have hk : S12.CoordinateKey.freshMark (Encodable.encode a) 0 ∈ c.key.schema.first :=
    List.mem_append_right _ (List.mem_map.2 ⟨(a, 0), h, rfl⟩)
  have hi := List.idxOf_lt_length_iff.mpr hk
  have he : c.key.schema.first[(⟨_, hi⟩ : Fin c.key.schema.first.length)] = .freshMark (Encodable.encode a) 0 := List.getElem_idxOf hi
  refine ⟨.first ⟨_, hi⟩, by simp [box1], ?_, fun w _ => ?_⟩
  · simp only [S12.SlotExpression.eval, chartCoordinates]
    rw [he]
    simp [birthMarkValue, hd]
  · have h1 : reads (c := c) (.first ⟨_, hi⟩) x P m w = keyCount c.key.requests x P m c.key.schema.first[(⟨_, hi⟩ : Fin c.key.schema.first.length)] w := by
      simp [reads, S12.SlotExpression.compile, coordinateCount]
    rw [h1, he]
    simp [keyCount, markCount, hd, crn]

theorem source_fair (N : Nice c x P m) (hn : Known c x n) {d} (hd : mosaicCaller x n = some d) :
    Fair c x P m 0 (crn d.disk.boundary d.sourceIndex) := by
  cases hf : d.fresh with
  | false => rw [stale_source hd hf, crn_zero]; exact fair_zero
  | true =>
    rcases hn with ⟨j, r, hj, h1, h2, rfl⟩ | ⟨d', hd', hf'⟩
    · exact mark_fair N (fresh_marks N hj h1 h2 hd hf) hd
    · obtain rfl := Option.some.inj (hd.symm.trans hd')
      rw [hf] at hf'; cases hf'

/-- **From the rim to the first state.** -/
theorem slot_first (N : Nice c x P m) (hb : Busy c n) (hn : Known c x n) {d} (hd : mosaicCaller x n = some d) {r v : ℕ}
    (hr : d.disk.boundary[r]? = some v) : ∃ z U, mosaicState x n 0 = some z ∧ z.disk = d.disk ∧ Slot z v U ∧
      Near c x P m ((reqs c).length + 5) U (crn d.disk.boundary r) := by
  obtain ⟨T, H⟩ := hb.here N
  obtain ⟨z, hz, vz, az⟩ := here_state N (here_zero N H)
  obtain ⟨d', hd', h0⟩ := trace_pos N (here_named H)
  obtain rfl := Option.some.inj (hd.symm.trans hd')
  have hz' := P874.requestState_zero hd
  obtain rfl := Option.some.inj (hz.symm.trans hz')
  have hB : (P874.start x d).disk = d.disk := rfl
  have hv : v ∈ (P874.start x d).disk.boundary := List.mem_of_getElem? hr
  obtain ⟨U, hU⟩ := slot_exists vz hv
  refine ⟨_, U, hz, rfl, hU, ?_⟩
  have ha : (P874.start x d).disk.boundary[d.sourceIndex]? = some (P874.start x d).frame.active := by
    obtain ⟨z', R, hR⟩ := P1647.rim_of hd h0
    obtain rfl := Option.some.inj (hz.symm.trans R.state)
    have h1 := R.source.2.2
    have h2 : (P965.sourceAt x n).toNat = d.sourceIndex := by simp [P965.sourceAt, hd]
    rw [h2] at h1; exact h1
  exact (near_turn vz hr ha hU (rim_fair N hb hd) ((source_fair N hn hd).mono (Nat.zero_le _))).symm

end rimFile

section downFile
open I01 S03 P872 P873 P875 P1514 P1684 P1629.Full
open P1683 hiding Good even_glued even_piece good_birth good_bridge good_inner good_key good_outer good_slices good_sweep good_terminal good_two good_zero jump_change move_change ring_outer sweep_change terminal_row walk
open P865 hiding reqs
variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n : S12.Address} {l : ℕ}
/-- **One level down.** -/
theorem slot_birth (N : Nice c x P m) (H : Here c x P m n l) {z v U} (hz : mosaicState x n l = some z) (hU : Slot z v U) {s}
    (hb : Busy c (child n s)) (hl : l ≤ birthStep x n s) {d} (hd : mosaicCaller x (child n s) = some d) {r : ℕ} (hr : d.disk.boundary[r]? = some v) :
    Near c x P m (lev c) (crn d.disk.boundary r) U := by
  obtain ⟨k, r', hk, rfl, hj, hf⟩ := hb.birth N
  have H' := jump_here (x := x) (P := P) (m := m) hk hj
  obtain ⟨y, hy, vy, ay⟩ := here_state N H'
  obtain ⟨c', e, hc', he, hde, -⟩ := P1648.birth_call hd
  have hdd : d.disk = e.child := by rw [hde, P505.detachedCaller_disk]
  rw [hf] at H' hy
  obtain ⟨y', hy', hpe, -⟩ := step_data hc' he
  obtain rfl := Option.some.inj (hy.symm.trans hy')
  rw [hdd] at hr ⊢
  have hvz : v ∈ z.disk.boundary := by
    obtain ⟨z', hz', vz, -⟩ := here_state N H
    obtain rfl := Option.some.inj (hz.symm.trans hz')
    exact hU.mem vz
  have O := old_at N H hz hl hy
  have hvy : v ∈ y.disk.boundary := by
    obtain ⟨f, hf, h1⟩ := (P659.event_sub hpe).1
    refine old_slot O (D' := e.child) ?_ hvz (List.mem_of_getElem? hr)
    rintro _ ⟨a, rfl⟩
    exact ⟨f a, (h1 a).symm⟩
  obtain ⟨U1, hU1, G1⟩ := slot_along N H H' hl hz hy hU hvy
  cases hs : e.step with
  | face t runs => exact (P961.face_child_new hpe O hs v (List.mem_of_getElem? hr) hvz).elim
  | bridge t j =>
    have hj' : Fair c x P m ((reqs c).length + 2) (full e.child.boundary) := by
      refine (fair_good ((jump_change N.adm hk rfl hj).2 e (hf ▸ he))).congr (by simp [full, P656.boundary_length]) fun w _ => rfl
    have G2 := slot_child hpe hs hj' (fun w hw => (ay w hw).1) hU1 hr
    exact ((G2.mono (by unfold dep; omega)).trans G1).mono (by unfold lev; omega)

/-- What is known of a slot of a state on the rim of every disk below. -/
theorem slot_down (N : Nice c x P m) (H : Here c x P m n l) {z v U} (hz : mosaicState x n l = some z) (hU : Slot z v U) {s a}
    (hu : Under (child n s) a) (hb : Busy c a) (hl : l ≤ birthStep x n s) {d} (hd : mosaicCaller x a = some d) {r : ℕ}
    (hr : d.disk.boundary[r]? = some v) : Near c x P m (lev c * (2 * a.length + 1)) (crn d.disk.boundary r) U := by
  have hlev : 0 < lev c := by unfold lev; omega
  have hvz : v ∈ z.disk.boundary := by
    obtain ⟨z', hz', vz, -⟩ := here_state N H
    obtain rfl := Option.some.inj (hz.symm.trans hz')
    exact hU.mem vz
  induction hu generalizing d r with
  | refl => exact (slot_birth N H hz hU hb hl hd hr).mono (Nat.le_mul_of_pos_right _ (by omega))
  | @tail b a hub ha ih =>
    obtain ⟨t, rfl⟩ := ha
    have hbb := hb.up
    obtain ⟨d1, hd1, hsub⟩ := under_some (.single ⟨t, rfl⟩) hd
    -- the slot is on the rim of `b`
    have hs : Busy c (child n s) := by
      obtain ⟨j, r, h1, h2, h3, h4⟩ := hbb
      exact ⟨j, r, h1, h2, h3, hub.trans h4⟩
    obtain ⟨d0, hd0, -⟩ := under_some hub hd1
    have O1 : P799.OldBoundary z.disk.boundary d1.disk := by
      obtain ⟨c', e, hc', he, hde, -⟩ := P1648.birth_call hd0
      obtain ⟨y, hy, -⟩ := step_data hc' he
      have O := P1648.old_child hc' hy he (old_at N H hz hl hy)
      refine P1648.old_down hd0 ?_ hub hd1
      rw [hde, P505.detachedCaller_disk]; exact O
    rw [nameDarts_eq hd, nameDarts_eq hd1] at hsub
    obtain ⟨r1, hr1⟩ := List.mem_iff_getElem?.1 (old_slot O1 hsub hvz (List.mem_of_getElem? hr))
    have G1 := ih hbb hd1 hr1
    obtain ⟨z0, U0, hz0, -, hU0, G2⟩ := slot_first N hbb (known_child N hb) hd1 hr1
    obtain ⟨T, HT⟩ := hbb.here N
    have G3 := slot_birth N (here_zero N HT) hz0 hU0 hb (Nat.zero_le _) hd hr
    have hlen := child_length b t
    have h1 : lev c * (2 * b.length + 1) + 2 ≤ lev c * (2 * (child b t).length + 1) := by
      rw [hlen]
      have : lev c * (2 * (b.length + 1) + 1) = lev c * (2 * b.length + 1) + 2 * lev c := by ring
      omega
    have h2 : lev c ≤ lev c * (2 * b.length + 1) := Nat.le_mul_of_pos_right _ (by omega)
    exact (((G3.mono h2).trans (G2.mono (le_trans (by unfold lev; omega) h2))).trans (G1.mono (Nat.le_succ _))).mono h1

end downFile

section listFile
open I01 S03 P872 P873 P875 P1514 P1684 P1629.Full
open P1683 hiding Good even_glued even_piece good_birth good_bridge good_inner good_key good_outer good_slices good_sweep good_terminal good_two good_zero jump_change move_change ring_outer sweep_change terminal_row walk
open P865 hiding reqs
variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n : S12.Address} {l : ℕ}
section lists
variable {A : List ℕ} {v a : ℕ}
/-- **From oriented readings to the row.** -/
theorem row_of {kS kT : ℕ} {B : List ℕ} {b K : ℕ} {rev : Bool} (hrev : rev = decide (¬ (kS = 0 ↔ kT = 0)))
    (ha : A[a]? = some v) (hb : B[b]? = some v) (h : Near c x P m K (ori kT B b v) (ori kS A a v)) :
    Fair c x P m (K + 1) ((b : ℤ) - (if rev then -1 else 1) * a, fun w => total ((B.zipIdx.filter fun q => q.2 ≤ b).map Prod.fst) w +
      if rev then total ((A.zipIdx.filter fun q => q.2 < a).map Prod.fst) w else - total ((A.zipIdx.filter fun q => q.2 ≤ a).map Prod.fst) w) := by
  have e1 : ∀ (L : List ℕ) (i : ℕ), (L.zipIdx.filter fun q => q.2 ≤ i).map Prod.fst = L.take (i + 1) := fun L i =>
    zip_take L (fun j => decide (j ≤ i)) (i + 1) fun j => by simp
  have e2 : ∀ (L : List ℕ) (i : ℕ), (L.zipIdx.filter fun q => q.2 < i).map Prod.fst = L.take i := fun L i =>
    zip_take L (fun j => decide (j < i)) i fun j => by simp
  simp only [e1, e2, take_succ_total ha, take_succ_total hb]
  by_cases h1 : kS = 0 <;> by_cases h2 : kT = 0 <;> simp only [h1, h2, ori, iff_true, iff_false, not_true_eq_false, not_false_eq_true, decide_true, decide_false,
    ite_true, ite_false] at hrev h <;> subst hrev
  · exact (h.mono (Nat.le_succ K)).congr (by simp [crn]) fun w _ => by simp [crn]; ring
  · exact (Fair.neg h).congr (by simp [crn]; ring) fun w _ => by simp [crn]; ring
  · exact (h.mono (Nat.le_succ K)).congr (by simp [crn]) fun w _ => by simp [crn]; ring
  · exact (Fair.neg h).congr (by simp; ring) fun w _ => by simp; ring

/-- At consumer position 0 the direction does not matter. -/
theorem row_zero {kS : ℕ} {F : List (ℕ × ℕ)} {K : ℕ} {rev : Bool} {X : Crd} (ha : A[a]? = some v) (hv : ∀ w ∈ P1629.Full.zero c x P m, w v = 0)
    (hF : ∀ w ∈ P1629.Full.zero c x P m, total ((F.filter fun q => q.2 ≤ 0).map Prod.fst) w = 0) (hX : Fair c x P m K X)
    (h : Near c x P m K X (ori kS A a v)) :
    Fair c x P m (K + 3) (((0 : ℕ) : ℤ) - (if rev then -1 else 1) * a, fun w => total ((F.filter fun q => q.2 ≤ 0).map Prod.fst) w +
      if rev then total ((A.zipIdx.filter fun q => q.2 < a).map Prod.fst) w else - total ((A.zipIdx.filter fun q => q.2 ≤ a).map Prod.fst) w) := by
  have e1 : ∀ (L : List ℕ) (i : ℕ), (L.zipIdx.filter fun q => q.2 ≤ i).map Prod.fst = L.take (i + 1) := fun L i =>
    zip_take L (fun j => decide (j ≤ i)) (i + 1) fun j => by simp
  have e2 : ∀ (L : List ℕ) (i : ℕ), (L.zipIdx.filter fun q => q.2 < i).map Prod.fst = L.take i := fun L i =>
    zip_take L (fun j => decide (j < i)) i fun j => by simp
  have h1 : Fair c x P m (K + 2) (ori kS A a v) := by
    have := hX.sub h
    rwa [sub_sub_cancel] at this
  simp only [e1, e2, take_succ_total ha]
  by_cases h2 : kS = 0 <;> cases rev <;> simp only [h2, ori, ite_true, ite_false, Bool.false_eq_true] at h1 ⊢
  · exact h1.neg.congr (by simp [crn]) fun w hw => by dsimp only; rw [hF w hw]; simp [crn, hv w hw]
  · exact (h1.mono (Nat.le_succ _)).congr (by simp [crn]) fun w hw => by dsimp only; rw [hF w hw]; simp [crn]
  · exact (h1.mono (Nat.le_succ _)).congr (by simp) fun w hw => by dsimp only; rw [hF w hw]; simp
  · exact h1.neg.congr (by simp) fun w hw => by dsimp only; rw [hF w hw]; simp [hv w hw]

end lists
end listFile

section readFile
open I01 S03 P872 P873 P875 P1514 P1684 P1629.Full
open P1683 hiding Good even_glued even_piece good_birth good_bridge good_inner good_key good_outer good_slices good_sweep good_terminal good_two good_zero jump_change move_change ring_outer sweep_change terminal_row walk
open P865 hiding reqs
variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n : S12.Address} {l : ℕ}
section state
variable {z : PeelState (ST1.representative x.2.1.1.1)} {v b : ℕ}
theorem read_left {A : List ℕ} (hA : A <+: z.frame.active :: (z.frame.left.reverse ++ [z.frame.target])) (hb : A[b]? = some v) :
    ∃ U, Slot z v U ∧ Near c x P m 0 (ori 0 A b v) U := by
  obtain ⟨R, hR⟩ := hA
  have hl := (List.getElem?_eq_some_iff.1 hb).1
  have e : cyc z = z.frame.right ++ (A ++ R) := by rw [cyc, hR]
  refine ⟨_, ⟨z.frame.right.length + b, ?_, rfl⟩, near_of ?_ fun w _ => ?_⟩
  · rw [e, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem?_append_left hl, hb]
  · simp [ori, crd, crn]
  · change total (A.take b) w = total ((cyc z).take _) w - total ((cyc z).take _) w
    rw [e, take_append_ge (Nat.le_add_right _ _), take_append_le le_rfl, List.take_length, Nat.add_sub_cancel_left, take_append_le hl.le]
    ring

theorem read_right (ha : ∀ w ∈ P1629.Full.zero c x P m, w z.frame.active = 0) (hb : (z.frame.active :: z.frame.right.reverse)[b]? = some v) :
    ∃ U, Slot z v U ∧ Near c x P m 0 (ori 1 (z.frame.active :: z.frame.right.reverse) b v) U := by
  have hl := (List.getElem?_eq_some_iff.1 hb).1
  simp only [List.length_cons, List.length_reverse] at hl
  have e : cyc z = (z.frame.right ++ [z.frame.active]) ++ (z.frame.left.reverse ++ [z.frame.target]) := by simp [cyc]
  have e' : z.frame.active :: z.frame.right.reverse = (z.frame.right ++ [z.frame.active]).reverse := by simp
  have hv : (z.frame.right ++ [z.frame.active])[z.frame.right.length - b]? = some v := by
    rw [e', List.getElem?_reverse (by simp; omega)] at hb
    rw [← hb]; congr 1; simp
  refine ⟨_, ⟨z.frame.right.length - b, ?_, rfl⟩, near_of ?_ fun w hw => ?_⟩
  · rw [e, List.getElem?_append_left (by simp), hv]
  · simp only [ori, crd, crn, one_ne_zero, ite_false, Prod.fst_sub]; omega
  · change -(total ((z.frame.active :: z.frame.right.reverse).take b) w + w v) = total ((cyc z).take _) w - total ((cyc z).take _) w
    have f1 : total ((cyc z).take (z.frame.right.length - b)) w = total (z.frame.right.take (z.frame.right.length - b)) w := by
      rw [cyc, take_append_le (Nat.sub_le _ _)]
    have f2 : total ((cyc z).take z.frame.right.length) w = total z.frame.right w := by rw [cyc, take_append_le le_rfl, List.take_length]
    have f3 : total ((z.frame.active :: z.frame.right.reverse).take (b + 1)) w = total z.frame.right w - total (z.frame.right.take (z.frame.right.length - b)) w := by
      have hle : b + 1 ≤ (z.frame.right ++ [z.frame.active]).length := by rw [List.length_append]; exact Nat.succ_le_succ (by omega)
      rw [e', take_reverse_total hle, total_append,
        show (z.frame.right ++ [z.frame.active]).length - (b + 1) = z.frame.right.length - b by simp, take_append_le (Nat.sub_le _ _)]
      simp [total_cons, total_nil, ha w hw]
    rw [← take_succ_total hb, f1, f2, f3]; ring

theorem read_side (ha : ∀ w ∈ P1629.Full.zero c x P m, w z.frame.active = 0) {k : ℕ} (hb : (sideOf k z.frame)[b]? = some v) :
    ∃ U, Slot z v U ∧ Near c x P m 0 (ori k (sideOf k z.frame) b v) U := by
  by_cases hk : k = 0
  · subst hk
    exact read_left ⟨[z.frame.target], by simp [sideOf]⟩ hb
  · have e : sideOf k z.frame = z.frame.active :: z.frame.right.reverse := by simp [sideOf, hk]
    rw [e] at hb ⊢
    have h1 : ori k (z.frame.active :: z.frame.right.reverse) b v = ori 1 (z.frame.active :: z.frame.right.reverse) b v := by simp [ori, hk]
    rw [h1]
    exact read_right ha hb

end state
end readFile

section useFile
open I01 S03 P872 P873 P875 P1514 P1684 P1629.Full
open P1683 hiding Good even_glued even_piece good_birth good_bridge good_inner good_key good_outer good_slices good_sweep good_terminal good_two good_zero jump_change move_change ring_outer sweep_change terminal_row walk
open P865 hiding reqs
variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}
/-- The slot `v` is seen at the step `T` of the caller `a`, with the oriented place `X`. -/
def Cons (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (v : ℕ) (X : Crd) (a : S12.Address) (T : ℕ) : Prop :=
  Here c x P m a T ∧ Busy c a ∧ ∃ z, mosaicState x a T = some z ∧ v ∈ z.disk.boundary ∧
    ((Known c x a ∧ ∃ U, Slot z v U ∧ Near c x P m 0 X U) ∨
      (T = 0 ∧ ∃ d r, mosaicCaller x a = some d ∧ d.disk.boundary[r]? = some v ∧ X = crn d.disk.boundary r))

/-- The reading of a port: an oriented list, or a slot at consumer position 0. -/
def Reads (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (F : List (ℕ × ℕ)) (k v b : ℕ) (X : Crd) : Prop :=
  (∃ A : List ℕ, F = A.zipIdx ∧ A[b]? = some v ∧ X = ori k A b v) ∨
  (b = 0 ∧ (∀ w ∈ P1629.Full.zero c x P m, w v = 0) ∧ (∀ w ∈ P1629.Full.zero c x P m, total ((F.filter fun q => q.2 ≤ 0).map Prod.fst) w = 0) ∧
    Fair c x P m (dep c) X)

/-- The slots glued by a designated bridge. -/
theorem glued_place (N : Nice c x P m) {i : ℕ} {a ε} (hi : (reqs c)[i]? = some (.bridge a ε)) {z e v}
    (hz : mosaicState x a (firstAt x P m (reqs c) i) = some z) (he : (mosaicTrace x a)[firstAt x P m (reqs c) i]? = some e)
    (hb : (readMosaicPiece x P (reqs c) m i (.bridge a ε)).before = some z) (hv : (readMosaicPiece x P (reqs c) m i (.bridge a ε)).events = [e])
    (h1 : v ∈ z.disk.boundary) (h2 : v ∉ e.after.disk.boundary ++ e.child.boundary) :
    (∀ w ∈ P1629.Full.zero c x P m, w v = 0) ∧ ∃ U, Slot z v U ∧ Fair c x P m (dep c) U := by
  have H : Here c x P m a (firstAt x P m (reqs c) i) := jump_here hi rfl
  have hq : i < (reqs c).length := (List.getElem?_eq_some_iff.1 hi).1
  obtain ⟨d, hd, h0⟩ := trace_pos N (here_named H)
  obtain ⟨z', hz', vz, az⟩ := here_state N H
  obtain rfl := Option.some.inj (hz.symm.trans hz')
  rw [List.mem_append, not_or] at h2
  have wv : ∀ w ∈ P1629.Full.zero c x P m, w v = 0 := fun w hw =>
    even_glued hw hi rfl hb (hv ▸ List.mem_singleton_self _) (List.mem_append_left _ h1) h2.1 h2.2
  refine ⟨wv, ?_⟩
  obtain ⟨U, hU⟩ := slot_exists vz h1
  refine ⟨U, hU, ?_⟩
  obtain ⟨z1, hpe0, hpe, -, -, hw⟩ := step_data hd he
  obtain rfl := Option.some.inj (hz.symm.trans hpe0)
  obtain ⟨s, j, hs⟩ : ∃ s j, e.step = .bridge s j := by
    rcases jump_kind N.adm hi rfl rfl he with ⟨⟨s, j, hs⟩, -, -⟩ | ⟨-, -, h⟩
    · exact ⟨s, j, hs⟩
    · cases h
  have hj : Fair c x P m ((reqs c).length + 2) (full e.child.boundary) := by
    refine (fair_good ((jump_change N.adm hi rfl rfl).2 e he)).congr (by simp [full, P656.boundary_length]) fun w _ => rfl
  rcases (P1647.mem_boundary vz).1 h1 with rfl | rfl | ⟨s', h, h3⟩
  · obtain rfl := hU.unique vz (slot_active z); exact fair_zero
  · obtain ⟨z0, hz0, -⟩ := P1648.zero_state hd
    have : e.after.frame.target = z.frame.target := (P1647.target_state hd hz0 hw).trans (P1647.target_state hd hz0 hz).symm
    exact (h2.1 (by rw [P1647.mem_boundary hpe.2.1]; exact .inr (.inl this.symm))).elim
  · obtain ⟨-, g1, -, g2⟩ := P1647.bridge_eats hd h0 hz he hs
    obtain ⟨rfl, rfl⟩ := (g2 s' h v h3).1 (by rw [List.mem_append, not_or]; exact h2)
    rw [P799.bridgeBoundaries_of _ _ z e hpe s' j hs] at hj
    have e1 : (e.after.frame.sideList s').length + 1 + 1 = (z.frame.sideList s').length - j := by omega
    have tot : ∀ w, total (z.frame.sideList s') w = total ((z.frame.sideList s').take ((e.after.frame.sideList s').length + 1)) w + w v +
        total ((z.frame.sideList s').drop ((z.frame.sideList s').length - j)) w := fun w => by
      rw [← take_succ_total h3, e1, ← total_append, List.take_append_drop]
    have hle : (z.frame.sideList s').length - ((z.frame.sideList s').length - j) = j := by omega
    cases s' with
    | left =>
      obtain rfl := hU.unique vz (slot_left h3)
      refine ((hj.add (fair_one)).mono (by unfold dep; omega)).congr ?_ fun w hw => ?_
      · simp only [P799.bridgeList, full, List.length_reverse, List.length_drop, Prod.fst_add, hle]
        simp only [S08.SlotFrame.sideList] at g1 ⊢; omega
      · have := tot w
        simp only [S08.SlotFrame.sideList] at this
        simp only [P799.bridgeList, full, total_reverse, Prod.snd_add, Pi.add_apply, S08.SlotFrame.sideList, (az w hw).1, wv w hw]
        rw [this, wv w hw]; ring
    | right =>
      obtain rfl := hU.unique vz (slot_right h3)
      refine ((hj.add (fair_one)).neg.mono (by unfold dep; omega)).congr ?_ fun w hw => ?_
      · simp only [P799.bridgeList, full, List.length_drop, Prod.fst_add, Prod.fst_neg, Prod.fst_sub, crn_fst, hle]
        simp only [S08.SlotFrame.sideList] at g1 ⊢; omega
      · have := tot w
        simp only [S08.SlotFrame.sideList] at this
        simp only [P799.bridgeList, full, Prod.snd_add, Prod.snd_neg, Prod.snd_sub, Pi.sub_apply, Pi.neg_apply, Pi.add_apply, S08.SlotFrame.sideList, crn_snd]
        rw [this, wv w hw]; ring

end useFile

end CriticalFK.P1797
