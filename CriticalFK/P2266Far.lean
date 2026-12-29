import CriticalFK.P2266Rim
import CriticalFK.P1681
import CriticalFK.P1648Outer

/-! P2266, part 5. `mark_far`: the place where a mark cuts a ring is not near a reading without ring cuts. `slice_num`: the numbers of a slice on the outer side of a ring, from the numbers of all labels which the jump created on its side (`newLabels` from before to after the jump). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2266
open I01 S08 S03 P799 P965 P1645 P872 P1514 P1647 P1648

section far
open P1681
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {h : ℕ}

/-- A reading without ring cuts is a word. -/
theorem word_of {n : S12.Address} {y : ℕ → ℤ} (H : P1645.Seen false (fun j => p.finite j ω) p.scale h m n y) :
    ∃ w : Word, (∀ a ∈ w, Clock h a.2) ∧ y =ᶠ[atTop] fun j => evalW (p.finite j ω) (p.scale j) h m w := by
  generalize hb : false = b at H
  induction H with
  | const n c => exact ⟨[(c, .one)], by simp [Clock], .of_forall fun j => by simp [evalW, Atom.num]⟩
  | @low n s t u ht hu => exact ⟨[(1, .low n t u s)], by simp [Clock, ht, hu], .of_forall fun j => by simp [evalW, Atom.num, lowAt]⟩
  | source n => exact ⟨[(1, .source n)], by simp [Clock], .of_forall fun j => by simp [evalW, Atom.num]⟩
  | @sub n y y' _ _ ih ih' =>
    obtain ⟨w, h1, h2⟩ := ih
    obtain ⟨w', h1', h2'⟩ := ih'
    refine ⟨w ++ w'.map fun a => (-a.1, a.2), fun a ha => ?_, ?_⟩
    · rcases List.mem_append.1 ha with ha | ha
      · exact h1 a ha
      · obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha; exact h1' a' ha'
    · filter_upwards [h2, h2'] with j q1 q2
      simp only [eval_append, eval_neg, q1, q2]; ring
  | congr _ he ih =>
    obtain ⟨w, h1, h2⟩ := ih
    exact ⟨w, h1, he.symm.trans h2⟩
  | up _ _ _ _ _ ih => exact ih
  | _ => simp_all

/-- **A mark cuts far from every reading** without ring cuts. -/
theorem mark_far (S : P1681.Site p ω h m) {n n' : S12.Address} {y : ℕ → ℤ} (H : P1645.Seen false (fun j => p.finite j ω) p.scale h m n y) {i : ℕ} {t : MosaicTime} (ha : Legit p ω h n' (1, false, i, t)) {c : ℝ}
    (h1 : Tendsto (fun j => (y j : ℝ) / p.scale j) atTop (𝓝 c)) (h2 : Tendsto (fun j => (ringNum (p.finite j ω) (p.scale j) h m false i t : ℝ) / p.scale j) atTop (𝓝 c)) : False := by
  obtain ⟨w, w1, w2⟩ := word_of H
  obtain ⟨⟨r, hr, hc, -⟩, ⟨lo, hi, k, ht⟩, -⟩ := id ha
  obtain ⟨z, hz, z1, z2⟩ := ring_limits S.ready S.slice S.legal hr hc
  obtain ⟨t0, t1, t2⟩ := S.times ha
  dsimp only at ht hr
  obtain ⟨η, hη, hη'⟩ := exists_rat_btwn hz
  refine S.free w [] (-1) i lo hi k η (fun a h3 => ?_) (by simp) (by norm_num) (t2 lo hi k ht) (by exact_mod_cast hη) ⟨?_, ?_⟩
  · have h4 := w1 a h3
    obtain ⟨e, a⟩ := a
    cases a with
    | low n t u s => exact ⟨S.clock ha ht h4.1, S.clock ha ht h4.2⟩
    | _ => trivial
  · have e : c = z * mosaicTime m t := tendsto_nhds_unique h2 (z2 false t t0 t1)
    have h3 := h1.sub (z1.mul_const (mosaicTime m t))
    rw [e, sub_self] at h3
    refine h3.congr' ?_
    filter_upwards [w2] with j h4
    rw [← ht]; unfold rest; rw [h4]; simp; ring
  · exact (z1.eventually (lt_mem_nhds hη')).mono fun j hj => hj.le
end far

section num
variable {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks}

/-- Numbers of the labels which a face jump creates: the place on the boundary after the jump. -/
theorem new_num {n : S12.Address} {l : ℕ} {c} (hc : mosaicCaller x n = some c) (h0 : 0 < (mosaicTrace x n).length) {z e s runs} (hz : mosaicState x n l = some z) (he : (mosaicTrace x n)[l]? = some e)
    (hs : e.step = .face s runs) (h2 : 2 ≤ runs.length) (hact : e.after.disk.boundary[act0 s runs.length]? = some e.after.frame.active) {S : List (ℕ × ℕ)}
    (hS : S = (sideLabels e.after.frame s).filter fun a => a.1 ∉ z.disk.boundary) (v : ℕ) (d : ℤ) :
    Has S v d ↔ ∃ k : ℕ, e.after.disk.boundary[k]? = some v ∧ k + 2 ≤ runs.length ∧ d = if s = .left then (k : ℤ) else runs.length - 2 - k := by
  obtain ⟨z', hz', hpe, hx, -, hw⟩ := step_data hc he
  cases hz.symm.trans hz'
  have vw := valid_state hc h0 hw
  have new : ∀ {k v : ℕ}, e.after.disk.boundary[k]? = some v → (v ∉ z.disk.boundary ↔ k + 1 < runs.length) := fun {k v} hk =>
    P1646.new_slots hx hpe.1.1 vw.1 (P1172.event_face hpe hs) (P874.valid_pos hpe.1) hk
  have hnd := P656.boundary_nodup _ vw.1
  have one : ∀ {k k' v : ℕ}, e.after.disk.boundary[k]? = some v → e.after.disk.boundary[k']? = some v → k = k' := fun h1 h2 =>
    (hnd.getElem?_inj (List.getElem?_eq_some_iff.1 h1).1).1 (h1.trans h2.symm)
  obtain ⟨hL, side, -⟩ := slot_place vw hact
  have f1 := (face_eats hc h0 hz he hs h2).2.1
  -- the place of an entry of the side of the ring
  have key : ∀ {i v : ℕ}, (e.after.frame.sideList s)[i]? = some v → v ∉ z.disk.boundary → ∃ k : ℕ, e.after.disk.boundary[k]? = some v ∧ k + 2 ≤ runs.length ∧
      ((e.after.frame.sideList s).length : ℤ) - i = if s = .left then (k : ℤ) else runs.length - 2 - k := by
    intro i v h3 h4
    obtain ⟨k, k1, k2⟩ := side s i v h3
    have k3 := (new k1).1 h4
    have k4 := (List.getElem?_eq_some_iff.1 h3).1
    have k5 := (List.getElem?_eq_some_iff.1 k1).1
    refine ⟨k, k1, by omega, ?_⟩
    cases s with
    | left => simp only [act0, sg, ite_true, SlotFrame.sideList] at k2 k4 hL f1 ⊢; omega
    | right => simp only [act0, sg, reduceCtorEq, ite_false, SlotFrame.sideList] at k2 k4 hL f1 ⊢; omega
  have hS' : Has S v d ↔ ((d = 0 ∧ v = e.after.frame.active) ∨ ∃ i : ℕ, (i : ℤ) + d = (e.after.frame.sideList s).length ∧ (e.after.frame.sideList s)[i]? = some v) ∧ v ∉ z.disk.boundary := by
    rw [hS]; unfold Has
    constructor
    · rintro ⟨d', rfl, h3⟩
      rw [List.mem_filter, mem_sideLabels] at h3
      refine ⟨h3.1.imp (fun h => ⟨by simp [h.1], h.2⟩) fun ⟨i, h4, h5⟩ => ⟨i, by exact_mod_cast h4, h5⟩, by simpa using h3.2⟩
    · rintro ⟨h3, h4⟩
      have hd : 0 ≤ d := by
        rcases h3 with ⟨rfl, -⟩ | ⟨i, h5, h6⟩
        · exact le_rfl
        · have := (List.getElem?_eq_some_iff.1 h6).1; omega
      refine ⟨d.toNat, Int.toNat_of_nonneg hd, ?_⟩
      rw [List.mem_filter, mem_sideLabels]
      refine ⟨h3.imp (fun h => ⟨by simp [h.1], h.2⟩) fun ⟨i, h5, h6⟩ => ⟨i, by omega, h6⟩, by simpa using h4⟩
  rw [hS']
  constructor
  · rintro ⟨⟨rfl, rfl⟩ | ⟨i, h3, h4⟩, h5⟩
    · refine ⟨_, hact, ?_, ?_⟩
      · unfold act0; split_ifs <;> omega
      · unfold act0; split_ifs <;> omega
    · obtain ⟨k, k1, k2, k3⟩ := key h4 h5
      exact ⟨k, k1, k2, by rw [← k3]; omega⟩
  · rintro ⟨k, k1, k2, rfl⟩
    have h5 := (new k1).2 (by omega)
    refine ⟨?_, h5⟩
    rcases (mem_boundary vw).1 (List.mem_of_getElem? k1) with rfl | rfl | ⟨s', i, h6⟩
    · refine .inl ⟨?_, rfl⟩
      obtain rfl := one k1 hact
      unfold act0; split_ifs <;> omega
    · exfalso
      refine h5 ?_
      rw [target_later hc hz hw]
      exact (mem_boundary (valid_state hc h0 hz)).2 (.inr (.inl rfl))
    · by_cases hs' : s' = s
      · subst hs'
        obtain ⟨k', q1, q2, q3⟩ := key h6 h5
        obtain rfl := one k1 q1
        exact .inr ⟨i, by rw [← q3]; omega, h6⟩
      · exfalso
        refine h5 ((side_old hc h0 (Nat.le_succ l) hz hw h6).1.2 ?_)
        have h7 := (face_eats hc h0 hz he hs h2).2.2.1 s' hs'
        have h8 := (List.getElem?_eq_some_iff.1 h6).1
        rw [low_succ le_rfl, low_self, sideLen_eq hz, sideLen_eq hw]
        omega

/-- **The numbers of an outer slice.** -/
theorem slice_num {i : ℕ} {r} (hi : (mosaicRequests h)[i]? = some r) (hr : P865.isRing r = true) (hv : (readMosaicPiece x P (mosaicRequests h) m i r).Valid P (mosaicRequests h) m) {c} (hc : mosaicCaller x r.address = some c)
    (h0 : 0 < (mosaicTrace x r.address).length) {z e s runs} (hz : jumpAt x P h m r.address i z e) (hs : e.step = .face s runs) (h2 : 2 ≤ runs.length) (hw : e.after.Valid) (hpe : IsPeelEvent x.2.1 z e)
    {S : List (ℕ × ℕ)} (hS : S = (sideLabels e.after.frame s).filter fun a => a.1 ∉ z.disk.boundary) {N lo hi' : ℕ} (hN : runs.length = N) (hlo : ⌊(N : ℝ) * (cuts m r).1⌋₊ = lo) (hhi : ⌊(N : ℝ) * (cuts m r).2⌋₊ = hi')
    (v : ℕ) (d : ℤ) : lo ≤ hi' ∧ hi' ≤ N ∧ (Has (chartInterface x P h m (i, true, 0)) v d ↔ ∃ d0, Has S v d0 ∧ 0 ≤ d ∧ d < hi' - lo ∧ d = if s = .left then d0 + 1 - lo else hi' - 1 - d0) ∧
      ∀ d0, Has S v d0 → 0 ≤ d0 ∧ d0 + 2 ≤ N := by
  obtain ⟨a1, a2, a3, -, a5, a6⟩ := outer_one hi hr hv hc h0 hz hs h2 hw hpe
  have hn := new_num hc h0 hz.1 hz.2 hs h2 a3 hS v
  rw [hN] at a1 a2 a5 hn
  rw [hlo] at a1 a5
  rw [hhi] at a1 a2 a5
  refine ⟨a1, a2, ⟨fun h3 => ?_, ?_⟩, fun d0 h3 => ?_⟩
  · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 (a6 v h3.lb).1
    have h4 := (a5 k d).1 ((rel_at hk).2 h3)
    have hk2 : k + 2 ≤ N := by unfold low0 at h4; split_ifs at h4 <;> omega
    refine ⟨_, (hn _).2 ⟨k, hk, hk2, rfl⟩, ?_⟩
    unfold low0 at h4; split_ifs at h4 ⊢ <;> omega
  · rintro ⟨d0, h3, h4, h5, h6⟩
    obtain ⟨k, hk, hk2, rfl⟩ := (hn _).1 h3
    refine (rel_at hk).1 ((a5 k d).2 ?_)
    unfold low0; split_ifs at h6 ⊢ <;> omega
  · obtain ⟨k, -, hk2, rfl⟩ := (hn _).1 h3
    split_ifs <;> omega
end num

end CriticalFK.P2266
