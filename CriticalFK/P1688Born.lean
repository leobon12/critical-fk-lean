import CriticalFK.P1688Obst
import CriticalFK.P1686Count
import CriticalFK.P1647Chain
import CriticalFK.P1648New
import CriticalFK.P964Pool

/-! P1688: the birth of a mark of a chart: it is a complete birth above a piece which works; its rim has no common slot with the rim of another
birth of at most the same depth. One sample. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1688
open I01 S08 S03 P799 P872 P873 P865 P1514

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- What is used of the birth `b` of a mark; `r0` is a piece which works at `b` or below. -/
structure Born (x : PalmSample) (q : MosaicRequests) (b : S12.Address) : Prop where
  birth : Birth x b
  inj : ∀ c, mosaicCaller x b = some c → Function.Injective c.disk.dart
  eater : ∃ (j0 : ℕ) (r0 : MosaicRequest), q[j0]? = some r0 ∧ ¬ IsCentral r0 ∧ (∀ a, r0 ≠ .fresh a) ∧ Under b r0.address

theorem Born.occurs {q : MosaicRequests} {b : S12.Address} (B : Born x q b) : Occurs q b := by
  obtain ⟨j, r, hj, h1, -, h3⟩ := B.eater
  exact (occurs_of hj h1).up h3

theorem fresh_shape {b : S12.Address} {c} (hc : mosaicCaller x b = some c) (hf : c.fresh = true) : ∃ D pos, c = freshCaller x.2.1 D pos := by
  rcases (P964.clear_mosaic b hc).shape with h | h
  · exact h.2
  · rw [hf] at h; exact absurd h.1 (by decide)

/-- The marks of the code are read at the births of pools of callers with requests. -/
theorem mark_from {c : FiniteChartCode} (hx : c.Realized x P m) {k : BirthMark} (hk : k ∈ c.key.marks) :
    ∃ r ∈ mosaicRequests c.key.requests, ¬ IsCentral r ∧ k.1 = poolBirth x r.address := by
  have e : c.key = chartKey x c.key.requests := (congrArg FiniteChartCode.key hx.2).symm
  have e' : c.key.marks = chartMarkKeys x c.key.requests := congrArg SlotChartKey.marks e
  rw [e'] at hk
  obtain ⟨r, hr, hk⟩ := List.mem_flatMap.1 (List.mem_dedup.1 hk)
  have use : k ∈ callerMarkKeys x r.address → k.1 = poolBirth x r.address := by
    intro hk
    unfold callerMarkKeys at hk
    rcases List.mem_cons.1 hk with rfl | hk
    · rfl
    · obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hk)
      rfl
  split at hk
  · simp at hk
  · simp at hk
  · next h1 h2 => exact ⟨r, hr, fun ⟨t, u, h⟩ => h2 t u h, use hk⟩

theorem marks_nodup {c : FiniteChartCode} (hx : c.Realized x P m) : c.key.marks.Nodup := by
  have e : c.key = chartKey x c.key.requests := (congrArg FiniteChartCode.key hx.2).symm
  have e' : c.key.marks = chartMarkKeys x c.key.requests := congrArg SlotChartKey.marks e
  rw [e']; exact List.nodup_dedup _

/-- **The birth of a mark.** -/
theorem mark_born {c : FiniteChartCode} (hx : c.Realized x P m) {k : BirthMark} (hk : k ∈ c.key.marks) :
    Born x (mosaicRequests c.key.requests) k.1 := by
  obtain ⟨r, hr, hcen, hb⟩ := mark_from hx hk
  have A := fine_of hx.1
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
  have hv := A.valid i r hi
  obtain ⟨c0, hc0⟩ : ∃ c0, mosaicCaller x r.address = some c0 := by
    by_cases hf : ∃ a, r = .fresh a
    · obtain ⟨a, rfl⟩ := hf
      obtain ⟨c0, h0, -⟩ := hv.2.2.2
      exact ⟨c0, h0⟩
    · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hv.2.1
      by_cases hj : r.isJump = true
      · obtain ⟨z, e, hz, -⟩ := jump_before hi hj hv
        exact P1118.caller_of_state hz
      cases r with
      | fresh a => exact (hf ⟨a, rfl⟩).elim
      | central a b => exact (hcen ⟨a, b, rfl⟩).elim
      | sweep a t u => exact P1118.caller_of_state (show mosaicState x a (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.sweep a t u)).first = some z from hz)
      | terminal a t => exact P1118.caller_of_state (show mosaicState x a (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.terminal a t)).first = some z from hz)
      | _ => exact (hj rfl).elim
  obtain ⟨j0, r0, hj0, h1, h2, h3⟩ : ∃ (j0 : ℕ) (r0 : MosaicRequest), (mosaicRequests c.key.requests)[j0]? = some r0 ∧ ¬ IsCentral r0 ∧ (∀ a, r0 ≠ .fresh a) ∧
      r0.address = r.address := by
    by_cases hf : ∃ a, r = .fresh a
    · obtain ⟨a, rfl⟩ := hf
      obtain ⟨c0, -, -, -, -, r', h1, h2, h3, -, h4⟩ := hv.2.2.2
      obtain ⟨j, hj⟩ := List.getElem?_of_mem h1
      refine ⟨j, r', hj, fun ⟨t, u, h⟩ => h4 t u h, fun a' h => h3 ?_, h2⟩
      subst h; exact congrArg _ h2
    · exact ⟨i, r, hi, hcen, fun a h => hf ⟨a, h⟩, rfl⟩
  have pre : ∀ i ≤ r.address.length, ∀ j ≤ r.address.length, ∀ c' d', mosaicCaller x (r.address.take i) = some c' →
      mosaicCaller x (r.address.take j) = some d' → c'.disk.key = d'.disk.key → r.address.take i = r.address.take j :=
    hx.1.2.2.2.2.2.2.2.2.2 r hr r hr
  obtain ⟨J, d, hJ, hd, hk1, hk2, -⟩ := P964.last_fresh r.address hc0
  have hb' : k.1 = r.address.take J := hb.trans (P964.poolBirth_eq hc0 pre hJ)
  have hdf : d.fresh = true := by have := hJ.fresh; rw [hd] at this; simpa using this
  have hlen : (r.address.take J).length = J := by rw [List.length_take]; exact min_eq_left hJ.le
  rw [hb']
  refine ⟨⟨d, hd, fresh_shape hd hdf, fun j hj d' hd' hkey => ?_⟩, fun c' hc' => (P964.clear_mosaic _ hc').inj, j0, r0, hj0, h1, h2, ?_⟩
  · rw [hlen] at hj
    rw [List.take_take, min_eq_left hj.le] at hd'
    obtain ⟨I, b', k1, k2, k3, k4, -⟩ := P964.last_fresh _ hd'
    have hI : I ≤ j := k1.le.trans (by simp)
    rw [List.take_take, min_eq_left hI] at k2
    have := congrArg List.length (pre I (by have := hJ.le; omega) J hJ.le _ _ k2 hd (by rw [← k3, ← k4, hkey]))
    simp only [List.length_take] at this
    have := hJ.le
    omega
  · rw [h3]
    by_cases h0 : r.address.take J = []
    · rw [h0]
      rcases under_root r.address with h | h
      · exact h
      · exfalso
        have hl := h.length
        simp only [List.length_cons, List.length_nil, zero_add] at hl
        have hJ0 : J = 0 := by
          have := congrArg List.length h0
          simp only [List.length_take, List.length_nil] at this
          omega
        have h5 := hJ.old 1 (by omega) hl.1
        rw [hl.2] at h5
        obtain ⟨pair, hp⟩ := cut_of hc0
        rw [show mosaicCaller x [0] = some (freshCaller x.2.1 pair.2 true) by simp [mosaicCaller, hp, descendMosaicCaller]] at h5
        exact absurd h5 (by simp [freshCaller])
    · have := P1514.under_append h0 (r.address.drop J)
      rwa [List.take_append_drop] at this

theorem under_between {b n : S12.Address} (h : Under b n) {J : ℕ} (hJ : b.length ≤ J) : Under b (n.take J) := by
  induction h with
  | refl => rw [List.take_of_length_le hJ]; exact .refl
  | @tail u w hu hw ih =>
    obtain ⟨s, rfl⟩ := hw
    obtain ⟨q1, q2⟩ := P1311.child_take u s
    rcases Nat.lt_or_ge u.length J with h | h
    · rw [List.take_of_length_le (by omega)]; exact hu.tail ⟨s, rfl⟩
    · have : (child u s).take J = u.take J := by conv_rhs => rw [← q2, List.take_take, min_eq_left h]
      rw [this]; exact ih

theorem under_rest {b n : S12.Address} (h : Under b n) {J : ℕ} (hJ : b.length ≤ J) : Under (n.take J) n := by
  induction h with
  | refl => rw [List.take_of_length_le hJ]; exact .refl
  | @tail u w hu hw ih =>
    obtain ⟨s, rfl⟩ := hw
    obtain ⟨q1, q2⟩ := P1311.child_take u s
    rcases Nat.lt_or_ge u.length J with h | h
    · rw [List.take_of_length_le (by omega)]; exact .refl
    · have : (child u s).take J = u.take J := by conv_rhs => rw [← q2, List.take_take, min_eq_left h]
      rw [this]; exact ih.tail ⟨s, rfl⟩

/-- **No common slot of two births.** -/
theorem rims_apart {q : MosaicRequests} (S : Sit x P q m) (U : Unique x q) {b b' : S12.Address} (B : Born x q b) (B' : Born x q b') (hne : b ≠ b')
    (hle : b'.length ≤ b.length) {v : ℕ} (hv : v ∈ rimOf x b) : v ∉ rimOf x b' := by
  intro hv'
  obtain ⟨c, hc, hf, -⟩ := B.birth
  obtain ⟨c', hc', ⟨D', pos', rfl⟩, -⟩ := B'.birth
  have e : rimOf x b = c.disk.boundary := by unfold rimOf; rw [hc]; rfl
  have e' : rimOf x b' = D'.boundary := by unfold rimOf; rw [hc']; rfl
  rw [e] at hv; rw [e'] at hv'
  have hN := named_of_occurs B.occurs
  have hN' := named_of_occurs B'.occurs
  have dart : ∀ {n c}, mosaicCaller x n = some c → ∀ {v}, v ∈ c.disk.boundary → ∃ d ∈ nameDarts x n, sideNumber d = v := by
    intro n c hc v hv
    obtain ⟨d, h1, h2⟩ := P1647.slot_of hv
    exact ⟨d, by rw [nameDarts_eq hc]; exact h1, h2⟩
  rcases nest S (births_of S U) hN' hN with h | ⟨s, h⟩ | ⟨s, h⟩ | h
  · exact hne h.symm
  rotate_left
  · have := h.length.1; rw [child_length] at this; omega
  · obtain ⟨d, h1, h2⟩ := dart hc hv
    obtain ⟨d', h1', h2'⟩ := dart hc' hv'
    obtain rfl := P656.sideNumber_injective (h2.trans h2'.symm)
    exact Set.disjoint_left.mp h h1' h1
  -- `b` is a child of a caller `n` at or below `b'`
  obtain ⟨n, s, rfl, hu⟩ : ∃ n s, b = child n s ∧ Under b' n := by
    rcases Relation.ReflTransGen.cases_tail (Relation.ReflTransGen.trans (.single ⟨s, rfl⟩) h) with h | ⟨n, h1, ⟨s', rfl⟩⟩
    · exact (hne h).elim
    · exact ⟨n, s', rfl, h1⟩
  have O : ∀ {n cn}, Under b' n → mosaicCaller x n = some cn → OldBoundary D'.boundary cn.disk := fun hu hn =>
    P1648.old_down hc' (oldBoundary_of_subset (B'.inj _ hc') fun t ht => ht) hu hn
  obtain ⟨cn, ev, hcn, he, rfl, -⟩ := P1648.birth_call hc
  obtain ⟨z, hz, hpe, -⟩ := step_data hcn he
  have O1 := P1648.old_run hcn (O hu hcn) hz
  rw [P505.detachedCaller_disk] at hv
  cases hs : ev.step with
  | face s runs => exact P961.face_child_new hpe O1 hs v hv hv'
  | bridge s j =>
    have down : ∀ {n0 c0}, Under b' n0 → Under n0 n → mosaicCaller x n0 = some c0 → v ∈ c0.disk.boundary := by
      intro n0 c0 h1 h2 h0
      refine P1647.old_mem (O h1 h0) hv' ?_
      obtain ⟨d, h3, h4⟩ := P1647.slot_of hv
      obtain ⟨z', -, h5, -, h6, -⟩ := child_at hcn he h3
      obtain ⟨c1, hc1, hsub⟩ := under_some h2 hcn
      cases h0.symm.trans hc1
      have h7 := hsub (st_sub hcn _ ⟨z', h5, h6⟩)
      rw [nameDarts_eq h0] at h7
      exact ⟨d, h7, h4⟩
    obtain ⟨J, d, hJ, hd, -, -, hrim⟩ := P964.last_fresh n hcn
    have hlJ : b'.length ≤ J := by
      by_contra hlt
      have h1 := hJ.old b'.length (by omega) hu.length.1
      rw [hu.length.2, hc'] at h1
      exact absurd h1 (by simp [freshCaller])
    have h1 := down (under_between hu hlJ) (under_rest hu hlJ) hd
    have hdf : d.fresh = true := by have := hJ.fresh; rw [hd] at this; simpa using this
    obtain ⟨D2, pos2, rfl⟩ := fresh_shape hd hdf
    have h2 : v ∈ cn.originalRim := by rw [hrim]; exact List.mem_rotate.2 h1
    have h3 : v ∈ cn.eligible := ((P964.clear_mosaic n hcn).el v).2 ⟨h2, down hu .refl hcn⟩
    have h4 : (detachedCaller x.2.1 cn ev).fresh = false := by
      unfold detachedCaller
      rw [hs]
      dsimp only
      rw [ite_eq_right (List.ne_nil_of_mem (List.mem_filter.2 ⟨h3, by simpa using hv⟩))]
    obtain ⟨D, pos, h5⟩ := hf
    rw [h5] at h4
    cases h4

end CriticalFK.P1688
