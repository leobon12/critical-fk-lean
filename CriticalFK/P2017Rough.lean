import CriticalFK.P2017Shift

/-! P2017. **Rough places are readings** (`RoughHit`), from the statement that two neighbours on the rim of a loose caller far from all readings are
neighbours, or both missing, on every firm interface (`NoBreak`). -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2017
open I01 S03 S08 P965 P873 P1893 P1920 P1649 P1988
open P1986 (Run)
open P1302 (callers childStep readsTarget)
open P1925 (Rough FirmPort Step slotAt)

/-- **Neighbours far from all readings stay neighbours on every firm interface.** -/
def NoBreak : Prop := ∀ {c : FiniteChartCode} {Q M X}, P1981.Env c Q M X → ∀ a, Loose c (X 0) a → ∀ p t t' : ℕ → ℕ,
  (∀ᶠ j in atTop, Rim (X j) a (p j) (t j) ∧ Rim (X j) a (p j + 1) (t' j)) → (∀ y, Seen c Q M X a y → ∀ᶠ j in atTop, (p j : ℤ) ≠ y j) →
  ∀ q, FirmPort c (X 0) q → ∀ᶠ j in atTop, ∃ up, Step up (chartInterface (X j) (Q j) c.key.requests (M j) q) (t j) (t' j)

section one
variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {a b : S12.Address}

theorem rim_nodup (D : Draft c P m x) (ha : a ∈ callers c) {d} (hd : mosaicCaller x a = some d) : d.originalRim.Nodup := by
  obtain ⟨c', k1, k2⟩ := whole_code D
  rw [← callers_congr k1] at ha
  obtain ⟨-, E, u, g2, -, g3⟩ := P1598.birth_data k2.1 ha hd
  rw [g3]
  exact List.nodup_rotate.2 (P656.boundary_nodup _ (caller_valid _ g2).1)

/-- What a caller may take, on its own rim of the birth. -/
theorem may_own (D : Draft c P m x) (ha : a ∈ callers c) {e} (he : mosaicCaller x a = some e) (v : ℕ) :
    P1925.May x (poolBirth x a) a v ↔ ∃ t, e.originalRim[v]? = some t ∧ P1988.May x a t := by
  obtain ⟨E, h1, h2, -⟩ := birth_of D ha he
  constructor
  · rintro ⟨d, e', t, q1, q2, q3, q4, q5⟩
    cases h1.symm.trans q1; cases he.symm.trans q2
    exact ⟨t, by rw [← h2]; exact q3, e, he, q4, q5⟩
  · rintro ⟨t, q3, e', q2, q4, q5⟩
    cases he.symm.trans q2
    exact ⟨E, e, t, h1, he, by rw [h2]; exact q3, q4, q5⟩

theorem slot_own (D : Draft c P m x) (ha : a ∈ callers c) {e} (he : mosaicCaller x a = some e) {v t : ℕ} (h : e.originalRim[v]? = some t) :
    slotAt x (poolBirth x a) v = t := by
  obtain ⟨E, h1, h2, -⟩ := birth_of D ha he
  simp only [slotAt, h1, Option.bind_some, h2, h, Option.getD_some]

/-- A birth may take all slots of its rim but the first. -/
theorem may_birth (D : Draft c P m x) (ha : a ∈ callers c) (hf : poolBirth x a = a) {v : ℕ} (h1 : 1 ≤ v) (h2 : (v : ℤ) < rimLen x a) :
    P1925.May x a a v := by
  obtain ⟨d, hd⟩ := P1981.caller D ha
  have hn := rim_nodup D ha hd
  have hl := rim_length hd
  obtain ⟨c', k1, k2⟩ := whole_code D
  have ha' := ha
  rw [← callers_congr k1] at ha'
  obtain ⟨-, E, u, g2, -⟩ := P1598.birth_data k2.1 ha' hd
  rw [hf] at g2
  cases hd.symm.trans g2
  set d := freshCaller x.2.1 E u
  have ho : d.originalRim = d.disk.boundary.rotate d.sourceIndex := rfl
  have hv : v < d.originalRim.length := by rw [ho, List.length_rotate]; omega
  refine ⟨d, d, d.originalRim[v], hd, hd, List.getElem?_eq_getElem hv, ?_, fun e => ?_⟩
  · have h9 : d.originalRim[v] ∈ d.originalRim := List.getElem_mem hv
    exact List.mem_rotate.1 (show _ ∈ d.disk.boundary.rotate d.sourceIndex from h9)
  · have hS := (caller_valid _ hd).2.2.resolve_right (by intro h; rw [ho, List.length_rotate, P656.boundary_length] at hv; omega)
    have h0 : 0 < d.originalRim.length := by omega
    have : d.originalRim[0] = d.active := by
      have hS' : d.sourceIndex < d.disk.boundary.length := by rw [P656.boundary_length]; exact hS
      have e1 : d.originalRim[0]? = some (d.disk.boundary[d.sourceIndex]) := by
        rw [ho, List.getElem?_rotate (by rw [ho, List.length_rotate] at h0; exact h0), Nat.zero_add, Nat.mod_eq_of_lt hS']
        exact List.getElem?_eq_getElem hS'
      rw [List.getElem?_eq_getElem h0] at e1
      rw [Option.some.inj e1]
      unfold FanCaller.active
      rw [List.getElem?_eq_getElem hS']; rfl
    rw [← this] at e
    have := hn.getElem_inj_iff.1 e
    omega
end one

variable {c : FiniteChartCode} {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {s : ChartScales} {a b : S12.Address} {w : ℕ → ℕ}

/-- The neighbours of a slot which a caller may take, far from all readings. -/
theorem beside (E : Firm c Q M X) (ha : a ∈ callers c) (hf : poolBirth (X 0) a ≠ a) (hw : ∀ y, Seen c Q M X a y → ∀ᶠ j in atTop, (w j : ℤ) ≠ y j) :
    ∃ d, Seen c Q M X a d ∧ ∀ᶠ j in atTop, ∃ e, mosaicCaller (X j) a = some e ∧
      (P1925.May (X j) (poolBirth (X j) a) a (w j) → ∃ p t t' : ℕ, (w j : ℤ) = p + d j ∧ Rim (X j) a p t ∧ Rim (X j) a (p + 1) t' ∧
        e.originalRim[w j]? = some t ∧ e.originalRim[w j + 1]? = some t' ∧ P1925.May (X j) (poolBirth (X j) a) a (w j + 1)) ∧
      (P1925.May (X j) (poolBirth (X j) a) a (w j + 1) → P1925.May (X j) (poolBirth (X j) a) a (w j)) := by
  obtain ⟨d, hd, hD⟩ := shift_ex E ha hf
  obtain ⟨-, U, V, hU, hV, hS⟩ := span_ex E ha hf
  refine ⟨d, hd, ?_⟩
  have aU : ∀ᶠ j in atTop, ∀ r ∈ U, (w j : ℤ) ≠ r j + d j + -1 :=
    (eventually_all_finite (List.finite_toSet _)).2 fun r hr => hw _ (P1988.seen_add (seen_plus (hU r hr) hd) (-1))
  have aV : ∀ᶠ j in atTop, ∀ r ∈ V, (w j : ℤ) ≠ r j + d j + -1 :=
    (eventually_all_finite (List.finite_toSet _)).2 fun r hr => hw _ (P1988.seen_add (seen_plus (hV r hr) hd) (-1))
  filter_upwards [hD, hS, aU, aV, hw _ (P1988.seen_add hd (-1))] with j hD ⟨h1, h2, _⟩ aU aV a0
  have D := (E.draft j).2
  obtain ⟨e, he⟩ := P1981.caller D ha
  have hn := rim_nodup D ha he
  -- a slot which may be taken, with its place
  have at' : ∀ {v}, P1925.May (X j) (poolBirth (X j) a) a v → ∃ p t : ℕ, (v : ℤ) = p + d j ∧ Rim (X j) a p t ∧ e.originalRim[v]? = some t ∧ P1988.May (X j) a t := by
    intro v hv
    obtain ⟨t, q1, q2⟩ := (may_own D ha he v).1 hv
    obtain ⟨p, hp⟩ := q2.elig.rim
    obtain ⟨e', he', u, hu, q3⟩ := hD p t hp q2.elig
    cases he.symm.trans he'
    obtain ⟨l1, l2⟩ := List.getElem?_eq_some_iff.1 q1
    obtain ⟨l3, l4⟩ := List.getElem?_eq_some_iff.1 q3
    obtain rfl := hn.getElem_inj_iff.1 (l2.trans l4.symm)
    exact ⟨p, t, hu, hp, q1, q2⟩
  -- a place which is allowed
  have back : ∀ {p v : ℕ}, (v : ℤ) = p + d j → ((∀ r ∈ U, r j ≤ p) ∧ ∀ r ∈ V, (p : ℤ) < r j) →
      ∃ t, Rim (X j) a p t ∧ e.originalRim[v]? = some t ∧ P1925.May (X j) (poolBirth (X j) a) a v := by
    intro p v hv hp
    obtain ⟨t, ht⟩ := h2 p hp
    have hm := (h1 p t ht).2 hp
    obtain ⟨e', he', u, hu, q3⟩ := hD p t ht hm.elig
    cases he.symm.trans he'
    obtain rfl : u = v := by omega
    exact ⟨t, ht, q3, (may_own D ha he u).2 ⟨t, q3, hm⟩⟩
  refine ⟨e, he, fun hm => ?_, fun hm => ?_⟩
  · obtain ⟨p, t, q1, q2, q3, q4⟩ := at' hm
    obtain ⟨g1, g2⟩ := (h1 p t q2).1 q4
    obtain ⟨t', q5, q6, q7⟩ := back (p := p + 1) (v := w j + 1) (by push_cast; omega) ⟨fun r hr => by have := g1 r hr; push_cast; omega, fun r hr => by
      have := g2 r hr; have := aV r hr; push_cast; omega⟩
    exact ⟨p, t, t', q1, q2, q5, q3, q6, q7⟩
  · obtain ⟨p, t, q1, q2, q3, q4⟩ := at' hm
    obtain ⟨g1, g2⟩ := (h1 p t q2).1 q4
    rcases p with - | p
    · exact absurd (by push_cast at q1; omega) a0
    exact (back (p := p) (v := w j) (by push_cast at q1; omega) ⟨fun r hr => by have := g1 r hr; have := aU r hr; push_cast at *; omega, fun r hr => by
      have := g2 r hr; push_cast at this; omega⟩).choose_spec.2.2

theorem loose_iff (E : Firm c Q M X) (j : ℕ) : Loose c (X j) a ↔ Loose c (X 0) a := by
  unfold Loose
  exact and_congr_right fun ha => by rw [(E.alike 0 j).birth _ ha]

theorem firm_iff (E : Firm c Q M X) (j : ℕ) {q : BoundaryPort} : FirmPort c (X j) q ↔ FirmPort c (X 0) q := by
  unfold FirmPort
  simp only [loose_iff E j]

/-- **Rough places are readings.** -/
theorem rough_hit (N : NoBreak) : RoughHit := by
  intro c Q M X s H b hb hbb w hw hR
  by_contra hH
  have E := H.firm
  have deep : ∀ a ∈ callers c, ∀ y, Seen c Q M X a y → ∀ᶠ j in atTop, (w j : ℤ) ≠ y j := fun a ha y hy => by
    by_contra h
    exact hH (hit_seen H ha hy (by simpa [Filter.Frequently] using h))
  have birth : ∀ j, ∀ a ∈ callers c, poolBirth (X j) a = poolBirth (X 0) a := fun j a ha => (E.alike 0 j).birth a ha
  have rl : ∀ j, (P1751.rimLen (X j) b : ℤ) = rimLen (X j) b := fun j => birth_rim (E.draft j).2 hb ((birth j b hb).trans hbb)
  -- the caller itself, and the callers which inherit
  have c1 : ∀ᶠ j in atTop, ∀ a ∈ callers c, poolBirth (X j) a = b → (P1925.May (X j) b a (w j) ↔ P1925.May (X j) b a (w j + 1)) := by
    refine ev_callers fun a ha => ?_
    by_cases hab : poolBirth (X 0) a = a
    · filter_upwards [deep b hb _ (.const b 0), deep b hb _ (P1988.seen_add (.rim b) (-1))] with j h1 h2 h3
      obtain rfl : a = b := by rw [← h3, birth j a ha, hab]
      have h4 := hw j; have h5 := rl j
      exact iff_of_true (may_birth (E.draft j).2 ha h3 (by omega) (by omega)) (may_birth (E.draft j).2 ha h3 (by omega) (by push_cast; omega))
    · obtain ⟨d, -, h⟩ := beside E ha hab (deep a ha)
      filter_upwards [h] with j ⟨e, he, h1, h2⟩ h3
      rw [h3] at h1 h2
      exact ⟨fun h => by obtain ⟨p, t, t', -, -, -, -, -, h⟩ := h1 h; exact h, h2⟩
  -- a loose caller with a break, infinitely often
  have c2 : ∃ a ∈ callers c, ∃ᶠ j in atTop, ∃ e, Loose c (X j) a ∧ poolBirth (X j) a = b ∧ mosaicCaller (X j) a = some e ∧ P1925.May (X j) b a (w j) ∧
      (e.disk.boundary.idxOf (slotAt (X j) b (w j + 1)) ≠ e.disk.boundary.idxOf (slotAt (X j) b (w j)) + 1 ∨
        ∃ q, FirmPort c (X j) q ∧ ∀ up, ¬ Step up (chartInterface (X j) (Q j) c.key.requests (M j) q) (slotAt (X j) b (w j)) (slotAt (X j) b (w j + 1))) := by
    by_contra h
    have h' := ev_callers fun a ha => not_frequently.1 fun hh => h ⟨a, ha, hh⟩
    obtain ⟨j, h1, h2, h3⟩ := (h'.and (c1.and (deep b hb _ (P1988.seen_add (.rim b) (-1))))).exists
    rcases hR j with h4 | ⟨a, ha, h4, h5⟩ | ⟨a, e, h4, h5⟩
    · have := hw j; have := rl j; omega
    · exact h5 (h2 a ha h4)
    · exact h1 a h4.1 ⟨e, h4, h5⟩
  obtain ⟨a, ha, c2⟩ := c2
  obtain ⟨j0, -, hl0, hb0, -⟩ := c2.exists
  have hl := (loose_iff E j0).1 hl0
  -- on a subsequence there are breaks at all stages, and the targets are sharp
  obtain ⟨φ, hφ, c3⟩ := extraction_of_frequently_atTop c2
  obtain ⟨ψ, hψ, hL⟩ := sharp_ex (run_sub H hφ)
  set χ := fun j => φ (ψ j) with hχ
  have hm : StrictMono χ := hφ.comp hψ
  have H' : Run c (fun j => Q (χ j)) (fun j => M (χ j)) (fun j => X (χ j)) s := run_sub H hm
  have E' := H'.firm
  have hl' : Loose c (X (χ 0)) a := (loose_iff E _).2 hl
  have deep' : ∀ y, Seen c (fun j => Q (χ j)) (fun j => M (χ j)) (fun j => X (χ j)) a y → ∀ᶠ j in atTop, (w (χ j) : ℤ) ≠ y j := fun y hy => by
    by_contra h
    exact hH (hit_sub (w := w) hm (hit_seen (w := fun j => w (χ j)) H' ha hy (by simpa [Filter.Frequently] using h)))
  obtain ⟨d, hd, hB⟩ := beside E' ha hl'.2.1 deep'
  have B : ∀ᶠ j in atTop, ∃ p t t' : ℕ, (w (χ j) : ℤ) = p + d j ∧ Rim (X (χ j)) a p t ∧ Rim (X (χ j)) a (p + 1) t' ∧
      slotAt (X (χ j)) b (w (χ j)) = t ∧ slotAt (X (χ j)) b (w (χ j) + 1) = t' := by
    filter_upwards [hB] with j ⟨e, he, h1, _⟩
    obtain ⟨e', g1, g2, g3, g4, -⟩ := c3 (ψ j)
    have g2 : poolBirth (X (χ j)) a = b := g2
    rw [g2] at h1
    obtain ⟨p, t, t', q1, q2, q3, q4, q5, -⟩ := h1 g4
    have D := (E.draft (χ j)).2
    exact ⟨p, t, t', q1, q2, q3, by rw [← g2]; exact slot_own D ha he q4, by rw [← g2]; exact slot_own D ha he q5⟩
  obtain ⟨p, B⟩ := B.choice
  obtain ⟨t, B⟩ := B.choice
  obtain ⟨t', B⟩ := B.choice
  have fin := N ⟨H.sep, E', hL⟩ a hl' p t t' (B.mono fun j h => ⟨h.2.1, h.2.2.1⟩) fun y hy => by
    filter_upwards [B, deep' _ (seen_plus hy hd)] with j h1 h2 h3
    exact h2 (by rw [h1.1, h3])
  have fin' : ∀ᶠ j in atTop, ∀ q ∈ chartPorts c.key.requests true ++ chartPorts c.key.requests false, FirmPort c (X (χ 0)) q →
      ∃ up, Step up (chartInterface (X (χ j)) (Q (χ j)) c.key.requests (M (χ j)) q) (t j) (t' j) :=
    (eventually_all_finite (List.finite_toSet _)).2 fun q _ => by
      by_cases hq : FirmPort c (X (χ 0)) q
      · exact (fin q hq).mono fun j h _ => h
      · exact .of_forall fun j h => absurd h hq
  obtain ⟨j, h1, h2⟩ := (B.and fin').exists
  obtain ⟨-, ⟨e, he, r1⟩, ⟨e', he', r2⟩, r3, r4⟩ := h1
  cases he.symm.trans he'
  obtain ⟨e', g1, g2, g3, g4, g5⟩ := c3 (ψ j)
  cases he.symm.trans g3
  have hn := P656.boundary_nodup _ (caller_valid _ he).1
  have ix : ∀ {p u : ℕ}, e.disk.boundary[p]? = some u → e.disk.boundary.idxOf u = p := fun {p u} h => by
    obtain ⟨l1, l2⟩ := List.getElem?_eq_some_iff.1 h
    rw [← l2]; exact hn.idxOf_getElem p l1
  change _ ∨ _ at g5
  rcases g5 with g5 | ⟨q, g5, g6⟩
  · exact g5 (by rw [show slotAt (X (φ (ψ j))) b (w (φ (ψ j)) + 1) = t' j from r4, show slotAt (X (φ (ψ j))) b (w (φ (ψ j))) = t j from r3, ix r1, ix r2])
  · obtain ⟨up, h⟩ := h2 q g5.1 ((firm_iff E' j).1 g5)
    refine g6 up ?_
    rw [show slotAt (X (φ (ψ j))) b (w (φ (ψ j)) + 1) = t' j from r4, show slotAt (X (φ (ψ j))) b (w (φ (ψ j))) = t j from r3]
    exact h

end CriticalFK.P2017
