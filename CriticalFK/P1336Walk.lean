import CriticalFK.P1336Order

/-! P1336: the history of one caller from its late stages. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical BigOperators
namespace CriticalFK.P1336
open S08 I01 S03 P872 P873 P865 P1514 P1683

/-- What holds at late stages; `sd` gives the side of each designated step. -/
structure Late (x : PalmSample) (P : ℝ) (m : MosaicMarks) (c : FiniteChartCode) (sd : ℕ → F14.Side) : Prop where
  adm : Adm x P (P1683.reqs c) m
  sit : Sit x P (P1683.reqs c) m
  clean : Clean x P (P1683.reqs c) m
  pos : ∀ (i : ℕ) (r : MosaicRequest), (P1683.reqs c)[i]? = some r → r.isJump = true → firstAt x P m (P1683.reqs c) i ≠ 0
  far : ∀ (i i' : ℕ) (r r' : MosaicRequest), (P1683.reqs c)[i]? = some r → (P1683.reqs c)[i']? = some r' → r.isJump = true →
    r'.isJump = true → r'.address = r.address → firstAt x P m (P1683.reqs c) i' + 1 ≠ firstAt x P m (P1683.reqs c) i
  side : ∀ (i : ℕ) (r : MosaicRequest), (P1683.reqs c)[i]? = some r → r.isJump = true →
    ∀ e : PeelEvent (ST1.representative x.2.1.1.1), (mosaicTrace x r.address)[firstAt x P m (P1683.reqs c) i]? = some e →
      sideOf e.step = sd i

section one
variable {x : PalmSample} {P : ℝ} {m : MosaicMarks} {c : FiniteChartCode} {sd : ℕ → F14.Side} {n : S12.Address} {N : ℕ} {I : Fin N → ℕ}

theorem Order.lt_iff (O : Order x P m c n N I) (k l : Fin N) :
    firstAt x P m (P1683.reqs c) (I l) < firstAt x P m (P1683.reqs c) (I k) ↔ (l : ℕ) < k :=
  O.mono.lt_iff_lt.trans Fin.lt_def

def opsOf (c : FiniteChartCode) (sd : ℕ → F14.Side) (I : Fin N → ℕ) : List P881.Op := List.ofFn fun k => mk c sd (I k)

theorem ops_get {k : ℕ} {o : P881.Op} : (opsOf c sd I)[k]? = some o ↔ ∃ h : k < N, mk c sd (I ⟨k, h⟩) = o := by
  unfold opsOf
  rw [List.getElem?_ofFn]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- **The lengths before the operation number `k`.** -/
theorem run_eq (L : Late x P m c sd) (O : Order x P m c n N I) {R : ℕ → Finset ℕ}
    (hR : ∀ i ∈ rings (P1683.reqs c) n, R i = ringAt x P m c n i) : ∀ k (h : k < N),
      P881.run c R (chartCoordinates c.key x P m).Y (opsOf c sd I) (ln x n 0) k = ln x n (firstAt x P m (P1683.reqs c) (I ⟨k, h⟩)) ∧
      P881.run c R (chartCoordinates c.key x P m).Y (opsOf c sd I) (ln x n 0) (k + 1) = ln x n (lastAt x P m (P1683.reqs c) (I ⟨k, h⟩)) := by
  have next : ∀ k (h : k < N),
      P881.run c R (chartCoordinates c.key x P m).Y (opsOf c sd I) (ln x n 0) k = ln x n (firstAt x P m (P1683.reqs c) (I ⟨k, h⟩)) →
      P881.run c R (chartCoordinates c.key x P m).Y (opsOf c sd I) (ln x n 0) (k + 1) = ln x n (lastAt x P m (P1683.reqs c) (I ⟨k, h⟩)) := by
    intro k h hk
    obtain ⟨r, hr⟩ := O.mem ⟨k, h⟩
    simp only [P881.run, ops_get.2 ⟨h, rfl⟩, hk]
    exact step_eq L.adm hr (fun h1 => hR _ (mem_rings.2 ⟨r, hr.1, h1, hr.2.1⟩)) fun h1 e he =>
      L.side _ r hr.1 h1 e (hr.2.1 ▸ he)
  intro k
  induction k with
  | zero =>
    intro h
    suffices h0 : firstAt x P m (P1683.reqs c) (I ⟨0, h⟩) = 0 by
      have h1 : P881.run c R (chartCoordinates c.key x P m).Y (opsOf c sd I) (ln x n 0) 0 = ln x n (firstAt x P m (P1683.reqs c) (I ⟨0, h⟩)) := by
        rw [h0]; rfl
      exact ⟨h1, next 0 h h1⟩
    by_contra h0
    obtain ⟨r, hr⟩ := O.mem ⟨0, h⟩
    obtain ⟨l, hl, -⟩ := O.seam L.adm L.sit (pred L.adm L.sit L.clean (.inl hr) (Nat.pos_of_ne_zero h0)) (O.lt_iff ⟨0, h⟩) (Nat.zero_le _)
    exact absurd hl (by dsimp only; omega)
  | succ k ih =>
    intro h
    obtain ⟨-, h2⟩ := ih (by omega)
    have hlt := (O.lt_iff ⟨k + 1, h⟩ ⟨k, by omega⟩).2 (Nat.lt_succ_self k)
    obtain ⟨r, hr⟩ := O.mem ⟨k + 1, h⟩
    obtain ⟨⟨l, hN⟩, hl, he⟩ := O.seam L.adm L.sit (pred L.adm L.sit L.clean (.inl hr) (by omega)) (O.lt_iff ⟨k + 1, h⟩) h.le
    obtain rfl : k = l := by dsimp only at hl; omega
    rw [he] at h2
    exact ⟨h2, next _ h h2⟩

/-- **The lengths after all operations are those of the terminal.** -/
theorem run_end (L : Late x P m c sd) (O : Order x P m c n N I) {R : ℕ → Finset ℕ}
    (hR : ∀ i ∈ rings (P1683.reqs c) n, R i = ringAt x P m c n i) {i t} (hi : (P1683.reqs c)[i]? = some (.terminal n t))
    (h0 : 0 < firstAt x P m (P1683.reqs c) i) :
    P881.run c R (chartCoordinates c.key x P m).Y (opsOf c sd I) (ln x n 0) N = ln x n (firstAt x P m (P1683.reqs c) i) := by
  obtain ⟨l, hl, he⟩ := O.seam L.adm L.sit (pred L.adm L.sit L.clean (.inr ⟨t, hi, rfl⟩) h0) (k := N) (fun l => by
    obtain ⟨r, hr⟩ := O.mem l
    have h1 := moves_lt L.adm hr
    have h2 := before_terminal L.adm hr hi
    exact ⟨fun _ => l.2, fun _ => by omega⟩) le_rfl
  rw [← he, ← (run_eq L O hR l l.2).2, ← hl]
end one

section all
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {c : FiniteChartCode} {z : Ω × MosaicMarks} {sd : ℕ → F14.Side}
  {x0 : PalmSample} {P0 : ℝ}

theorem number_eq {i r} (hi : (P1683.reqs c)[i]? = some r) (j : ℕ) : P881.obsAt p z (P881.stepNumber c i) j =
    firstAt (p.finite j z.1) (p.scale j) z.2 (P1683.reqs c) i := by
  unfold P881.obsAt P881.stepNumber
  rw [piece_get hi, firstAt_eq hi]; rfl

/-- The ring of a slice, read at one stage. -/
theorem ring_eq (H : ∀ᶠ j in atTop, Same x0 P0 (p.finite j z.1) (p.scale j) (P1683.reqs c) z.2) {n : S12.Address} {i : ℕ}
    (hi : i ∈ rings (P1683.reqs c) n) : P881.ringOf p c z i = ringAt x0 P0 z.2 c n i := by
  obtain ⟨r, hr, h1, h2⟩ := mem_rings.1 hi
  have plain : ∀ {r : MosaicRequest}, isRing r = true ↔ r.isChunk = true ∧ P881.isCentral r = false := by
    intro r; cases r <;> simp [isRing, MosaicRequest.isChunk, P881.isCentral]
  have lab : ∀ {k s}, (P1683.reqs c)[k]? = some s → isRing s = true → s.address = n → IsLab (P1683.reqs c) n (.first k) :=
    fun hk hs ha => ⟨_, hk, ha, .inr (.inl (ring_jump hs).1)⟩
  have hn : Named (P1683.reqs c) n := h2 ▸ named_of_occurs (occurs_of hr (ring_jump h1).2)
  ext k
  constructor
  · intro hk
    obtain ⟨-, r1, r', a1, a2, -, a4, a5, a6⟩ := Finset.mem_filter.1 hk
    obtain rfl := Option.some.inj (hr.symm.trans a1)
    obtain ⟨b1, b2⟩ := a6 (plain.1 h1).2
    have hr' : isRing r' = true := plain.2 ⟨a4, a5 ▸ (plain.1 h1).2⟩
    refine Finset.mem_filter.2 ⟨mem_rings.2 ⟨r', a2, hr', b1 ▸ h2⟩, ?_⟩
    obtain ⟨j, hj, E⟩ := (b2.and H).exists
    rw [number_eq a1, number_eq a2] at hj
    exact (E.eq hn (lab a2 hr' (b1 ▸ h2)) (lab hr h1 h2)).2 (Int.ofNat_inj.1 hj).symm
  · intro hk
    obtain ⟨hk, he⟩ := Finset.mem_filter.1 hk
    obtain ⟨r', a2, hr', ha⟩ := mem_rings.1 hk
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (List.getElem?_eq_some_iff.mp a2).1, r, r', hr, a2, (plain.1 h1).1, (plain.1 hr').1,
      (plain.1 h1).2.trans (plain.1 hr').2.symm, fun _ => ⟨h2.trans ha.symm, H.mono fun j E => ?_⟩⟩
    rw [number_eq hr, number_eq a2]
    exact congrArg Nat.cast ((E.eq hn (lab a2 hr' ha) (lab hr h1 h2)).1 he).symm

/-- The requests of one operation are the pieces which begin at its step. -/
theorem index_iff (A : Adm x0 P0 (P1683.reqs c) z.2) (S : Sit x0 P0 (P1683.reqs c) z.2) {n : S12.Address}
    (hR : ∀ i ∈ rings (P1683.reqs c) n, P881.ringOf p c z i = ringAt x0 P0 z.2 c n i) {i k : ℕ} {r : MosaicRequest}
    (h : Moves (P1683.reqs c) n k r) : i ∈ (mk c sd k).index (P881.ringOf p c z) ↔
      (∃ r', Moves (P1683.reqs c) n i r') ∧ firstAt x0 P0 z.2 (P1683.reqs c) i = firstAt x0 P0 z.2 (P1683.reqs c) k := by
  obtain ⟨hk, ha, hm⟩ := id h
  by_cases hr : isRing r = true
  · have h1 : (mk c sd k).index (P881.ringOf p c z) = ringAt x0 P0 z.2 c n k := by
      rw [← hR k (mem_rings.2 ⟨r, hk, hr, ha⟩)]
      unfold mk; rw [hk]
      cases r <;> first | rfl | simp [isRing] at hr
    rw [h1]
    unfold ringAt
    rw [Finset.mem_filter]
    refine and_congr_left fun he => ⟨fun hi => ?_, fun ⟨r', hr'⟩ => ?_⟩
    · obtain ⟨r', q1, q2, q3⟩ := mem_rings.1 hi
      exact ⟨r', q1, q3, .inr (ring_jump q2).1⟩
    · by_cases hik : i = k
      · rw [hik]; exact mem_rings.2 ⟨r, hk, hr, ha⟩
      · exact mem_rings.2 ⟨r', hr'.1, (both_rings A S hr' h hik he).1, hr'.2.1⟩
  · have h1 : (mk c sd k).index (P881.ringOf p c z) = {k} := by
      unfold mk; rw [hk]
      cases r <;> first | rfl | exact absurd rfl hr | (exfalso; simp [MosaicRequest.isSweep, MosaicRequest.isJump] at hm)
    rw [h1, Finset.mem_singleton]
    refine ⟨by rintro rfl; exact ⟨⟨r, hk, ha, hm⟩, rfl⟩, fun ⟨⟨r', hr'⟩, he⟩ => ?_⟩
    by_contra hik
    exact hr (both_rings A S hr' h hik he).2

/-- **The history of a caller.** -/
theorem walk_of (L : Late x0 P0 z.2 c sd) (H : ∀ᶠ j in atTop, Late (p.finite j z.1) (p.scale j) z.2 c sd ∧
    Same x0 P0 (p.finite j z.1) (p.scale j) (P1683.reqs c) z.2) (a : S12.Address) : ∃ ops, P881.Walk p c z a ops := by
  obtain ⟨N, I, O⟩ := order_exists x0 P0 z.2 c a
  have hR : ∀ i ∈ rings (P1683.reqs c) a, P881.ringOf p c z i = ringAt x0 P0 z.2 c a i := fun i hi =>
    ring_eq (H.mono fun _ h => h.2) hi
  have hR' : ∀ {j}, Same x0 P0 (p.finite j z.1) (p.scale j) (P1683.reqs c) z.2 → ∀ i ∈ rings (P1683.reqs c) a,
      P881.ringOf p c z i = ringAt (p.finite j z.1) (p.scale j) z.2 c a i := fun {j} E i hi =>
    ring_eq (H.mono fun _ h n hn u w hu hw => (E n hn u w hu hw).symm.trans (h.2 n hn u w hu hw)) hi
  have idx : ∀ {i : ℕ} (k : Fin N), i ∈ (mk c sd (I k)).index (P881.ringOf p c z) ↔ (∃ r', Moves (P1683.reqs c) a i r') ∧
      firstAt x0 P0 z.2 (P1683.reqs c) i = firstAt x0 P0 z.2 (P1683.reqs c) (I k) := fun k => by
    obtain ⟨r, hr⟩ := O.mem k
    exact index_iff L.adm L.sit hR hr
  have jump : ∀ {k : Fin N} {r}, Moves (P1683.reqs c) a (I k) r → ((mk c sd (I k)).isJump → r.isJump = true) ∧
      (r.isJump = false → mk c sd (I k) = .sweep (I k)) := by
    rintro k r ⟨h1, -, h2⟩
    unfold mk; rw [h1]
    cases r <;> simp_all [MosaicRequest.isJump, MosaicRequest.isSweep, P881.Op.isJump]
  have hlen : (opsOf c sd I).length = N := by simp [opsOf]
  refine ⟨opsOf c sd I, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro o ho
    obtain ⟨k, hk⟩ := List.getElem?_of_mem ho
    obtain ⟨h, rfl⟩ := ops_get.1 hk
    obtain ⟨r, h1, h2, h3⟩ := O.mem ⟨k, h⟩
    unfold mk; rw [h1]
    cases r <;> simp only [MosaicRequest.address] at h2 <;>
      first
      | (exfalso; simp [MosaicRequest.isJump, MosaicRequest.isSweep] at h3; done)
      | (subst h2; first | exact ⟨_, _, h1⟩ | exact ⟨_, h1⟩ | exact ⟨_, h1, rfl, rfl, rfl⟩)
  · intro n n' o o' i ho ho' hi hi'
    obtain ⟨h, rfl⟩ := ops_get.1 ho
    obtain ⟨h', rfl⟩ := ops_get.1 ho'
    have := O.mono.injective (((idx _).1 hi).2.symm.trans ((idx _).1 hi').2)
    exact congrArg Fin.val this
  · intro i r hi ha hk
    have hm : Moves (P1683.reqs c) a i r := ⟨hi, ha, hk.symm⟩
    obtain ⟨k, hk⟩ := O.all i r hm
    exact ⟨k, _, ops_get.2 ⟨k.2, rfl⟩, (idx k).2 ⟨⟨r, hm⟩, hk⟩⟩
  · intro n o ho hj
    obtain ⟨h, rfl⟩ := ops_get.1 ho
    obtain ⟨r, hr⟩ := O.mem ⟨n, h⟩
    have hj := (jump hr).1 hj
    obtain ⟨l, hl, he⟩ := O.seam L.adm L.sit (pred L.adm L.sit L.clean (.inl hr) (Nat.pos_of_ne_zero (L.pos _ r hr.1 hj)))
      (O.lt_iff ⟨n, h⟩) h.le
    obtain ⟨r', hr'⟩ := O.mem l
    refine ⟨l, I l, hl, ops_get.2 ⟨l.2, (jump hr').2 ?_⟩⟩
    by_contra hj'
    have hj' : r'.isJump = true := by simpa using hj'
    obtain ⟨-, -, -, -, -, -, -, -, h3⟩ := jump_data L.adm hr'.1 hr'.2.1 hj'
    exact L.far _ _ r r' hr.1 hr'.1 hj hj' (hr'.2.1.trans hr.2.1.symm) (h3.symm.trans he)
  · intro n o ho i hi
    obtain ⟨h, rfl⟩ := ops_get.1 ho
    obtain ⟨⟨r, hr⟩, he⟩ := (idx _).1 hi
    obtain ⟨r', hr'⟩ := O.mem ⟨n, h⟩
    filter_upwards [H] with j ⟨Lj, E⟩
    have he' := (E.eq (works_named (moves_works hr)) (u := .first i) (w := .first (I ⟨n, h⟩)) ⟨r, moves_works hr⟩ ⟨r', moves_works hr'⟩).1 he
    obtain ⟨e1, e2⟩ := ends_eq Lj.adm hr
    obtain ⟨r1, r2⟩ := run_eq Lj (O.same E) (hR' E) n h
    refine ⟨e1.trans ((congrArg _ he').trans r1.symm), e2.trans ((congrArg _ (last_same Lj.adm Lj.sit hr hr' he')).trans r2.symm)⟩
  · intro i t hi ht
    filter_upwards [H] with j ⟨Lj, E⟩
    have h0 : 0 < firstAt (p.finite j z.1) (p.scale j) z.2 (P1683.reqs c) i := by
      have hv : _ ∧ (t ≠ .start → 0 < _) := (Lj.adm.valid i _ hi).2.2.2
      rw [firstAt_eq hi]; exact hv.2 ht
    have hrun := run_end Lj (O.same E) (hR' E) hi h0
    obtain ⟨e1, e2⟩ := terminal_eq (x := p.finite j z.1) (P := p.scale j) (m := z.2) hi
    rw [hlen]
    refine ⟨e1.trans hrun.symm, e2.trans hrun.symm, (size_eq Lj.adm Lj.sit hi h0).trans ?_⟩
    rw [← hrun]; rfl
end all

end CriticalFK.P1336
