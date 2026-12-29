import CriticalFK.P1738Count

/-! P1738: **no own relation at one admissible sample.** The item which ends last is no sweep; a bridge or a whole ring is alone at its jump; of the slices of one
ring only the one which stops at the end of the ring is read, and the others are excluded by their marks. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1738
open I01 S08 P965 P1645 P1681 P1682

variable {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks} {n : S12.Address} {V : F14.Side → MosaicTime → MosaicTime → ℝ}

/-- A bridge and a ring do not have the same jump. -/
theorem bridge_ring (A : P865.Fine x P (mosaicRequests h) m) {i i' : ℕ} {ε r'} (hr : (mosaicRequests h)[i]? = some (.bridge n ε))
    (hr' : (mosaicRequests h)[i']? = some r') (ha' : r'.address = n) (hk : P865.isRing r' = true)
    (he : base x P h m n (.beforeJump i) = base x P h m n (.beforeJump i')) : False := by
  obtain ⟨e, s, j, h1, h2⟩ := bridge_info A hr
  obtain ⟨e', s', runs, h1', h2', -⟩ := ring_info A hr' ha' hk
  have he : requestStep x P (mosaicRequests h) m n (.beforeJump i) = requestStep x P (mosaicRequests h) m n (.beforeJump i') := he
  rw [← he, h1] at h1'
  cases h1'
  rw [h2] at h2'; cases h2'

/-- Two ring requests with one jump: disjoint slices of one ring, none of them empty. -/
theorem two_rings (A : P865.Fine x P (mosaicRequests h) m) {i i' : ℕ} {r r'} (hr : (mosaicRequests h)[i]? = some r)
    (hr' : (mosaicRequests h)[i']? = some r') (ha : r.address = n) (ha' : r'.address = n) (hk : P865.isRing r = true) (hk' : P865.isRing r' = true) (hne : i ≠ i')
    (he : base x P h m n (.beforeJump i) = base x P h m n (.beforeJump i')) :
    ¬ (∃ ε, r = .face n ε) ∧ ∀ ε t ε' t', ¬ (r = .chunk n ε t .stop ∧ r' = .chunk n ε' t' .stop) := by
  obtain ⟨e, s, runs, h1, h2, h3, h4, h5⟩ := ring_info A hr ha hk
  obtain ⟨e', s', runs', h1', h2', h3', h4', -⟩ := ring_info A hr' ha' hk'
  have he : requestStep x P (mosaicRequests h) m n (.beforeJump i) = requestStep x P (mosaicRequests h) m n (.beforeJump i') := he
  have hj : r.isJump = true := by cases r <;> first | rfl | cases hk
  have hj' : r'.isJump = true := by cases r' <;> first | rfl | cases hk'
  have e1 : runs = runs' := by
    rw [← he, h1] at h1'
    cases h1'
    rw [h2] at h2'; cases h2'; rfl
  subst e1
  obtain ⟨f1, f2, -⟩ := jump_step hr ha hj (A.valid _ _ hr)
  obtain ⟨g1, g2, -⟩ := jump_step hr' ha' hj' (A.valid _ _ hr')
  have h6 := apart_own A hr hr' hne (ha.trans ha'.symm) (.inl hj) (.inl hj')
  refine ⟨fun h7 => ?_, ?_⟩
  · obtain ⟨h8, h9⟩ := h5 h7
    omega
  · rintro ε t ε' t' ⟨rfl, rfl⟩
    have k1 := (slice_cut A hr (.inl ⟨n, ε, rfl⟩)).2.1
    have k2 := (slice_cut A hr' (.inl ⟨n, ε', rfl⟩)).2.1
    rw [cut_stop] at k1 k2
    have k3 : ringLen x P h m i = ringLen x P h m i' := by unfold ringLen; simp only [hr, hr', he]
    omega

theorem ring_cases {r : MosaicRequest} (hk : P865.isRing r = true) (ha : r.address = n) : (∃ ε, r = .face n ε) ∨ ∃ ε t u, r = .chunk n ε t u := by
  cases r <;> first | (cases hk; done) | (cases ha; first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, _, _, rfl⟩)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {z : Ω × MosaicMarks} {l : List (ℤ × Item)} {c : F14.Side → ℤ} {d : ℤ}

/-- The last item is no slice which stops at the end of its ring. -/
theorem last_stop (S : Snap x P h m n V) (hl : (l.map Prod.snd).Nodup) (hok : ∀ q ∈ l, q.2.Ok p z h)
    (hG : ∀ s X, X ≠ 0 → hit V s X (own h n c l) = if X = V s .start .start then d else 0) {e : ℤ} {i : ℕ} {ε t}
    (L : Last x P h m n l (e, .ring i)) (hr : (mosaicRequests h)[i]? = some (.chunk n ε t .stop)) : False := by
  have A := P865.fine_of S.adm
  have h0 := last_jump S hl hok hG L (i := i) ⟨hr, rfl, .inr ⟨rfl, rfl⟩⟩ fun q _ _ i' r' H' hi hb => by
    obtain ⟨hr', ha', ⟨-, ε', rfl⟩ | ⟨hy, hk'⟩⟩ := H'
    · exact (bridge_ring A hr' hr rfl rfl hb).elim
    · rcases ring_cases hk' ha' with hf | ⟨ε', t', u', rfl⟩
      · exact absurd hf (two_rings A hr' hr ha' rfl hk' rfl hi hb).1
      · have h1 : u' ≠ .stop := by
          rintro rfl
          exact (two_rings A hr' hr ha' rfl hk' rfl hi hb).2 ε' t' ε t ⟨rfl, rfl⟩
        rw [hy]
        simp only [after, hr', stopCoeff, ite_eq_right h1, ite_eq_right (slice_ends A hr' (.inl ⟨n, ε', rfl⟩)).1, sub_self, mul_zero]
  simp only [after, hr, stopCoeff, ite_true, ite_eq_right (slice_ends A hr (.inl ⟨n, ε, rfl⟩)).1, sub_zero, mul_one] at h0
  exact L.ne h0

/-- **No own relation.** -/
theorem snap_own (S : Snap x P h m n V) (hl : (l.map Prod.snd).Nodup) (hok : ∀ q ∈ l, q.2.Ok p z h) (hk : ∀ k, markCoeff h l k = 0)
    (hG : ∀ s X, X ≠ 0 → hit V s X (own h n c l) = if X = V s .start .start then d else 0) : (∀ q ∈ l, q.2.On h n → q.1 = 0) ∧ c .left = c .right := by
  have A := P865.fine_of S.adm
  have first : ∀ q ∈ l, q.2.On h n → q.1 = 0 := by
    by_contra hno
    push Not at hno
    obtain ⟨q₁, m1, m2, m3⟩ := hno
    obtain ⟨⟨e, y⟩, hq, hmax⟩ := (l.toFinset.filter fun q => q.1 ≠ 0 ∧ q.2.On h n).exists_max_image (fun q => endOf x P h m q.2)
      ⟨q₁, by simp only [Finset.mem_filter, List.mem_toFinset]; exact ⟨m1, m3, m2⟩⟩
    simp only [Finset.mem_filter, List.mem_toFinset] at hq hmax
    have L : Last x P h m n l (e, y) := ⟨hq.1, hq.2.1, hq.2.2, fun q h1 h2 h3 => hmax q ⟨h1, h2, h3⟩⟩
    rcases kinds (hok _ L.mem) L.on with ⟨i, s, t, u, hy, hr⟩ | ⟨i, r, H⟩
    · obtain rfl : y = _ := hy
      exact last_sweep S hl hok hG L hr
    obtain ⟨hr, ha, ⟨hy, ε, rfl⟩ | ⟨hy, hk'⟩⟩ := id H
    · obtain rfl : y = _ := hy
      have h0 := last_jump S hl hok hG L H fun q _ _ i' r' H' hi hb => by
        obtain ⟨hr', ha', ⟨-, ε', rfl⟩ | ⟨-, hk'⟩⟩ := H'
        · exact (two_bridges (P865.adm_of S.adm) hr' hr hi hb).elim
        · exact (bridge_ring A hr hr' ha' hk' hb.symm).elim
      exact L.ne (neg_eq_zero.1 h0)
    obtain rfl : y = _ := hy
    rcases ring_cases hk' ha with ⟨ε, rfl⟩ | ⟨ε, t, u, rfl⟩
    · have h0 := last_jump S hl hok hG L H fun q _ _ i' r' H' hi hb => by
        obtain ⟨hr', ha', ⟨-, ε', rfl⟩ | ⟨-, hk''⟩⟩ := H'
        · exact (bridge_ring A hr' hr rfl rfl hb).elim
        · exact absurd ⟨ε, rfl⟩ (two_rings A hr hr' rfl ha' rfl hk'' (Ne.symm hi) hb.symm).1
      simp only [after, hr] at h0
      exact L.ne h0
    · refine L.ne (marks_zero S.adm hl hk _ (fun e' i' r' t' u' hm' hr' hs' hα he' hu' => ?_) e i _ t u L.mem hr (.inl ⟨n, ε, rfl⟩) rfl)
      subst hu'
      rcases hs' with ⟨n', ε', rfl⟩ | rfl
      swap
      · simp [markAxis] at hα
      simp only [markAxis, Prod.mk.injEq, true_and] at hα
      obtain ⟨rfl, rfl, hrk⟩ := hα
      have hb : base x P h m n' (.beforeJump i') = base x P h m n' (.beforeJump i) := by
        simp only [base, requestStep, designatedStep, hr, hr', hrk]
      have H' : Jumps h n' (.ring i') i' (.chunk n' ε' t' .stop) := ⟨hr', rfl, .inr ⟨rfl, rfl⟩⟩
      refine last_stop S hl hok hG (e := e') ⟨hm', he', H'.on, fun q h1 h2 h3 => ?_⟩ hr'
      have h4 := L.max q h1 h2 h3
      rw [end_jump A H] at h4
      rw [end_jump A H', hb]; exact h4
  refine ⟨first, ?_⟩
  have h1 : ∀ s, c s = d := fun s => by
    have h2 := hG s _ (S.pos s .start .start)
    rw [ite_eq_left rfl, own, hit_append, hit_flat, List.sum_eq_zero, add_zero] at h2
    · rw [← h2]; cases s <;> simp [hit, at1]
    · intro a ha
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
      by_cases hon : q.2.On h n
      · rw [first q hq hon, hit_zero]
      · rw [own_nil hon]; rfl
  rw [h1, h1]

end CriticalFK.P1738
#print axioms CriticalFK.P1738.snap_own
