import CriticalFK.P1232Deep

/-! P1232: the places of the entries at the address `i :: b`. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1232
open I01 S08 S48 P656 P658 P842 P909

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}
  {Φ : FanSpace T Z} {M : Master T} {d : ℕ} {X : ℕ → FanInput} {w : ℕ → Window} {z : Z} {A : ℕ → Tapes} {ν : ℕ → M.N}

theorem mirror_per {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l} {φ : ℕ → ℕ} {b : List ℕ} {e : FanCaller (ST1.representative x.1.1)}
    {f : FanCaller (ST1.representative y.1.1)} (h : Mirror x y φ b e f) : e.disk.filling = f.disk.filling := h.run.1.choose.symm

/-- An entry of a list which was born below the root. -/
theorem Setup.place_same (h : Setup Φ M d X w z A ν) (i : ℕ) {b : List ℕ} (hb : b.length ≤ d) (hne : (Φ.rim z (i :: b)).birth ≠ []) (j : ℕ)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ J ev J' φ, Pack (w n) (X n) (A n) i J ev J' φ → ∀ e,
      descendCaller (seeded J (X n).2) (detachedCaller (seeded J (X n).2) (startCaller J (X n).2 (w n)) ev) b = some e →
      EntryNear Φ ε (seeded J (X n).2) e z (i :: b) j := by
  obtain ⟨hS, hlist⟩ := list_below (h.plain []) (h.rate_pos i) (h.sub i) hne
  have hent : entryAt (Below Φ M z i) (ν i) b j = entryAt Φ z (i :: b) j := (hlist (j + 1)).symm
  have hmark : entryAt Φ z (i :: b) j ∈ Ioo (0 : ℝ) 1 := h.reg.2.2.2.2.1 _ _
  have hplace : placeAt (Below Φ M z i) (ν i) b j = placeAt Φ z (i :: b) j := by
    have h1 := fresh_below (h.plain []) (h.rate_pos i) (h.sub i) b
    unfold placeAt
    rw [hent, source_below (h.sub i)]
    by_cases h2 : (Below Φ M z i).Fresh (ν i) b
    · rw [ite_eq_left h2, ite_eq_left (h1.2 h2)]
    · rw [ite_eq_right h2, ite_eq_right fun h3 => h2 (h1.1 h3)]
      unfold Rim.own; rw [hS.2.2.2.1, hS.2.2.2.2]
  have he : 0 < min ε (1 / ((j : ℝ) + 1)) := lt_min hε (by positivity)
  filter_upwards [h.mirror_at i hb, h.kid_near i hb he] with n h1 h2 J ev J' φ hP e hde
  obtain ⟨e', f, h3, h4, hM, h5, -⟩ := h1 J ev J' φ hP
  obtain rfl := Option.some.inj (hde.symm.trans h3)
  obtain ⟨f', h6, h7, -⟩ := h2 J' hP.cap'
  obtain rfl := Option.some.inj (h4.symm.trans h6)
  obtain ⟨p1, p2⟩ := h5 hne
  intro _
  have hj : (j : ℝ) < 1 / min ε (1 / ((j : ℝ) + 1)) := by
    have := one_div_le_one_div_of_le he (min_le_right ε (1 / ((j : ℝ) + 1)))
    rw [one_div_one_div] at this; linarith
  obtain ⟨t, q1, q2⟩ := h7.2.2.2.2.2.2.1 j hj fun h0 => by
    have hk : (kidRim Φ z i).birth ≠ [] := by
      rcases h.rims i b with ⟨q1, -⟩ | ⟨-, q2 | ⟨-, q2⟩⟩
      · exact q1
      · exact absurd q2.1 hne
      · exact absurd h0 q2
    rw [below_start (h.plain []), ite_eq_right hk, hent]
    exact hmark
  refine ⟨φ t, by rw [targetAt_map (y := seeded J' (kidIn (w n) (X n) (A n) i).2) p1 p2 j, q1]; rfl, ?_⟩
  obtain ⟨hφ, -, -⟩ := hP.mirror
  rw [hent, hplace, hS.2.1, hS.2.2.1] at q2
  rw [hM.rim, idx_map hφ, mirror_per hM, List.mem_map_of_injective hφ]
  split_ifs at q2 ⊢ with h8
  · exact ⟨q2.1, q2.2.trans_le (min_le_left _ _)⟩
  · exact q2

/-- An entry of the root list. -/
theorem Setup.place_moved (h : Setup Φ M d X w z A ν) (i : ℕ) {b : List ℕ} (hb : b.length ≤ d) (h0 : (Φ.rim z (i :: b)).birth = []) (j : ℕ)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ J ev J' φ, Pack (w n) (X n) (A n) i J ev J' φ → ∀ e,
      descendCaller (seeded J (X n).2) (detachedCaller (seeded J (X n).2) (startCaller J (X n).2 (w n)) ev) b = some e →
      EntryNear Φ ε (seeded J (X n).2) e z (i :: b) j := by
  obtain ⟨hk, hsub⟩ := kid_below b h0
  have hent : entryAt Φ z (i :: b) j = Φ.marks z [] (j + 1) := by unfold entryAt; rw [h0]
  by_cases hstart : Φ.marks z [] (j + 1) ∈ Ioo (startRim Φ.start).lo (startRim Φ.start).hi
  swap
  · exact .of_forall fun n J ev J' φ hP e hde h1 => absurd (hent ▸ h1 h0) hstart
  by_cases hin : In Φ z i j
  · obtain ⟨r, hr, hown, hpair⟩ := h.pair hk hin
    have hmv : Moved (kidRim Φ z i).origin (kidRim Φ z i).rate (Φ.rim z (i :: b)) ((Below Φ M z i).rim (ν i) b) := by
      rcases h.rims i b with ⟨q1, -⟩ | ⟨-, q2 | ⟨q2, -⟩⟩
      · exact absurd hk q1
      · exact q2
      · rw [q2.1] at h0; exact absurd h0 (by simp)
    obtain ⟨-, m1, m2, m3, m4, m5⟩ := hmv
    have hrate := h.rate_pos i
    have hentS : entryAt (Below Φ M z i) (ν i) b r = (Φ.marks z [] (j + 1) - (kidRim Φ z i).origin) * (kidRim Φ z i).rate := by
      unfold entryAt; rw [m1]; exact hown.symm
    have hlt : ∀ x y : ℝ, (x - (kidRim Φ z i).origin) * (kidRim Φ z i).rate < (y - (kidRim Φ z i).origin) * (kidRim Φ z i).rate ↔ x < y :=
      fun x y => by rw [mul_lt_mul_iff_left₀ hrate]; simp
    have hiff : entryAt (Below Φ M z i) (ν i) b r ∈ Ioo ((Below Φ M z i).rim (ν i) b).lo ((Below Φ M z i).rim (ν i) b).hi ↔
        Φ.marks z [] (j + 1) ∈ Ioo (Φ.rim z (i :: b)).lo (Φ.rim z (i :: b)).hi := by
      rw [hentS, m2, m3, mem_Ioo, mem_Ioo, hlt, hlt]
    have hplace : placeAt (Below Φ M z i) (ν i) b r = placeAt Φ z (i :: b) j := by
      have h2 : ¬ Φ.Fresh z (i :: b) := fun h3 => by rw [h3.1] at h0; exact absurd h0 (by simp)
      have h1 := fresh_below (h.plain []) hrate (h.sub i) b
      unfold placeAt
      rw [ite_eq_right h2, ite_eq_right fun h3 => h2 (h1.2 h3), hent, hentS]
      unfold Rim.own
      rw [m4, m5]
      field_simp
      ring
    have he : 0 < min ε (1 / ((r : ℝ) + 1)) := lt_min hε (by positivity)
    filter_upwards [h.mirror_at i hb, h.kid_near i hb he, hpair] with n h1 h2 h9 J ev J' φ hP e hde
    obtain ⟨e', f, h3, h4, hM, -, h5⟩ := h1 J ev J' φ hP
    obtain rfl := Option.some.inj (hde.symm.trans h3)
    obtain ⟨f', h6, h7, -⟩ := h2 J' hP.cap'
    obtain rfl := Option.some.inj (h4.symm.trans h6)
    obtain ⟨-, p1, p2⟩ := h5 h0
    obtain ⟨t', q3, q4, -, -⟩ := h9 J ev J' φ hP
    intro _
    have hj : (r : ℝ) < 1 / min ε (1 / ((r : ℝ) + 1)) := by
      have := one_div_le_one_div_of_le he (min_le_right ε (1 / ((r : ℝ) + 1)))
      rw [one_div_one_div] at this; linarith
    obtain ⟨t, q1, q2⟩ := h7.2.2.2.2.2.2.1 r hj fun _ => by
      rw [below_start (h.plain []), ite_eq_left hk]
      have : entryAt (Below Φ M z i) (ν i) b r = M.marks (ν i) [] (r + 1) := by unfold entryAt; rw [m1]; rfl
      rw [this]; exact hr
    rw [p2, q3] at q1
    obtain rfl := Option.some.inj q1
    refine ⟨φ t', by rw [p1, q4], ?_⟩
    obtain ⟨hφ, -, -⟩ := hP.mirror
    rw [hplace] at q2
    rw [hM.rim, idx_map hφ, mirror_per hM, List.mem_map_of_injective hφ, hent]
    by_cases h8 : Φ.marks z [] (j + 1) ∈ Ioo (Φ.rim z (i :: b)).lo (Φ.rim z (i :: b)).hi
    · rw [ite_eq_left (hiff.2 h8)] at q2
      rw [ite_eq_left h8]
      exact ⟨q2.1, q2.2.trans_le (min_le_left _ _)⟩
    · rw [ite_eq_right fun h10 => h8 (hiff.1 h10)] at q2
      rw [ite_eq_right h8]
      exact q2
  · filter_upwards [h.mirror_at i hb, h.kept_iff hk j, h.root_open hstart, h.window hk one_pos] with n h1 h2 h3 hwin J ev J' φ hP e hde
    obtain ⟨e', f, h4, -, -, -, h5⟩ := h1 J ev J' φ hP
    obtain rfl := Option.some.inj (hde.symm.trans h4)
    obtain ⟨-, p1, -⟩ := h5 h0
    intro _
    obtain ⟨t, q1, q2⟩ := h3 J hP.cap
    refine ⟨t, by rw [p1, q1], ?_⟩
    rw [hent, ite_eq_right fun h6 => hin (hsub h6)]
    intro h6
    have hD : 0 < (X n).1.1 := by have := hP.per; omega
    have hval := start_valid J (X n).2 (w n) hD
    have h7 := old_below hval.1 (List.mem_of_getElem? hP.step) hde (hval.2.1 t q2) h6
    refine hin ((h2 J hP.cap ev hP.step).1 ⟨t, q1, ?_⟩)
    have h8 : t ∈ ((startCaller J (X n).2 (w n)).eligible.filter (· ∈ ev.child.boundary)) := List.mem_filter.2 ⟨q2, decide_eq_true h7⟩
    have hbr : (detachedCaller (seeded J (X n).2) (startCaller J (X n).2 (w n)) ev).fresh = false := by
      obtain ⟨a, b', hw, -⟩ := hwin
      rw [hP.fresh_eq, hw]; rfl
    rcases P957.detached_shape (seeded J (X n).2) (startCaller J (X n).2 (w n)) ev with ⟨pos, h9⟩ | ⟨-, h9⟩
    · rw [h9] at hbr; exact absurd hbr (by simp [freshCaller])
    · exact ⟨hbr, by rw [h9]; exact h8⟩

end CriticalFK.P1232
#print axioms CriticalFK.P1232.Setup.place_same
#print axioms CriticalFK.P1232.Setup.place_moved
