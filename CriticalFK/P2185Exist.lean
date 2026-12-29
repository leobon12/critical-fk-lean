import CriticalFK.P2185Open

/-! P2185: every position of a rim which is not exceptional is a point of a ring (`exists_fix`), and the landing of a bridge is one too (`exists_land`). Deterministic: go back along the path to the last time below the level. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2185
open I01 P598 P2067 P1645 P2114 P2069 P143 P1676 P2186
open P1153 (path)
open P2036 (nd)

/-- **The last passage above g before a cut (τ,false)**; only the values before τ are asked to be different from g. -/
theorem last_cut {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {τ : ℝ≥0} {g : ℝ} (h0 : 0 < τ) (h1 : g < Function.leftLim f τ) (hg : ∀ s < τ, ¬ Val f s g) :
    g < sInf (lset f (0,true) (τ,false)) ∨ ∃ σ, 0 < σ ∧ σ < τ ∧ Function.leftLim f σ < g ∧ g < f σ ∧ g < sInf (lset f (σ,true) (τ,false)) := by
  obtain ⟨g', h2, h3⟩ := exists_between h1
  have := leftNeBot h0
  obtain ⟨l, hl, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' h0).1 ((hf.tendsto_nhdsLT_leftLim τ).eventually_const_lt h3)
  obtain ⟨t, h4, h5⟩ := exists_between (show l < τ from hl)
  have h6 : ∀ r, t ≤ r → r < τ → g' < f r := fun r a b => hsub ⟨h4.trans_le a, b⟩
  -- from the cut (t,true) to the cut (τ,false)
  have ext : ∀ σ, σ ≤ t → (lset f (σ,true) (t,true)).Nonempty → BddBelow (lset f (σ,true) (t,true)) → g < sInf (lset f (σ,true) (t,true)) → g < sInf (lset f (σ,true) (τ,false)) := fun σ hs hne hb h => by
    refine (lt_min h h2).trans_le (le_csInf ⟨_, .inl ⟨σ, le_rfl, (hs.trans_lt h5).le, fun e => absurd e (hs.trans_lt h5).ne, rfl⟩⟩ ?_)
    rintro x (⟨r, a1, a2, a3, rfl⟩ | ⟨a1, -⟩)
    · have a4 : r < τ := lt_of_le_of_ne a2 fun e => by cases a3 e
      rcases le_total r t with a5 | a5
      · exact (min_le_left _ _).trans (csInf_le hb (.inl ⟨r, a1, a5, fun _ => rfl, rfl⟩))
      · exact (min_le_right _ _).trans (h6 r a5 a4).le
    · cases a1
  have bdd : ∀ σ, BddBelow (lset f (σ,true) (t,true)) := fun σ => (MoT.S33J1.bdd hf σ t).mono (by
    rintro x (⟨r, a1, a2, -, rfl⟩ | ⟨a1, -⟩)
    · exact ⟨r, ⟨a1, a2⟩, rfl⟩
    · cases a1)
  have ne : ∀ σ ≤ t, (lset f (σ,true) (t,true)).Nonempty := fun σ hs => ⟨_, .inl ⟨σ, le_rfl, hs, fun _ => rfl, rfl⟩⟩
  rcases last_below hf (t := (t,true)) (g := g) (by simp) (by simpa using h2.trans (h6 t le_rfl h5)) (fun s hs => hg s (hs.trans_lt h5)) with h | ⟨σ, a1, a2, -, a4, a5, a6⟩
  · exact .inl (ext 0 zero_le (ne 0 zero_le) (bdd 0) h)
  · exact .inr ⟨σ, a1, a2.trans_lt h5, a4, a5, ext σ a2 (ne σ a2) (bdd σ) a6⟩

/-- **What is used of one surface.** -/
structure Calm (v : SurfaceInput) : Prop where
  facts : P2066.Facts v
  pos : ∀ b s (t : ℝ≥0), (t : ℝ≥0∞) < lifeOf (nd v b) → 0 < sideVal (path (nd v b)) s t
  gen : Generic v

variable {v : SurfaceInput} (C : Calm v)

theorem jump_left {b n s τ f L} (h : Kid v b n s τ f L) {p} (hp : nodeAt v b = some p) :
    Function.leftLim (sideVal (path p) s) τ = sideVal (path p) s τ + if f = true then -L else L := by
  obtain ⟨⟨p', c, h1, h2, h3, h4, h5, h6⟩, c', h7, h8, h9⟩ := h
  cases h1.symm.trans hp
  cases h2.symm.trans h7
  have := leftNeBot h4
  rw [← h8, ← h9]
  exact tendsto_nhds_unique (P1311.cd_left (path p) (ix s) τ) h6

include C
theorem Calm.node {b p} (h : nodeAt v b = some p) : p = nd v b := (Option.some.inj ((C.facts.node_at b).symm.trans h)).symm

theorem Calm.life_pos (b : S12.Address) : 0 < lifeOf (nd v b) := by
  obtain ⟨τ, h1, -⟩ := C.facts.tree.kid b 0
  exact zero_le.trans_lt (C.facts.tree.last b τ h1)

/-- The start of both sides. -/
theorem Calm.start (b : S12.Address) : (∀ s, 0 < sideVal (path (nd v b)) s 0) ∧ sideVal (path (nd v b)) .left 0 + sideVal (path (nd v b)) .right 0 = perimOf (nd v b) :=
  ⟨fun s => C.pos b s 0 (by simpa using C.life_pos b), rfl⟩

theorem Calm.perim (b : S12.Address) : 0 < perimOf (nd v b) := by
  obtain ⟨h1, h2⟩ := C.start b
  rw [← h2]; exact add_pos (h1 _) (h1 _)

theorem Calm.perim' : ∀ b p, nodeAt v b = some p → 0 < perimOf p := fun b p h => by rw [C.node h]; exact C.perim b

theorem Calm.aim_mem (b : S12.Address) : aimOf (nd v b) ∈ Ioo 0 (perimOf (nd v b)) := by
  have h := C.perim b
  have h1 : aimOf (nd v b) ≠ 0 := fun e => C.gen.aim b _ (C.facts.node_at b) (e ▸ .zero)
  exact ⟨lt_of_le_of_ne (mul_nonneg (Int.fract_nonneg _) h.le) h1.symm, by unfold aimOf; nlinarith [Int.fract_lt_one (sourceOf (nd v b) + sideOf (nd v b) 0 0 / perimOf (nd v b))]⟩

/-- Every level below the start is the level of a position. -/
theorem Calm.level (b : S12.Address) (s : F14.Side) {H : ℝ} (h0 : 0 < H) (h1 : H ≤ sideVal (path (nd v b)) s 0) :
    ∃ r ∈ Icc 0 (perimOf (nd v b)), r ≠ aimOf (nd v b) ∧ fall s (perimOf (nd v b)) (aimOf (nd v b)) r = H := by
  obtain ⟨h2, h3⟩ := C.aim_mem b
  have h4 : H < perimOf (nd v b) := by
    obtain ⟨a1, a2⟩ := C.start b
    have := a1 .left; have := a1 .right
    cases s <;> linarith
  cases s
  · by_cases h : H ≤ aimOf (nd v b)
    · have h5 : aimOf (nd v b) - H < aimOf (nd v b) := by linarith
      exact ⟨aimOf (nd v b) - H, ⟨by linarith, by linarith⟩, h5.ne, by simp only [fall, fallLeft, h5, ite_true]; ring⟩
    · have h5 : aimOf (nd v b) < aimOf (nd v b) - H + perimOf (nd v b) := by linarith
      exact ⟨aimOf (nd v b) - H + perimOf (nd v b), ⟨by linarith, by linarith⟩, h5.ne', by simp only [fall, fallLeft, not_lt.2 h5.le, ite_false]; ring⟩
  · by_cases h : aimOf (nd v b) + H ≤ perimOf (nd v b)
    · have h5 : aimOf (nd v b) < aimOf (nd v b) + H := by linarith
      exact ⟨aimOf (nd v b) + H, ⟨by linarith, h⟩, h5.ne', by simp only [fall, fallRight, h5, ite_true]; ring⟩
    · have h5 : aimOf (nd v b) + H - perimOf (nd v b) < aimOf (nd v b) := by linarith
      exact ⟨aimOf (nd v b) + H - perimOf (nd v b), ⟨by linarith, by linarith⟩, h5.ne, by simp only [fall, fallRight, not_lt.2 h5.le, ite_false]; ring⟩

/-- **A level before a birth is a slot**, if it is new and not at an exceptional position. -/
theorem Calm.slot {b : S12.Address} {s : F14.Side} {τ : ℝ≥0} (hl : (τ : ℝ≥0∞) < lifeOf (nd v b)) (h0 : 0 < τ) {H : ℝ} (hH : 0 < H) (h1 : H < Function.leftLim (sideVal (path (nd v b)) s) τ)
    (hg : ∀ u < τ, ¬ Val (sideVal (path (nd v b)) s) u H)
    (hr : H < sideVal (path (nd v b)) s 0 → ∀ r ∈ Icc 0 (perimOf (nd v b)), fall s (perimOf (nd v b)) (aimOf (nd v b)) r = H → ∃ d c, Fix v b r d c) :
    ∃ d c, Slot v b (nd v b) s (τ,false) H d c := by
  have reg := P1675.cadlag_val (path (nd v b)) s
  rcases last_cut reg h0 h1 hg with h | ⟨σ, a1, a2, a3, a4, a5⟩
  · have h2 : H < sideVal (path (nd v b)) s 0 := h.trans_le (csInf_le (P1675.lowSet_bdd _ s (0,true) (τ,false)) (.inl ⟨0, le_rfl, zero_le, fun e => absurd e h0.ne, rfl⟩))
    obtain ⟨r, h3, h4, h5⟩ := C.level b s hH h2.le
    obtain ⟨d, c, h6⟩ := hr h2 r h3 h5
    exact ⟨d, c, .inl ⟨r, h6, h4, h5.symm, h⟩⟩
  · have hd : 0 < sideVal (path (nd v b)) s σ - Function.leftLim (sideVal (path (nd v b)) s) σ := by linarith
    obtain ⟨m, hm⟩ := kid_of C.facts (b := b) (s := s) (τ := σ) (lt_trans (by exact_mod_cast a2) hl) hd.ne'
    rw [decide_eq_true hd, abs_of_pos hd] at hm
    refine ⟨P598.kid b m, (sideVal (path (nd v b)) s σ - H) / (sideVal (path (nd v b)) s σ - Function.leftLim (sideVal (path (nd v b)) s) σ),
      .inr ⟨m, σ, _, hm, div_pos (by linarith) hd, (div_lt_one hd).2 (by linarith), rfl, ?_, .inl a2, a5⟩⟩
    rw [div_mul_cancel₀ _ hd.ne']; ring

/-- **Every position which is not exceptional is a point of a ring.** -/
theorem Calm.exists_fix (b : S12.Address) : ∀ r ∈ Icc 0 (perimOf (nd v b)), ¬ Bad v b r → ∃ d c, Fix v b r d c := by
  refine P964.name_induction (C := fun b => ∀ r ∈ Icc 0 (perimOf (nd v b)), ¬ Bad v b r → ∃ d c, Fix v b r d c) ?_ ?_ (fun b n ih => ?_) b
  · rintro r ⟨h0, h1⟩ hb
    have hn := C.facts.node_at []
    have h2 := lt_of_le_of_ne h0 fun e => hb (e ▸ .zero)
    have h3 := lt_of_le_of_ne h1 fun e => hb (e ▸ .full hn)
    have hP := C.perim []
    have := Fix.blue hn (div_pos h2 hP) ((div_lt_one hP).2 h3)
    rw [div_mul_cancel₀ _ hP.ne'] at this
    exact ⟨_, _, this⟩
  · rintro r ⟨h0, h1⟩ hb
    have hn := C.facts.node_at [0]
    have h2 := lt_of_le_of_ne h0 fun e => hb (e ▸ .zero)
    have h3 := lt_of_le_of_ne h1 fun e => hb (e ▸ .full hn)
    have hP := C.perim [0]
    have h4 : 0 < 1 - r / perimOf (nd v [0]) := sub_pos.2 ((div_lt_one hP).2 h3)
    have := Fix.red hn h4 (sub_lt_self _ (div_pos h2 hP))
    rw [sub_sub_cancel, div_mul_cancel₀ _ hP.ne'] at this
    exact ⟨_, _, this⟩
  · rintro r ⟨h0, h1⟩ hb
    rw [← P2066.kid_child] at *
    have hn := C.facts.node_at b
    have hk := C.facts.node_at (P598.kid b n)
    have h2 := lt_of_le_of_ne h0 fun e => hb (e ▸ .zero)
    have h3 := lt_of_le_of_ne h1 fun e => hb (e ▸ .full hk)
    obtain ⟨τ, a1, a2⟩ := C.facts.tree.kid b n
    obtain ⟨k, a3⟩ := C.facts.born_of a1 a2
    obtain ⟨s, rfl⟩ : ∃ s, ix s = k := by
      fin_cases k
      exacts [⟨.left, rfl⟩, ⟨.right, rfl⟩]
    have hl := C.facts.tree.last b τ a1
    have hK : Kid v b n s τ (nd v (P598.kid b n)).2.1 (perimOf (nd v (P598.kid b n))) := ⟨a3, _, hk, rfl, rfl⟩
    have hP := C.perim (P598.kid b n)
    set L := perimOf (nd v (P598.kid b n)) with hL
    cases hf : (nd v (P598.kid b n)).2.1 with
    | true =>
      rw [hf] at hK
      cases s
      · have := Fix.whole hK (c := 1 - r / L) (sub_pos.2 ((div_lt_one hP).2 h3)) (sub_lt_self _ (div_pos h2 hP))
        simp only [onRing, sub_sub_cancel, div_mul_cancel₀ _ hP.ne'] at this
        exact ⟨_, _, this⟩
      · have := Fix.whole hK (c := r / L) (div_pos h2 hP) ((div_lt_one hP).2 h3)
        simp only [onRing, div_mul_cancel₀ _ hP.ne'] at this
        exact ⟨_, _, this⟩
    | false =>
      rw [hf] at hK
      have hj := jump_left hK hn
      simp only [Bool.false_eq_true, ite_false] at hj
      have hτ := (alive_of hn hK).1
      have hp0 := C.pos b s τ hl
      obtain ⟨H, h4, h5, h6⟩ : ∃ H, onKid s (valAt (path (nd v b)) s (τ,false)) (sideVal (path (nd v b)) s τ) H = r ∧ sideVal (path (nd v b)) s τ < H ∧ H < valAt (path (nd v b)) s (τ,false) := by
        have e : valAt (path (nd v b)) s (τ,false) = sideVal (path (nd v b)) s τ + L := hj
        rw [e]
        cases s
        · exact ⟨sideVal (path (nd v b)) .left τ + L - r, by simp only [onKid]; ring, by linarith, by linarith⟩
        · exact ⟨sideVal (path (nd v b)) .right τ + r, by simp only [onKid]; ring, by linarith, by linarith⟩
      obtain ⟨d, c, h7⟩ := C.slot hl hτ (hp0.trans h5) h6 (fun u hu hv => hb (h4 ▸ .val hn hK hu.le hv)) fun _ r' h8 h9 => ih r' h8 fun h10 => hb (by
        have := Bad.up hn hK h8 h10
        rwa [h9, h4] at this)
      exact ⟨d, c, h4 ▸ h7.fix hn hK h5 h6⟩

/-- **A bridge lands at a slot.** -/
theorem Calm.exists_land {b n s τ L} (hK : Kid v b n s τ false L) : ∃ d c, Slot v b (nd v b) s (τ,false) (sideVal (path (nd v b)) s τ) d c := by
  have hn := C.facts.node_at b
  obtain ⟨h0, hl, hL⟩ := alive_of hn hK
  have hj := jump_left hK hn
  simp only [Bool.false_eq_true, ite_false] at hj
  have h1 : sideVal (path (nd v b)) s τ < valAt (path (nd v b)) s (τ,false) := by
    change _ < Function.leftLim _ _; linarith
  exact C.slot hl h0 (C.pos b s τ hl) h1 (fun u hu => C.gen.new b _ s τ u hn hl h1 hu) fun h2 r hr h3 => C.exists_fix b r hr (C.gen.land b _ s τ r hn hl h1 h2 hr h3)

/-- **The target is at a point of a ring.** -/
theorem Calm.exists_aim (b : S12.Address) : ∃ d c, Fix v b (aimOf (nd v b)) d c :=
  C.exists_fix b _ ⟨(C.aim_mem b).1.le, (C.aim_mem b).2.le⟩ (C.gen.aim b _ (C.facts.node_at b))

end CriticalFK.P2185
