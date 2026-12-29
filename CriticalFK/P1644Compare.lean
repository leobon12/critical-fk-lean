import CriticalFK.P1644Window

/-! P1644: two windows of one caller whose least lengths have the same limit have the same least length from some size on. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1644
open I01 S08 P1153 P1374 P143

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {a : S12.Address} {v : S12.PrimaryNode}

theorem other (s : Fin 2) : ∃ s' : Fin 2, s ≠ s' ∧ ∀ i, i = s ∨ i = s' :=
  ⟨s + 1, by fin_cases s <;> decide, fun i => by fin_cases s <;> fin_cases i <;> decide⟩

/-- A neutral cut is no one-sided record and its value is not taken elsewhere. -/
theorem Cut.no_loc {f : ℕ → ℕ} {t : ℝ≥0} (C : Cut p ω a v f t) (h0 : G (path v) t = 0) (ht : 0 < t) (s : Fin 2) : ¬ Loc (sw v s) t := fun h =>
  C.mark h0 ht ⟨by exact_mod_cast ht, by rw [Real.toNNReal_coe]; exact C.lt, t, C.lt, by rw [Real.toNNReal_coe]; exact ⟨s, .inl h⟩⟩

theorem Cut.no_value {f : ℕ → ℕ} {t u : ℝ≥0} (C : Cut p ω a v f t) (h0 : G (path v) t = 0) (ht : 0 < t) (hu : (u : ℝ≥0∞) < life v)
    (hne : u ≠ t) (s : Fin 2) : ¬ Val (sw v s) u (sw v s t) := fun h =>
  C.mark h0 ht ⟨by exact_mod_cast ht, by rw [Real.toNNReal_coe]; exact C.lt, u, hu, by rw [Real.toNNReal_coe]; exact ⟨s, .inr ⟨hne, h⟩⟩⟩

/-- **Where a window reaches its limit**: a special time, or a neutral cut whose value is taken nowhere else. -/
theorem special (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) (hF : Fine (side (path v), life v)) {f f' : ℕ → ℕ} {x y : ℝ≥0}
    (W : Win p ω a v f f' x y) {s s' : Fin 2} (hs : ∀ i, i = s ∨ i = s') {m : ℝ}
    (hm : Tendsto (fun j => (mn p ω a f f' s j : ℝ) / p.scale j) atTop (𝓝 m)) {θ : ℝ≥0} (h1 : x ≤ θ) (h2 : θ ≤ y)
    (hθ : (θ : ℝ≥0∞) < life v) (hV : Val (sw v s) θ m) :
    (Spec (sw v s) θ m ∨ (J (sw v s') θ ∧ Val (sw v s) θ m)) ∨ ∀ u : ℝ≥0, (u : ℝ≥0∞) < life v → u ≠ θ → ¬ Val (sw v s) u m := by
  by_cases h0 : G (path v) θ = 0
  · have e : sw v s θ = m := hV.elim id fun h => (flat hF hθ h0 s).symm.trans h
    rcases eq_or_lt_of_le (zero_le (a := θ)) with rfl | hp
    · exact .inl (.inl ⟨hV, .inl rfl⟩)
    · rcases eq_or_lt_of_le h1 with rfl | h1
      · exact .inr fun u hu hne => e ▸ W.first.no_value h0 hp hu hne s
      · rcases eq_or_lt_of_le h2 with rfl | h2
        · exact .inr fun u hu hne => e ▸ W.last.no_value h0 hp hu hne s
        · exact .inl (.inl ⟨hV, .inr (.inr ⟨⟨x, h1, fun r hr => above g hv hF W s hm hr.1 (hr.2.trans h2)⟩,
            ⟨y, h2, fun r hr => above g hv hF W s hm (h1.trans hr.1) hr.2⟩⟩)⟩)
  · obtain ⟨i, hi⟩ := jump_some h0
    rcases hs i with rfl | rfl
    · exact .inl (.inl ⟨hV, .inr (.inl hi)⟩)
    · exact .inl (.inr ⟨hi, hV⟩)

/-- A cut at a jump time is the jump step or the step after it. -/
theorem Cut.at_jump (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) {f : ℕ → ℕ} {t : ℝ≥0} (C : Cut p ω a v f t) (h0 : G (path v) t ≠ 0)
    {I : ℕ → ℕ} (hI : At p ω a v I t) : (∀ᶠ j in atTop, f j = I j) ∨ ∀ᶠ j in atTop, f j = I j + 1 := by
  obtain ⟨-, I', c, hc, h1, h2⟩ := C.fin.resolve_left fun h => h0 h.1
  have h3 := h1.same g hv hI
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc with rfl | rfl
  · exact .inl (by filter_upwards [h2, h3] with j q1 q2; rw [q1, q2, Nat.add_zero])
  · exact .inr (by filter_upwards [h2, h3] with j q1 q2; rw [q1, q2])

theorem Cut.same_flat {f f' : ℕ → ℕ} {t : ℝ≥0} (C : Cut p ω a v f t) (C' : Cut p ω a v f' t) (h0 : G (path v) t = 0) (j : ℕ) : f j = f' j := by
  rw [(C.fin.resolve_right fun h => h.1 h0).2 j, (C'.fin.resolve_right fun h => h.1 h0).2 j]

/-- At a jump of the other side there is no one-sided record, at a jump of the same side none on the outer side. -/
theorem no_back (hF : Fine (side (path v), life v)) {s s' : Fin 2} (hne : s ≠ s') (hs : ∀ i, i = s ∨ i = s') {θ : ℝ≥0}
    (hθ : (θ : ℝ≥0∞) < life v) (h0 : G (path v) θ ≠ 0) : ¬ BackAt (sw v s) θ (Function.leftLim (sw v s) θ) := fun h => by
  obtain ⟨i, hi⟩ := jump_some h0
  rcases hs i with rfl | rfl
  · exact hF θ θ 0 hθ ⟨_, _, hne, .inr (.inr (.inl ⟨hi, .inr h⟩))⟩
  · exact hF θ θ 0 hθ ⟨_, _, hne.symm, .inr (.inr (.inr (.inl ⟨hi, _, .inr rfl, .inl h⟩)))⟩

theorem no_fwd (hF : Fine (side (path v), life v)) {s s' : Fin 2} (hne : s ≠ s') (hs : ∀ i, i = s ∨ i = s') {θ : ℝ≥0}
    (hθ : (θ : ℝ≥0∞) < life v) (h0 : G (path v) θ ≠ 0) : ¬ FwdAt (sw v s) θ (sw v s θ) := fun h => by
  obtain ⟨i, hi⟩ := jump_some h0
  rcases hs i with rfl | rfl
  · exact hF θ θ 0 hθ ⟨_, _, hne, .inr (.inr (.inl ⟨hi, .inl h⟩))⟩
  · exact hF θ θ 0 hθ ⟨_, _, hne.symm, .inr (.inr (.inr (.inl ⟨hi, _, .inl rfl, .inr h⟩)))⟩

/-- If a side has the same value before and after a jump, the jump step does not touch it. -/
theorem still_of (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) {s s' : Fin 2} (hne : s ≠ s') (hs : ∀ i, i = s ∨ i = s') {θ : ℝ≥0}
    (hθ : (θ : ℝ≥0∞) < life v) (h0 : G (path v) θ ≠ 0) {I : ℕ → ℕ} (hI : At p ω a v I θ)
    (e : Function.leftLim (sw v s) θ = sw v s θ) : ∀ᶠ j in atTop, len p ω a j (I j) s = len p ω a j (I j + 1) s := by
  obtain ⟨i, hi⟩ := jump_some h0
  rcases hs i with rfl | rfl
  · exact absurd e hi
  · exact still g hv hθ h0 hI hne hi

/-- **No strict order infinitely often.** -/
theorem no_less (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) (hF : Fine (side (path v), life v)) {f₁ f₁' f₂ f₂' : ℕ → ℕ} {x₁ y₁ x₂ y₂ : ℝ≥0}
    (W₁ : Win p ω a v f₁ f₁' x₁ y₁) (W₂ : Win p ω a v f₂ f₂' x₂ y₂) (s : Fin 2) {m : ℝ}
    (hm₁ : Tendsto (fun j => (mn p ω a f₁ f₁' s j : ℝ) / p.scale j) atTop (𝓝 m))
    (hm₂ : Tendsto (fun j => (mn p ω a f₂ f₂' s j : ℝ) / p.scale j) atTop (𝓝 m)) :
    ¬ ∃ᶠ j in atTop, mn p ω a f₁ f₁' s j < mn p ω a f₂ f₂' s j := by
  intro hfr
  obtain ⟨s', hne, hs⟩ := other s
  have hNB := frequently_iff_neBot.1 hfr
  set U := Ultrafilter.of ((atTop : Filter ℕ) ⊓ 𝓟 {j | mn p ω a f₁ f₁' s j < mn p ω a f₂ f₂' s j})
  have hU' := Ultrafilter.of_le ((atTop : Filter ℕ) ⊓ 𝓟 {j | mn p ω a f₁ f₁' s j < mn p ω a f₂ f₂' s j})
  have hU : (U : Filter ℕ) ≤ atTop := hU'.trans inf_le_left
  have hlt : ∀ᶠ j in U, mn p ω a f₁ f₁' s j < mn p ω a f₂ f₂' s j := hU' (mem_inf_of_right (mem_principal_self _))
  obtain ⟨i₁, hi₁⟩ := mn_arg (p := p) (ω := ω) (a := a) f₁ f₁' s
  obtain ⟨i₂, hi₂⟩ := mn_arg (p := p) (ω := ω) (a := a) f₂ f₂' s
  have a₁ : ∀ᶠ j in U, f₁ j ≤ i₁ j ∧ i₁ j ≤ f₁' j ∧ mn p ω a f₁ f₁' s j = len p ω a j (i₁ j) s := hU (W₁.le.mono hi₁)
  have l₂ : ∀ᶠ j in U, f₂ j ≤ f₂' j := hU W₂.le
  have a₂ : ∀ᶠ j in U, f₂ j ≤ i₂ j ∧ i₂ j ≤ f₂' j ∧ mn p ω a f₂ f₂' s j = len p ω a j (i₂ j) s := hU (W₂.le.mono hi₂)
  obtain ⟨θ₁, h₁, p1, p2, p3, p4, p5, -⟩ := seen g hv hF W₁ s hU (a₁.mono fun j h => h.1) (a₁.mono fun j h => h.2.1)
  obtain ⟨θ₂, h₂, q1, q2, q3, q4, q5, -⟩ := seen g hv hF W₂ s hU (a₂.mono fun j h => h.1) (a₂.mono fun j h => h.2.1)
  obtain rfl : h₁ = m := tendsto_nhds_unique (p5.congr' (a₁.mono fun j h => by simp only [h.2.2])) (hm₁.mono_left hU)
  obtain rfl : h₂ = h₁ := tendsto_nhds_unique (q5.congr' (a₂.mono fun j h => by simp only [h.2.2])) (hm₂.mono_left hU)
  have v₁ := p4.val g hv p3
  have v₂ := q4.val g hv q3
  have w₁ := special g hv hF W₁ hs hm₁ p1 p2 p3 v₁
  have w₂ := special g hv hF W₂ hs hm₂ q1 q2 q3 v₂
  rcases lt_trichotomy θ₁ θ₂ with h | rfl | h
  · rcases w₁ with w | w
    · exact hF θ₁ θ₂ h₂ q3 ⟨s, s', hne, .inr (.inr (.inr (.inr (.inr ⟨h, w, v₂⟩))))⟩
    · exact w θ₂ q3 h.ne' v₂
  · -- one time: the step `i₁` is not in the second window
    have hout : ∀ᶠ j in U, i₁ j < f₂ j ∨ f₂' j < i₁ j := by
      filter_upwards [hlt, a₁] with j r1 r2
      by_contra hn
      push Not at hn
      rw [r2.2.2] at r1
      exact absurd (mn_le (p := p) (ω := ω) (a := a) (s := s) hn.1 hn.2) (not_le.2 r1)
    have hT := hU ((T_atTop g.scale).eventually_gt_atTop 0)
    rcases Ultrafilter.eventually_or.1 hout with hb | hb
    · obtain rfl : x₂ = θ₁ := le_antisymm q1 (NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto p4.time
        ((W₂.first.fin.tendsto g hv).mono_left hU) (by
          filter_upwards [hb, hT] with j r1 r2 using div_le_div_of_nonneg_right (by exact_mod_cast r1.le) r2.le)))
      have hback : x₁ < x₂ → BackAt (sw v s) x₂ h₂ := fun h => ⟨x₁, h, fun r hr => above g hv hF W₁ s hm₁ hr.1 (hr.2.trans_le p2)⟩
      by_cases h0 : G (path v) x₂ = 0
      · rcases eq_or_lt_of_le p1 with rfl | h
        · obtain ⟨j, r1, r2⟩ := (hb.and a₁).exists
          have := W₁.first.same_flat W₂.first h0 j
          omega
        · exact W₂.first.no_loc h0 (zero_le.trans_lt h) s ⟨h₂, v₁, .inl (hback h)⟩
      · obtain ⟨I, hI⟩ := jump_at g hv p3 h0
        have cut := W₂.first.at_jump g hv h0 hI
        have hle : ∀ᶠ j in U, i₁ j ≤ I j := by
          rcases cut with c | c <;> filter_upwards [hb, hU c] with j r1 r2 <;> omega
        have e₁ : h₂ = Function.leftLim (sw v s) x₂ := by
          rcases p4.jump h0 I hI with c | c
          · exact c.2
          · obtain ⟨j, r1, r2⟩ := (hle.and c.1).exists
            omega
        rcases eq_or_lt_of_le p1 with rfl | h
        · have cut' := W₁.first.at_jump g hv h0 hI
          have hall : ∀ᶠ j in U, i₁ j = I j ∧ f₂ j = I j + 1 := by
            rcases cut with c | c <;> rcases cut' with c' | c' <;>
              filter_upwards [hb, hU c, hU c', a₁] with j r1 r2 r3 r4 <;> omega
          have e₂ : h₂ = sw v s x₁ := by
            rcases q4.jump h0 I hI with c | c
            · obtain ⟨j, r1, r2, r3⟩ := (c.1.and (hall.and a₂)).exists
              omega
            · exact c.2
          have hst : ∀ᶠ j in U, len p ω a j (I j) s = len p ω a j (I j + 1) s := hU (still_of g hv hne hs p3 h0 hI (e₁.symm.trans e₂))
          obtain ⟨j, r1, r2, r3, r4, r5⟩ := (hlt.and (a₁.and (hall.and (l₂.and hst)))).exists
          have := mn_le (p := p) (ω := ω) (a := a) (s := s) (f := f₂) (f' := f₂') (j := j) (i := I j + 1) r3.2.le (r3.2 ▸ r4)
          rw [r2.2.2, r3.1, r5] at r1
          omega
        · exact no_back hF hne hs p3 h0 (e₁ ▸ hback h)
    · obtain rfl : y₂ = θ₁ := le_antisymm (NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto
        ((W₂.last.fin.tendsto g hv).mono_left hU) p4.time (by
          filter_upwards [hb, hT] with j r1 r2 using div_le_div_of_nonneg_right (by exact_mod_cast r1.le) r2.le))) q2
      have hfwd : y₂ < y₁ → FwdAt (sw v s) y₂ h₂ := fun h => ⟨y₁, h, fun r hr => above g hv hF W₁ s hm₁ (p1.trans_lt hr.1) hr.2⟩
      by_cases h0 : G (path v) y₂ = 0
      · rcases eq_or_lt_of_le p2 with rfl | h
        · obtain ⟨j, r1, r2⟩ := (hb.and a₁).exists
          have := W₁.last.same_flat W₂.last h0 j
          omega
        · rcases eq_or_lt_of_le (zero_le (a := y₂)) with h1 | h1
          · have h2 := hfwd h
            rw [p4.flat h0, ← h1] at h2
            exact hF 0 0 0 (by rw [h1]; exact p3) ⟨s, s', hne, .inr (.inr (.inr (.inr (.inl h2))))⟩
          · exact W₂.last.no_loc h0 h1 s ⟨h₂, v₁, .inr (hfwd h)⟩
      · obtain ⟨I, hI⟩ := jump_at g hv p3 h0
        have cut := W₂.last.at_jump g hv h0 hI
        have hle : ∀ᶠ j in U, I j < i₁ j := by
          rcases cut with c | c <;> filter_upwards [hb, hU c] with j r1 r2 <;> omega
        have e₁ : h₂ = sw v s y₂ := by
          rcases p4.jump h0 I hI with c | c
          · obtain ⟨j, r1, r2⟩ := (hle.and c.1).exists
            omega
          · exact c.2
        rcases eq_or_lt_of_le p2 with rfl | h
        · have cut' := W₁.last.at_jump g hv h0 hI
          have hall : ∀ᶠ j in U, i₁ j = I j + 1 ∧ f₂' j = I j := by
            rcases cut with c | c <;> rcases cut' with c' | c' <;>
              filter_upwards [hb, hU c, hU c', a₁] with j r1 r2 r3 r4 <;> omega
          have e₂ : h₂ = Function.leftLim (sw v s) y₂ := by
            rcases q4.jump h0 I hI with c | c
            · exact c.2
            · obtain ⟨j, r1, r2, r3⟩ := (c.1.and (hall.and a₂)).exists
              omega
          have hst : ∀ᶠ j in U, len p ω a j (I j) s = len p ω a j (I j + 1) s := hU (still_of g hv hne hs p3 h0 hI (e₂.symm.trans e₁))
          obtain ⟨j, r1, r2, r3, r4, r5⟩ := (hlt.and (a₁.and (hall.and (l₂.and hst)))).exists
          have := mn_le (p := p) (ω := ω) (a := a) (s := s) (f := f₂) (f' := f₂') (j := j) (i := I j) (r3.2 ▸ r4) r3.2.ge
          rw [r2.2.2, r3.1, ← r5] at r1
          omega
        · exact no_fwd hF hne hs p3 h0 (e₁ ▸ hfwd h)
  · rcases w₂ with w | w
    · exact hF θ₂ θ₁ h₂ p3 ⟨s, s', hne, .inr (.inr (.inr (.inr (.inr ⟨h, w, v₁⟩))))⟩
    · exact w θ₁ p3 h.ne' v₁

end CriticalFK.P1644
#print axioms CriticalFK.P1644.no_less
