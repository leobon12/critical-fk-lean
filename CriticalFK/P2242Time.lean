import CriticalFK.P1644Compare

/-! P2242: heights of one side which are close to each other were made near at most two times of the limit path (`two_times`); runs of steps near one time
which avoid the jump step are small, uniformly (`near_small`); a chain of sets with few classes is short (`chain`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2242
open I01 S08 P1153 P1374 P1644 P143

/-- **Chain.** Neighbours meet; two sets of one class are near each other. -/
theorem chain {X κ : Type*} [PseudoMetricSpace X] {A : ℕ → Set X} {cl : ℕ → κ} {ε : ℝ} {h' : ℕ} (hε : 0 ≤ ε) (N : ℕ) : ∀ (S : Finset κ) (h : ℕ), S.card ≤ N → h ≤ h' →
    (∀ y, h ≤ y → y ≤ h' → cl y ∈ S) → (∀ y, h ≤ y → y < h' → (A y ∩ A (y+1)).Nonempty) →
    (∀ y y', h ≤ y → y ≤ y' → y' ≤ h' → cl y = cl y' → ∀ p ∈ A y, ∀ q ∈ A y', dist p q ≤ ε) → ∀ p ∈ A h, ∀ q ∈ A h', dist p q ≤ N * ε := by
  induction N with
  | zero =>
    intro S h hS hh hc
    have := hc h le_rfl hh
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hS)] at this
    exact absurd this (Finset.notMem_empty _)
  | succ N ih =>
    intro S h hS hh hc hn hs p hp q hq
    obtain ⟨y, ⟨h1, h2, h3⟩, h4⟩ : ∃ y, (h ≤ y ∧ y ≤ h' ∧ cl h = cl y) ∧ ∀ y', y < y' → y' ≤ h' → cl h ≠ cl y' := by
      let F := (Finset.Icc h h').filter fun y => cl h = cl y
      have hF : F.Nonempty := ⟨h, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, hh⟩, rfl⟩⟩
      have hm := Finset.mem_filter.1 (F.max'_mem hF)
      have hm' := Finset.mem_Icc.1 hm.1
      refine ⟨F.max' hF, ⟨hm'.1, hm'.2, hm.2⟩, fun y' h5 h6 h7 => ?_⟩
      exact absurd (F.le_max' y' (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hm'.1.trans h5.le, h6⟩, h7⟩)) (not_le.2 h5)
    have hNε : (0:ℝ) ≤ N * ε := by positivity
    push_cast
    rcases h2.eq_or_lt with rfl | h2
    · have := hs h y le_rfl h1 le_rfl h3 p hp q hq
      linarith
    · obtain ⟨r, r1, r2⟩ := hn y h1 h2
      have a1 := hs h y le_rfl h1 h2.le h3 p hp r r1
      have a2 := ih (S.erase (cl h)) (y+1) (by rw [Finset.card_erase_of_mem (hc h le_rfl hh)]; omega) h2
        (fun y' b1 b2 => Finset.mem_erase.2 ⟨(h4 y' b1 b2).symm, hc y' (by omega) b2⟩) (fun y' b1 b2 => hn y' (by omega) b2)
        (fun y' y'' b1 b2 b3 => hs y' y'' (by omega) b2 b3) r r2 q hq
      linarith [dist_triangle p r q]

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {a : S12.Address} {v : S12.PrimaryNode}

/-- **Runs near θ which avoid the jump step are small.** As `P1374.run_small`, uniformly in the steps. -/
theorem near_small (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) (hM : SweepMesh p ω) {ε : ℝ} (hε : 0 < ε) (θ : ℝ≥0) {I : ℕ → ℕ}
    (hI : G (path v) θ ≠ 0 → At p ω a v I θ) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ i k : ℕ, i ≤ k → |(i : ℝ) / T p j - θ| < δ → |(k : ℝ) / T p j - θ| < δ →
      (G (path v) θ ≠ 0 → k < I j ∨ I j < i) → Small ε (p.placement ω j '' exploredCell (p.finite j ω) a i (k + 1)) := by
  obtain ⟨s, hs, hsm⟩ := hM a ε hε
  obtain ⟨δ, hδ, hiso⟩ := isolate v θ (half_pos hs)
  refine ⟨min δ (s / 4), by positivity, ?_⟩
  have m1 := min_le_left δ (s / 4)
  have m2 := min_le_right δ (s / 4)
  have hT := T_atTop g.scale
  filter_upwards [hsm, big_near g hv hs hδ hiso hI, hT.eventually_gt_atTop 0,
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hT).eventually_lt_const (show 0 < s / 4 by positivity)] with j h1 h2 h4 h7 i k hik h5 h6 h3
  rw [abs_lt] at h5 h6
  refine h1 _ _ ?_ fun i' e hi1 hi2 he => ?_
  · have key : ((k + 1 : ℕ) : ℝ) - i ≤ (s / T p j * T p j) * T p j := by
      rw [div_mul_cancel₀ _ h4.ne', ← div_le_iff₀ h4, Nat.cast_add, Nat.cast_one, sub_div, add_div]
      linarith
    rwa [div_mul_cancel₀ _ h4.ne'] at key
  · by_contra hc
    have hb : |(i' : ℝ) / F05.peelingTime (p.scale j) - θ| ≤ δ := by
      have a1 : (i : ℝ) / T p j ≤ (i' : ℝ) / T p j := by gcongr
      have a2 : (i' : ℝ) / T p j ≤ (k : ℝ) / T p j := by gcongr; omega
      change |(i' : ℝ) / T p j - θ| ≤ δ
      rw [abs_le]
      constructor <;> linarith
    obtain ⟨b1, b2⟩ := h2 i' e he hb (not_le.1 hc)
    rcases h3 b1 with h | h <;> omega

/-- The height y of the side s was made by the step i of the window. -/
structure Made (p : PrimaryData Ω) (ω : Ω) (a : S12.Address) (f f' : ℕ → ℕ) (s : Fin 2) (j y i : ℕ) : Prop where
  first : f j ≤ i
  last : i < f' j
  low : len p ω a j i s ≤ y
  high : ∀ k, i < k → k ≤ f' j → y < len p ω a j k s

theorem Made.mono {f f' : ℕ → ℕ} {s : Fin 2} {j y y' i i' : ℕ} (H : Made p ω a f f' s j y i) (H' : Made p ω a f f' s j y' i') (h : y ≤ y') : i ≤ i' := by
  by_contra hn
  have := H'.high i (not_le.1 hn) H.last.le
  have := H.low
  omega

/-- Every new height was made. -/
theorem made_ex {f f' : ℕ → ℕ} {s : Fin 2} {j y : ℕ} (hle : f j ≤ f' j) (h1 : mn p ω a f f' s j ≤ y) (h2 : y < len p ω a j (f' j) s) : ∃ i, Made p ω a f f' s j y i := by
  obtain ⟨i₀, hi₀⟩ := mn_arg (p := p) (ω := ω) (a := a) f f' s
  obtain ⟨b1, b2, b3⟩ := hi₀ j hle
  let F := (Finset.Icc (f j) (f' j)).filter fun i => len p ω a j i s ≤ y
  have hF : F.Nonempty := ⟨i₀ j, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨b1, b2⟩, b3 ▸ h1⟩⟩
  have hm := Finset.mem_filter.1 (F.max'_mem hF)
  have hm' := Finset.mem_Icc.1 hm.1
  refine ⟨F.max' hF, hm'.1, lt_of_le_of_ne hm'.2 fun h => ?_, hm.2, fun k h3 h4 => ?_⟩
  · have := hm.2; rw [h] at this; omega
  · by_contra h5
    exact absurd (F.le_max' k (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hm'.1.trans h3.le, h4⟩, not_lt.1 h5⟩)) (not_le.2 h3)

/-- Steps with a given limit time where the length approaches the value of the path. -/
theorem steps_at (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) (hF : Fine (side (path v), life v)) (s : Fin 2) {u : ℝ≥0} (hu : (u : ℝ≥0∞) < life v) :
    ∃ k : ℕ → ℕ, Tendsto (fun j => (k j : ℝ) / T p j) atTop (𝓝 u) ∧ Tendsto (fun j => (len p ω a j (k j) s : ℝ) / p.scale j) atTop (𝓝 (sw v s u)) := by
  by_cases h0 : G (path v) u = 0
  · exact ⟨_, floor_time g u, lim_flat g hv hF hu h0 le_rfl (floor_time g u) s⟩
  · obtain ⟨I, hI⟩ := jump_at g hv hu h0
    have h3 := (at_next h0 hI).tendsto g hv
    exact ⟨_, h3, lim_after g hv hu h0 hI le_rfl h3 (.of_forall fun j => Nat.lt_succ_self _) s⟩

/-- **Two times.** Heights between h and h', whose difference is o(P), were made near θ or θ'. -/
theorem two_times (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) (hF : Fine (side (path v), life v)) {f f' : ℕ → ℕ} {x y : ℝ≥0}
    (W : Win p ω a v f f' x y) (s : Fin 2) {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) {h h' : ℕ → ℕ} (hh : ∀ᶠ j in U, h j ≤ h' j)
    (hd : Tendsto (fun j => ((h' j : ℝ) - h j) / p.scale j) U (𝓝 0)) (hm : ∀ᶠ j in U, ∀ y, h j ≤ y → y ≤ h' j → ∃ i, Made p ω a f f' s j y i) :
    ∃ θ θ' : ℝ≥0, (θ : ℝ≥0∞) < life v ∧ (θ' : ℝ≥0∞) < life v ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ j in U, ∀ y i, h j ≤ y → y ≤ h' j → Made p ω a f f' s j y i →
      |(i : ℝ) / T p j - θ| < δ ∨ |(i : ℝ) / T p j - θ'| < δ := by
  have hT := hU ((T_atTop g.scale).eventually_gt_atTop 0)
  have hP := hU (g.scale.eventually_gt_atTop 0)
  have pick : ∀ q : ℕ → ℕ → ℕ → Prop, (∀ᶠ j in U, ∃ y i, q j y i) → ∃ Y I : ℕ → ℕ, ∀ᶠ j in U, q j (Y j) (I j) := fun q hq => by
    have : ∀ j, ∃ y i, (∃ y i, q j y i) → q j y i := fun j => by
      by_cases h : ∃ y i, q j y i
      · obtain ⟨y, i, h⟩ := h; exact ⟨y, i, fun _ => h⟩
      · exact ⟨0, 0, fun h' => absurd h' h⟩
    choose Y I hI using this
    exact ⟨Y, I, hq.mono fun j hj => hI j hj⟩
  obtain ⟨Y₁, c, hc⟩ := pick (fun j y i => y = h j ∧ Made p ω a f f' s j y i) (by
    filter_upwards [hh, hm] with j q1 q2
    obtain ⟨i, hi⟩ := q2 _ le_rfl q1
    exact ⟨_, i, rfl, hi⟩)
  obtain ⟨Y₂, c', hc'⟩ := pick (fun j y i => y = h' j ∧ Made p ω a f f' s j y i) (by
    filter_upwards [hh, hm] with j q1 q2
    obtain ⟨i, hi⟩ := q2 _ q1 le_rfl
    exact ⟨_, i, rfl, hi⟩)
  have mc : ∀ᶠ j in U, Made p ω a f f' s j (h j) (c j) := hc.mono fun j q => q.1 ▸ q.2
  have mc' : ∀ᶠ j in U, Made p ω a f f' s j (h' j) (c' j) := hc'.mono fun j q => q.1 ▸ q.2
  obtain ⟨θ, α, -, -, t1, t2, -, -⟩ := seen g hv hF W s hU (mc.mono fun j q => q.first) (mc.mono fun j q => q.last.le)
  obtain ⟨θ', β', -, -, u1, u2, u3, -⟩ := seen g hv hF W s hU (mc'.mono fun j q => q.first) (mc'.mono fun j q => q.last.le)
  refine ⟨θ, θ', t1, u1, fun δ hδ => ?_⟩
  by_contra hn
  obtain ⟨Y, i, hi⟩ := pick (fun j y i => h j ≤ y ∧ y ≤ h' j ∧ Made p ω a f f' s j y i ∧ δ ≤ |(i : ℝ) / T p j - θ| ∧ δ ≤ |(i : ℝ) / T p j - θ'|) (by
    refine (Ultrafilter.eventually_not.2 hn).mono fun j q => ?_
    push Not at q
    exact q)
  obtain ⟨θ₂, β, -, -, w1, w2, w3, -⟩ := seen g hv hF W s hU (hi.mono fun j q => q.2.2.1.first) (hi.mono fun j q => q.2.2.1.last.le)
  have far : ∀ {τ : ℝ≥0}, (∀ᶠ j in U, δ ≤ |(i j : ℝ) / T p j - τ|) → θ₂ ≠ τ := by
    rintro τ q rfl
    have := ge_of_tendsto ((w2.time.sub_const (θ₂ : ℝ)).abs) q
    rw [sub_self, abs_zero] at this
    linarith
  have le_of : ∀ {i k : ℕ → ℕ} {σ τ : ℝ≥0}, Tendsto (fun j => (i j : ℝ) / T p j) U (𝓝 σ) → Tendsto (fun j => (k j : ℝ) / T p j) U (𝓝 τ) → (∀ᶠ j in U, i j ≤ k j) → σ ≤ τ :=
    fun q1 q2 q3 => NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto q1 q2 (by
      filter_upwards [q3, hT] with j r1 r2 using div_le_div_of_nonneg_right (by exact_mod_cast r1) r2.le))
  have a1 : θ < θ₂ := lt_of_le_of_ne (le_of t2.time w2.time (by filter_upwards [mc, hi] with j q1 q2 using q1.mono q2.2.2.1 q2.1)) (far (hi.mono fun j q => q.2.2.2.1)).symm
  have a2 : θ₂ < θ' := lt_of_le_of_ne (le_of w2.time u2.time (by filter_upwards [mc', hi] with j q1 q2 using q2.2.2.1.mono q1 q2.2.1)) (far (hi.mono fun j q => q.2.2.2.2))
  have ct : ∀ {i k : ℕ → ℕ} {σ τ : ℝ≥0}, Tendsto (fun j => (i j : ℝ) / T p j) U (𝓝 σ) → Tendsto (fun j => (k j : ℝ) / T p j) U (𝓝 τ) → σ < τ → ∀ᶠ j in U, i j < k j :=
    fun q1 q2 q3 => lt_ev g (J := id) (tendsto_id.mono_left hU) q1 q2 (NNReal.coe_lt_coe.2 q3)
  -- the level
  have lev : Tendsto (fun j => (h j : ℝ) / p.scale j) U (𝓝 β) := by
    have e1 := w3.sub hd
    rw [sub_zero] at e1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' e1 w3 ?_ ?_
    · filter_upwards [hi, hP] with j q1 q2
      rw [← sub_div]
      have h1 : (len p ω a j (i j) s : ℝ) ≤ h' j := by exact_mod_cast q1.2.2.1.low.trans q1.2.1
      exact div_le_div_of_nonneg_right (by linarith) q2.le
    · filter_upwards [hi, hP, mc, ct t2.time w2.time a1] with j q1 q2 q3 q4
      exact div_le_div_of_nonneg_right (by exact_mod_cast (q3.high _ q4 q1.2.2.1.last.le).le) q2.le
  have e2 : β' = β := by
    refine tendsto_nhds_unique u3 (tendsto_of_tendsto_of_tendsto_of_le_of_le' lev (show Tendsto (fun j => (h j : ℝ) / p.scale j + ((h' j : ℝ) - h j) / p.scale j) U (𝓝 β) by
      simpa using lev.add hd) ?_ ?_)
    · filter_upwards [hP, mc, mc', ct t2.time u2.time (a1.trans a2)] with j q2 q3 q5 q4
      exact div_le_div_of_nonneg_right (by exact_mod_cast (q3.high _ q4 q5.last.le).le) q2.le
    · filter_upwards [hP, mc'] with j q2 q3
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by have : (len p ω a j (c' j) s : ℝ) ≤ h' j := by exact_mod_cast q3.low
                                           linarith) q2.le
  -- the side is above the level between the two times
  have abv : ∀ u, θ < u → u < θ' → β ≤ sw v s u := fun u b1 b2 => by
    obtain ⟨k, hk, hk'⟩ := steps_at g hv hF s ((ENNReal.coe_lt_coe.2 b2).trans u1)
    refine le_of_tendsto_of_tendsto lev (hk'.mono_left hU) ?_
    filter_upwards [hP, mc, mc', ct t2.time (hk.mono_left hU) b1, ct (hk.mono_left hU) u2.time b2] with j q1 q2 q3 q4 q5
    exact div_le_div_of_nonneg_right (by exact_mod_cast (q2.high _ q4 (q5.trans q3.last).le).le) q1.le
  obtain ⟨s', hne, -⟩ := other s
  exact hF θ₂ θ' β u1 ⟨s, s', hne, .inr (.inr (.inr (.inr (.inr ⟨a2, .inl ⟨w2.val g hv w1, .inr (.inr
    ⟨⟨θ, a1, fun r hr => abv r hr.1 (hr.2.trans a2)⟩, θ', a2, fun r hr => abv r (a1.trans hr.1) hr.2⟩)⟩, e2 ▸ u2.val g hv u1⟩))))⟩

end CriticalFK.P2242
#print axioms CriticalFK.P2242.two_times
