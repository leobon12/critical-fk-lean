import CriticalFK.P2218Near
import CriticalFK.P1644Compare

/-! P2218, part 3: slots which are taken off at one time θ. Away from the jump step they are near the active edges of that moment (`off_act`, `act_act`, `act_pre`). At the jump step they go into one child; the loss c is the one of the rim of this
child (`jump_pair`, `jump_top`, `jump_bot`). Together: two slots of one side with the same limit height and the same limit time have the distance at most c, and 0 if none leaves at the jump step (`same_time`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2218
open I01 S08 S03 S48 P1153 P1374 P1644 P1376 P2178
open P1798 (sg state_ex state_next)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {a : S12.Address} {v : S12.PrimaryNode} {n : S12.Address}

/-- What is used of one caller of a good sample. -/
structure Ctx (y : RawSurfaceData Ω) (ω : Ω) (a : S12.Address) (v : S12.PrimaryNode) (n : S12.Address) : Prop where
  fit : P1860.Fit y ω
  tree : (y.primary.limit ω).tree a = .inr v
  fine : Fine (side (path v), life v)
  name : P873.Follows y.primary ω n a

/-- The limit time of a family of steps. -/
abbrev Time (y : RawSurfaceData Ω) (U : Filter ℕ) (i : ℕ → ℕ) (θ : ℝ≥0) : Prop := Tendsto (fun j => (i j : ℝ) / T y.primary j) U (𝓝 (θ : ℝ))

/-- The limit of a family of heights, in units of the scale. -/
abbrev Hgt (y : RawSurfaceData Ω) (U : Filter ℕ) (u : ℕ → ℕ) (h : ℝ) : Prop := Tendsto (fun j => (u j : ℝ) / y.primary.scale j) U (𝓝 h)

/-- **Close places of the rim of a have edges at distance at most c.** -/
def Rnd (y : RawSurfaceData Ω) (ω : Ω) (c : ℝ) (a : S12.Address) : Prop := ∀ U : Filter ℕ, U ≤ atTop → ∀ n m ℓ ℓ' : ℕ → ℕ, (∀ᶠ j in U, RimAt y ω j a (n j) (ℓ j)) → (∀ᶠ j in U, RimAt y ω j a (m j) (ℓ' j)) →
  Tendsto (fun j => |(n j : ℝ) - m j| / y.primary.scale j) U (𝓝 0) → Cl y ω U c ℓ ℓ'

variable {U : Filter ℕ}

theorem lim_le [U.NeBot] (hs : Tendsto y.primary.scale atTop atTop) (hU : U ≤ atTop) {u w : ℕ → ℕ} {h x : ℝ} (hu : Hgt y U u h) (hw : Hgt y U w x) (h' : ∀ᶠ j in U, u j ≤ w j) : h ≤ x :=
  le_of_tendsto_of_tendsto hu hw (by filter_upwards [h', hU (hs.eventually_gt_atTop 0)] with j h1 h2 using div_le_div_of_nonneg_right (by exact_mod_cast h1) h2.le)

theorem diff_lim {u w : ℕ → ℕ} {h : ℝ} (hu : Hgt y U u h) (hw : Hgt y U w h) (hs : Tendsto y.primary.scale atTop atTop) (hU : U ≤ atTop) : Tendsto (fun j => |(u j : ℝ) - w j| / y.primary.scale j) U (𝓝 0) := by
  have h1 := (hu.sub hw).abs
  rw [sub_self, abs_zero] at h1
  refine h1.congr' ?_
  filter_upwards [hU (hs.eventually_gt_atTop 0)] with j hj
  rw [← sub_div, abs_div, abs_of_pos hj]

theorem diff_le {d d' : ℕ → ℝ} (hs : Tendsto y.primary.scale atTop atTop) (hU : U ≤ atTop) (h : Tendsto (fun j => d j / y.primary.scale j) U (𝓝 0)) (h0 : ∀ᶠ j in U, 0 ≤ d' j ∧ d' j ≤ d j) :
    Tendsto (fun j => d' j / y.primary.scale j) U (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ h <;> filter_upwards [h0, hU (hs.eventually_gt_atTop 0)] with j h1 h2
  · exact div_nonneg h1.1 h2.le
  · exact div_le_div_of_nonneg_right h1.2 h2.le

variable (C : Ctx y ω a v n)
include C

theorem Ctx.base : Base y.primary ω := C.fit.sam.fine.base

theorem Ctx.life_pos : 0 < (life v).toReal := ENNReal.toReal_pos (P1160.node_good C.fit.sam.fine.good C.tree).life_pos.ne' (C.base.life a v C.tree)

/-- The steps of a time before the end exist. -/
theorem Ctx.steps (hU : U ≤ atTop) {i : ℕ → ℕ} {θ : ℝ≥0} (hθ : (θ : ℝ≥0∞) < life v) (hi : Time y U i θ) : ∀ᶠ j in U, i j < (requestTrace (y.primary.finite j ω) a).length := by
  have h1 := (node_parts C.base.scale C.tree (C.base.node a) (C.base.life a v C.tree)).2.1.mono_left hU
  have h2 : (θ : ℝ) < (life v).toReal := by rw [← ENNReal.coe_toReal]; exact (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top (C.base.life a v C.tree)).2 hθ
  filter_upwards [hi.eventually_lt h1 h2, hU ((T_atTop C.base.scale).eventually_gt_atTop 0)] with j h3 h4
  exact_mod_cast (div_lt_div_iff_of_pos_right h4).1 h3

theorem Ctx.ev : ∀ᶠ j in atTop, mosaicCaller (y.primary.finite j ω) n = finiteCaller (y.primary.finite j ω) a ∧ 0 < (requestTrace (y.primary.finite j ω) a).length := by
  have hl : (0 : ℝ≥0∞) < life v := (ENNReal.toReal_pos_iff.1 C.life_pos).1
  have := C.steps le_rfl (i := fun _ => 0) (θ := 0) (by simpa using hl) (by simp [Time])
  filter_upwards [C.name, this] with j h1 h2 using ⟨h1, h2⟩

/-- Steps on one side of the jump take off small sets. -/
theorem Ctx.run (hU : U ≤ atTop) {i i' I : ℕ → ℕ} {θ : ℝ≥0} (hi : Time y U i θ) (hi' : Time y U i' θ) (hI : G (path v) θ ≠ 0 → At y.primary ω a v I θ)
    (h : ∀ᶠ j in U, G (path v) θ ≠ 0 → max (i j) (i' j) < I j ∨ I j < min (i j) (i' j)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in U, Small ε (y.primary.placement ω j '' exploredCell (y.primary.finite j ω) a (min (i j) (i' j)) (max (i j) (i' j) + 1)) := by
  obtain ⟨δ, hδ, h1⟩ := run_small C.base C.tree C.fit.sam.fine.sweep hε θ
  exact h1 θ (by simpa using hδ) U id i i' I hU hi hi' hI h

/-- **A slot which leaves away from the jump step is near the active edge.** -/
theorem Ctx.off_act (hU : U ≤ atTop) {i I u ℓ : ℕ → ℕ} {k : Fin 2} {θ : ℝ≥0} (hθ : (θ : ℝ≥0∞) < life v) (hi : Time y U i θ) (hI : G (path v) θ ≠ 0 → At y.primary ω a v I θ) (hne : G (path v) θ ≠ 0 → ∀ᶠ j in U, i j ≠ I j)
    (hon : ∀ᶠ j in U, On (y.primary.finite j ω) a k (i j) (u j) (ℓ j) ∧ Len (y.primary.finite j ω) a k (i j + 1) ≤ u j) : Cl y ω U 0 ℓ (fun j => act (y.primary.finite j ω) a (i j)) := by
  have key : ∀ᶠ j in U, Link (ST1.representative (y.primary.finite j ω).2.1.1.1) 2 (ℓ j) (act (y.primary.finite j ω) a (i j)) ∨ ((∃ q ∈ exploredCell (y.primary.finite j ω) a (i j) (i j + 1), q ∈ edge y ω j (ℓ j)) ∧
      ∃ q ∈ exploredCell (y.primary.finite j ω) a (i j) (i j + 1), q ∈ edge y ω j (act (y.primary.finite j ω) a (i j))) := by
    filter_upwards [hon, C.steps hU hθ hi, hU C.ev] with j ⟨h1, h2⟩ h3 ⟨h4, h5⟩
    have he := List.getElem?_eq_getElem h3
    exact (off_in h4 he h1 h2).imp_right fun h => ⟨h, act_in h4 h5 le_rfl (Nat.lt_succ_self _) he⟩
  refine Cl.split (fun j => Link (ST1.representative (y.primary.finite j ω).2.1.1.1) 2 (ℓ j) (act (y.primary.finite j ω) a (i j))) (Cl.link C.fit (inf_le_left.trans hU) 2 (eventually_inf_principal.2 (.of_forall fun j h => h)))
    (Cl.touch C.fit (inf_le_left.trans hU) fun ε hε => eventually_inf_principal.2 ?_)
  have hr := C.run hU hi hi hI (by
    by_cases h0 : G (path v) θ = 0
    · exact .of_forall fun j h => absurd h0 h
    · filter_upwards [hne h0] with j h _
      rw [max_self, min_self]; exact lt_or_gt_of_ne h) hε
  filter_upwards [key, hr] with j h1 h2 h3
  rw [max_self, min_self] at h2
  exact ⟨_, h2, h1.resolve_left h3⟩

/-- Active edges of steps on one side of the jump. -/
theorem Ctx.act_act (hU : U ≤ atTop) {i i' I : ℕ → ℕ} {θ : ℝ≥0} (hθ : (θ : ℝ≥0∞) < life v) (hi : Time y U i θ) (hi' : Time y U i' θ) (hI : G (path v) θ ≠ 0 → At y.primary ω a v I θ)
    (h : ∀ᶠ j in U, G (path v) θ ≠ 0 → max (i j) (i' j) < I j ∨ I j < min (i j) (i' j)) : Cl y ω U 0 (fun j => act (y.primary.finite j ω) a (i j)) (fun j => act (y.primary.finite j ω) a (i' j)) := by
  refine Cl.touch C.fit hU fun ε hε => ?_
  filter_upwards [C.run hU hi hi' hI h hε, C.steps hU hθ hi, C.steps hU hθ hi', hU C.ev] with j h1 h2 h3 ⟨h4, h5⟩
  exact ⟨_, h1, act_in h4 h5 (min_le_left _ _) (by omega) (List.getElem?_eq_getElem h2), act_in h4 h5 (min_le_right _ _) (by omega) (List.getElem?_eq_getElem h3)⟩

/-- An active edge before the jump step and the one at it. -/
theorem Ctx.act_pre (hU : U ≤ atTop) {i I : ℕ → ℕ} {θ : ℝ≥0} (hθ : (θ : ℝ≥0∞) < life v) (hi : Time y U i θ) (hI : At y.primary ω a v I θ)
    (h : ∀ᶠ j in U, i j < I j) : Cl y ω U 0 (fun j => act (y.primary.finite j ω) a (i j)) (fun j => act (y.primary.finite j ω) a (I j)) := by
  have tI : Time y U I θ := (at_tendsto C.base C.tree hI).mono_left hU
  have tI' : Time y U (fun j => I j - 1) θ := by
    have h3 := tI.sub (((tendsto_const_nhds (x := (1:ℝ))).div_atTop (T_atTop C.base.scale)).mono_left hU)
    rw [sub_zero] at h3
    refine h3.congr' (h.mono fun j hj => ?_)
    change (I j : ℝ) / T y.primary j - 1 / T y.primary j = ((I j - 1 : ℕ) : ℝ) / T y.primary j
    rw [Nat.cast_sub (by omega), sub_div, Nat.cast_one]
  refine Cl.touch C.fit hU fun ε hε => ?_
  filter_upwards [C.run hU hi tI' (fun _ => hI) (h.mono fun j hj _ => .inl (by omega)) hε, h, C.steps hU hθ hi, C.steps hU hθ tI, hU C.ev] with j h1 h2 h3 h3' ⟨h4, h5⟩
  obtain ⟨z, hz⟩ := state_ex (List.getElem?_eq_getElem h3')
  rw [min_eq_left (by omega), show max (i j) (I j - 1) + 1 = I j by omega] at h1
  exact ⟨_, h1, act_in h4 h5 le_rfl h2 (List.getElem?_eq_getElem h3), act_next h4 h2 hz⟩

/-! ### At the jump step -/

section jump
variable {c : ℝ} {I : ℕ → ℕ} {θ : ℝ≥0} (hU : U ≤ atTop) (hθ : (θ : ℝ≥0∞) < life v) (h0 : G (path v) θ ≠ 0) (hI : At y.primary ω a v I θ) (hK : ∀ i, Rnd y ω c (P873.child a i)) {k : Fin 2}
include hU hθ h0 hI hK

/-- Two slots in the child. -/
theorem Ctx.rim_pair {u u' ℓ ℓ' : ℕ → ℕ} (h : ∀ᶠ j in U, On (y.primary.finite j ω) a k (I j) (u j) (ℓ j) ∧ Len (y.primary.finite j ω) a k (I j + 1) + 2 ≤ u j)
    (h' : ∀ᶠ j in U, On (y.primary.finite j ω) a k (I j) (u' j) (ℓ' j) ∧ Len (y.primary.finite j ω) a k (I j + 1) + 2 ≤ u' j) (hd : Tendsto (fun j => |(u j : ℝ) - u' j| / y.primary.scale j) U (𝓝 0)) : Cl y ω U c ℓ ℓ' := by
  have hl := lt_top (C.base.life a v C.tree) hθ
  obtain ⟨I', m, hI', hm⟩ := jump_kid C.base C.tree (NNReal.coe_le_coe.1 (by linarith)) h0
  have key : ∀ {u ℓ : ℕ → ℕ}, (∀ᶠ j in U, On (y.primary.finite j ω) a k (I j) (u j) (ℓ j) ∧ Len (y.primary.finite j ω) a k (I j + 1) + 2 ≤ u j) → ∀ᶠ j in U, RimAt y ω j (P873.child a m) (place (y.primary.finite j ω) a k (I j) (u j)) (ℓ j) := by
    intro u ℓ h
    filter_upwards [h, hU hm, hU (hI'.same C.base C.tree hI), hU C.ev] with j ⟨h1, h2⟩ ⟨e, d, a1, _, a3⟩ h3 ⟨h4, _⟩
    rw [h3] at a1
    rcases gone h4 a1 h1 (by omega) with h5 | ⟨-, -, h5⟩
    · omega
    · exact ⟨_, a3, by rw [P505.detachedCaller_disk]; exact h5⟩
  refine hK m U hU _ _ _ _ (key h) (key h') (hd.congr' ?_)
  filter_upwards [h, h'] with j ⟨h1, h2⟩ ⟨h1', h2'⟩
  have b1 := h1.lt
  have b2 := h1'.lt
  congr 1
  unfold place
  split_ifs
  · have e1 : ((Len (y.primary.finite j ω) a k (I j) - 1 - u j : ℕ) : ℝ) + u j + 1 = Len (y.primary.finite j ω) a k (I j) := by exact_mod_cast (show Len (y.primary.finite j ω) a k (I j) - 1 - u j + u j + 1 = _ by omega)
    have e2 : ((Len (y.primary.finite j ω) a k (I j) - 1 - u' j : ℕ) : ℝ) + u' j + 1 = Len (y.primary.finite j ω) a k (I j) := by exact_mod_cast (show Len (y.primary.finite j ω) a k (I j) - 1 - u' j + u' j + 1 = _ by omega)
    rw [abs_sub_comm]; congr 1; linarith
  · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    congr 1; ring

/-- One slot in the child, the other one at its foot. -/
theorem Ctx.foot_pair {u u' ℓ ℓ' : ℕ → ℕ} (h : ∀ᶠ j in U, On (y.primary.finite j ω) a k (I j) (u j) (ℓ j) ∧ Len (y.primary.finite j ω) a k (I j + 1) ≤ u j ∧ u j < Len (y.primary.finite j ω) a k (I j + 1) + 2)
    (h' : ∀ᶠ j in U, On (y.primary.finite j ω) a k (I j) (u' j) (ℓ' j) ∧ Len (y.primary.finite j ω) a k (I j + 1) + 2 ≤ u' j) (hd : Tendsto (fun j => |(u j : ℝ) - u' j| / y.primary.scale j) U (𝓝 0)) : Cl y ω U c ℓ ℓ' := by
  set w : ℕ → ℕ := fun j => Len (y.primary.finite j ω) a k (I j + 1) + 2 with hw
  have hon : ∀ᶠ j in U, On (y.primary.finite j ω) a k (I j) (w j) (lab (y.primary.finite j ω) a k (I j) (w j)) := h'.mono fun j h => lab_of (h.1.down h.2)
  have h1 : Cl y ω U c (fun j => lab (y.primary.finite j ω) a k (I j) (w j)) ℓ' := by
    refine C.rim_pair hU hθ h0 hI hK (hon.mono fun j h => ⟨h, le_rfl⟩) h' (diff_le C.base.scale hU hd ?_)
    filter_upwards [h, h'] with j ⟨_, _, h2⟩ ⟨_, h3⟩
    have h3' : w j ≤ u' j := h3
    have h2' : u j < w j := h2
    refine ⟨abs_nonneg _, ?_⟩
    rw [abs_sub_comm, abs_sub_comm (u j : ℝ), abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast h3')), abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast (h2'.le.trans h3')))]
    have : (u j : ℝ) ≤ w j := by exact_mod_cast h2'.le
    linarith
  refine Cl.left (Cl.link C.fit hU 5 ?_) h1 ?_
  · filter_upwards [h, hon, C.steps hU hθ ((at_tendsto C.base C.tree hI).mono_left hU), hU C.ev] with j ⟨a1, a2, a3⟩ a4 a5 ⟨a6, a7⟩
    have he := List.getElem?_eq_getElem a5
    obtain ⟨q, hq⟩ := a4.down (Nat.le_succ (Len (y.primary.finite j ω) a k (I j + 1) + 1))
    have b1 := (gone a6 he a1 a2).resolve_right fun h => by omega
    have b2 := (gone a6 he hq (by omega)).resolve_right fun h => by omega
    exact (b1.2.1.trans b2.2.1.symm).trans (Link.one (side_meet a6 a7 hq a4))
  · filter_upwards [hon, hU C.ev, C.steps hU hθ ((at_tendsto C.base C.tree hI).mono_left hU)] with j a1 ⟨a2, a3⟩ a4
    obtain ⟨z, hz⟩ := state_ex (List.getElem?_eq_getElem a4)
    exact (on_cell a2 a3 a1 hz).1

/-- **Two slots which leave at the jump step.** -/
theorem Ctx.jump_pair (hc : 0 ≤ c) {u u' ℓ ℓ' : ℕ → ℕ} (h : ∀ᶠ j in U, On (y.primary.finite j ω) a k (I j) (u j) (ℓ j) ∧ Len (y.primary.finite j ω) a k (I j + 1) ≤ u j)
    (h' : ∀ᶠ j in U, On (y.primary.finite j ω) a k (I j) (u' j) (ℓ' j) ∧ Len (y.primary.finite j ω) a k (I j + 1) ≤ u' j) (hd : Tendsto (fun j => |(u j : ℝ) - u' j| / y.primary.scale j) U (𝓝 0)) : Cl y ω U c ℓ ℓ' := by
  have hd' : Tendsto (fun j => |(u' j : ℝ) - u j| / y.primary.scale j) U (𝓝 0) := by simpa only [abs_sub_comm] using hd
  refine Cl.split (fun j => u j < Len (y.primary.finite j ω) a k (I j + 1) + 2) (Cl.split (fun j => u' j < Len (y.primary.finite j ω) a k (I j + 1) + 2) ?_ ?_) (Cl.split (fun j => u' j < Len (y.primary.finite j ω) a k (I j + 1) + 2) ?_ ?_)
  all_goals set P := fun j => u j < Len (y.primary.finite j ω) a k (I j + 1) + 2 with hP
  all_goals set P' := fun j => u' j < Len (y.primary.finite j ω) a k (I j + 1) + 2 with hP'
  · have hV : U ⊓ 𝓟 {j | P j} ⊓ 𝓟 {j | P' j} ≤ U := inf_le_left.trans inf_le_left
    refine (Cl.link C.fit (hV.trans hU) 4 ?_).le hc
    refine eventually_inf_principal.2 (eventually_inf_principal.2 ?_)
    filter_upwards [h, h', C.steps hU hθ ((at_tendsto C.base C.tree hI).mono_left hU), hU C.ev] with j ⟨a1, a2⟩ ⟨a1', a2'⟩ a5 ⟨a6, _⟩ p p'
    have he := List.getElem?_eq_getElem a5
    simp only [hP, hP'] at p p'
    have b1 := (gone a6 he a1 a2).resolve_right fun h => by omega
    have b2 := (gone a6 he a1' a2').resolve_right fun h => by omega
    exact b1.2.1.trans b2.2.1.symm
  · have hV : U ⊓ 𝓟 {j | P j} ⊓ 𝓟 {j | ¬ P' j} ≤ U := inf_le_left.trans inf_le_left
    refine C.foot_pair (hV.trans hU) hθ h0 hI hK (u := u) (u' := u') (k := k) ?_ ?_ (hd.mono_left hV) <;> refine eventually_inf_principal.2 (eventually_inf_principal.2 ?_)
    · filter_upwards [h] with j a1 p _ using ⟨a1.1, a1.2, p⟩
    · filter_upwards [h'] with j a1 _ p using ⟨a1.1, not_lt.1 p⟩
  · have hV : U ⊓ 𝓟 {j | ¬ P j} ⊓ 𝓟 {j | P' j} ≤ U := inf_le_left.trans inf_le_left
    refine (C.foot_pair (hV.trans hU) hθ h0 hI hK (u := u') (u' := u) (k := k) ?_ ?_ (hd'.mono_left hV)).symm <;> refine eventually_inf_principal.2 (eventually_inf_principal.2 ?_)
    · filter_upwards [h'] with j a1 _ p using ⟨a1.1, a1.2, p⟩
    · filter_upwards [h] with j a1 p _ using ⟨a1.1, not_lt.1 p⟩
  · have hV : U ⊓ 𝓟 {j | ¬ P j} ⊓ 𝓟 {j | ¬ P' j} ≤ U := inf_le_left.trans inf_le_left
    refine C.rim_pair (hV.trans hU) hθ h0 hI hK (u := u) (u' := u') (k := k) ?_ ?_ (hd.mono_left hV) <;> refine eventually_inf_principal.2 (eventually_inf_principal.2 ?_)
    · filter_upwards [h] with j a1 p _ using ⟨a1.1, not_lt.1 p⟩
    · filter_upwards [h'] with j a1 _ p using ⟨a1.1, not_lt.1 p⟩

/-- A slot which leaves at the jump step close to the top is near the active edge. -/
theorem Ctx.jump_top (hc : 0 ≤ c) {u ℓ : ℕ → ℕ} (h : ∀ᶠ j in U, On (y.primary.finite j ω) a k (I j) (u j) (ℓ j) ∧ Len (y.primary.finite j ω) a k (I j + 1) ≤ u j)
    (hd : Tendsto (fun j => |(u j : ℝ) - Len (y.primary.finite j ω) a k (I j)| / y.primary.scale j) U (𝓝 0)) : Cl y ω U c ℓ (fun j => act (y.primary.finite j ω) a (I j)) := by
  set w : ℕ → ℕ := fun j => Len (y.primary.finite j ω) a k (I j) - 1 with hw
  have hon : ∀ᶠ j in U, On (y.primary.finite j ω) a k (I j) (w j) (lab (y.primary.finite j ω) a k (I j) (w j)) := h.mono fun j h => by
    have := h.1.lt
    obtain ⟨z, hz, -⟩ := id h.1
    exact lab_of (on_of hz (by simp only [hw]; omega))
  refine Cl.right (ℓ' := fun j => lab (y.primary.finite j ω) a k (I j) (w j)) (C.jump_pair hU hθ h0 hI hK hc h (u' := w) ?_ (diff_le C.base.scale hU hd ?_)) (Cl.link C.fit hU 1 ?_) ?_
  · filter_upwards [h, hon] with j h1 h2
    have := h1.1.lt
    exact ⟨h2, by simp only [hw]; omega⟩
  · filter_upwards [h] with j h1
    have := h1.1.lt
    refine ⟨abs_nonneg _, ?_⟩
    simp only [hw]
    rw [Nat.cast_sub (by omega), abs_sub_comm, abs_sub_comm (u j : ℝ)]
    have h2 : (u j : ℝ) + 1 ≤ Len (y.primary.finite j ω) a k (I j) := by exact_mod_cast this
    rw [Nat.cast_one, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · filter_upwards [h, hon, hU C.ev] with j h1 h2 ⟨h3, h4⟩
    have := h1.1.lt
    obtain ⟨z, hz, -⟩ := id h1.1
    exact Link.one (top_meet h3 h4 h2 (by simp only [hw]; omega) (act_of hz))
  · filter_upwards [hon, hU C.ev] with j a1 ⟨a2, a3⟩
    obtain ⟨z, hz, -⟩ := id a1
    exact (on_cell a2 a3 a1 hz).1

/-- A slot which leaves at the jump step close to the foot is near the next active edge. -/
theorem Ctx.jump_bot (hc : 0 ≤ c) {u ℓ : ℕ → ℕ} (h : ∀ᶠ j in U, On (y.primary.finite j ω) a k (I j) (u j) (ℓ j) ∧ Len (y.primary.finite j ω) a k (I j + 1) ≤ u j)
    (hd : Tendsto (fun j => |(u j : ℝ) - Len (y.primary.finite j ω) a k (I j + 1)| / y.primary.scale j) U (𝓝 0)) : Cl y ω U c ℓ (fun j => act (y.primary.finite j ω) a (I j + 1)) := by
  have hon : ∀ᶠ j in U, On (y.primary.finite j ω) a k (I j) (Len (y.primary.finite j ω) a k (I j + 1)) (lab (y.primary.finite j ω) a k (I j) (Len (y.primary.finite j ω) a k (I j + 1))) := h.mono fun j h => lab_of (h.1.down h.2)
  refine Cl.right (C.jump_pair hU hθ h0 hI hK hc h (hon.mono fun j h => ⟨h, le_rfl⟩) hd) (Cl.link C.fit hU 2 ?_) ?_
  · filter_upwards [hon, hU C.ev, C.steps hU hθ ((at_tendsto C.base C.tree hI).mono_left hU)] with j h2 ⟨h3, h4⟩ h5
    exact ((gone h3 (List.getElem?_eq_getElem h5) h2 le_rfl).resolve_right fun h => by omega).2.2
  · filter_upwards [hon, hU C.ev] with j a1 ⟨a2, a3⟩
    obtain ⟨z, hz, -⟩ := id a1
    exact (on_cell a2 a3 a1 hz).1

end jump

end CriticalFK.P2218
