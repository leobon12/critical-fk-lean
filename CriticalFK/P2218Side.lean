import CriticalFK.P2218Same

/-! P2218, part 5: two slots with one limit height and different limit times (`step`): the level is reached at most once more, without a jump, so the loss c occurs only at the last time (`pair`). Hence close slots of one side have
edges at distance at most c, if this holds on the rims of the children (`side_pair`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2218
open I01 S08 S03 S48 P1153 P1374 P1644 P1376 P2178 P143
open P1798 (sg state_ex state_next)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {a : S12.Address} {v : S12.PrimaryNode} {n : S12.Address}

/-- The steps i have at least the limit time Θ. -/
def Up (y : RawSurfaceData Ω) (v : S12.PrimaryNode) (U : Filter ℕ) (i : ℕ → ℕ) (Θ : ℝ≥0∞) : Prop := Θ ≤ life v ∧ ∀ r : ℝ≥0, (r : ℝ≥0∞) < Θ → ∀ᶠ j in U, (r : ℝ) * T y.primary j ≤ i j

/-- Among slots of which the lower one stays and the upper one does not, two neighbours differ. -/
theorem cut {P : ℕ → Prop} {u u' : ℕ} (hu : u ≤ u') (h : P u) (h' : ¬ P u') : ∃ w, u ≤ w ∧ w < u' ∧ P w ∧ ¬ P (w + 1) := by
  induction u' with
  | zero => obtain rfl : u = 0 := by omega
            exact absurd h h'
  | succ m ih =>
    by_cases hm : P m
    · refine ⟨m, ?_, by omega, hm, h'⟩
      rcases hu.lt_or_eq with h1 | rfl
      · omega
      · exact absurd h h'
    · obtain ⟨w, h1, h2, h3⟩ := ih (by rcases hu.lt_or_eq with h1 | rfl; exacts [by omega, absurd h h']) hm
      exact ⟨w, h1, by omega, h3⟩

variable (C : Ctx y ω a v n) {V : Ultrafilter ℕ} (hV : (V : Filter ℕ) ≤ atTop) {k : Fin 2}
include C hV

theorem Ctx.Tpos : ∀ᶠ j in V, 0 < T y.primary j := hV ((T_atTop C.base.scale).eventually_gt_atTop 0)

/-- Steps have a limit time before the end, or they are late. -/
theorem Ctx.time_or (i : ℕ → ℕ) : (∃ θ : ℝ≥0, (θ : ℝ≥0∞) < life v ∧ Time y V i θ) ∨ Up y v V i (life v) := by
  by_cases h : ∀ r : ℝ≥0, (r : ℝ≥0∞) < life v → ∀ᶠ j in V, (r : ℝ) * T y.primary j ≤ i j
  · exact .inr ⟨le_rfl, h⟩
  push Not at h
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨x, ⟨hx0, hx1⟩, hx⟩ := (isCompact_Icc (a := (0:ℝ)) (b := r)).ultrafilter_le_nhds (V.map fun j => (i j : ℝ) / T y.primary j) (by
    rw [le_principal_iff]
    change ∀ᶠ j in (V : Filter ℕ), (i j : ℝ) / T y.primary j ∈ Icc (0:ℝ) r
    filter_upwards [h, C.Tpos hV] with j h1 h2
    exact ⟨div_nonneg (Nat.cast_nonneg _) h2.le, (div_le_iff₀ h2).2 h1.le⟩)
  exact .inl ⟨⟨x, hx0⟩, lt_of_le_of_lt (ENNReal.coe_le_coe.2 (show (⟨x, hx0⟩ : ℝ≥0) ≤ r from hx1)) hr, hx⟩

theorem Ctx.up_time {i : ℕ → ℕ} {θ : ℝ≥0} (hθ : (θ : ℝ≥0∞) < life v) (h : Time y V i θ) : Up y v V i θ := by
  refine ⟨hθ.le, fun r hr => ?_⟩
  filter_upwards [h.eventually_const_lt (NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hr)), C.Tpos hV] with j h1 h2
  exact ((lt_div_iff₀ h2).1 h1).le

omit C hV in
theorem Up.mono {i i' : ℕ → ℕ} {Θ : ℝ≥0∞} (h : Up y v V i Θ) (h' : ∀ᶠ j in V, i j ≤ i' j) : Up y v V i' Θ :=
  ⟨h.1, fun r hr => by filter_upwards [h.2 r hr, h'] with j h1 h2 using h1.trans (by exact_mod_cast h2)⟩

theorem Ctx.up_le {i : ℕ → ℕ} {Θ : ℝ≥0∞} {θ : ℝ≥0} (h : Up y v V i Θ) (h' : Time y V i θ) : Θ ≤ θ := by
  refine le_of_forall_lt fun q hq => ?_
  obtain ⟨r, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hq
  refine h1.trans_le (ENNReal.coe_le_coe.2 (NNReal.coe_le_coe.1 (ge_of_tendsto h' ?_)))
  filter_upwards [h.2 r h2, C.Tpos hV] with j h3 h4 using (le_div_iff₀ h4).2 h3

theorem Ctx.time_le {i i' : ℕ → ℕ} {θ θ' : ℝ≥0} (h : Time y V i θ) (h' : Time y V i' θ') (hi : ∀ᶠ j in V, i j ≤ i' j) : θ ≤ θ' :=
  NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto h h' (by filter_upwards [hi, C.Tpos hV] with j h1 h2 using div_le_div_of_nonneg_right (by exact_mod_cast h1) h2.le))

/-- **Two late slots.** -/
theorem Ctx.late_pair {f u u' ℓ ℓ' i i' : ℕ → ℕ} (h : Lv y ω a k V f u ℓ i) (h' : Lv y ω a k V f u' ℓ' i') (hi : Up y v V i (life v)) (hi' : Up y v V i' (life v)) : Cl y ω V 0 ℓ ℓ' := by
  refine Cl.touch C.fit hV fun ε hε => ?_
  obtain ⟨-, t, h0, h1, h2⟩ := C.fit.sam.fine.stop a ε hε v C.tree
  have h1' : ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < life v := h1
  filter_upwards [h, h', hi.2 _ h1', hi'.2 _ h1', hV h2, hV C.ev] with j ⟨a1, a2, _⟩ ⟨b1, b2, _⟩ a4 b4 h3 ⟨h4, h5⟩
  rw [Real.coe_toNNReal _ h0.le] at a4 b4
  set m := max (f j) ⌈t * T y.primary j⌉₊ with hm
  have hm1 : t * T y.primary j ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have o1 := a2 m (le_max_left _ _) (max_le a1 (Nat.ceil_le.2 a4))
  have o2 := b2 m (le_max_left _ _) (max_le b1 (Nat.ceil_le.2 b4))
  obtain ⟨z, hz, -⟩ := id o1
  obtain ⟨⟨q, hq⟩, c1⟩ := on_cell h4 h5 o1 hz
  obtain ⟨⟨q', hq'⟩, c2⟩ := on_cell h4 h5 o2 hz
  exact ⟨z.disk.cell, h3 m z hm1 hz, ⟨q, c1 hq, hq⟩, q', c2 hq', hq'⟩

section level
variable {f u ℓ i : ℕ → ℕ} {h₀ : ℝ} {s : ℝ≥0} {Θ : ℝ≥0∞} (h : Lv y ω a k V f u ℓ i) (hu : Hgt y V u h₀) (hf : Time y V f s) (hi : Up y v V i Θ)
include h hu hf hi

/-- As long as a slot stays, its side is at least as long as its height. -/
theorem Ctx.above {r : ℝ≥0} (h1 : s < r) (h2 : (r : ℝ≥0∞) < Θ) : h₀ ≤ sw v k r := by
  have hr := h2.trans_le hi.1
  obtain ⟨m, hm, hl⟩ : ∃ m : ℕ → ℕ, Time y V m r ∧ Hgt y V (fun j => Len (y.primary.finite j ω) a k (m j)) (sw v k r) := by
    by_cases h0 : G (path v) r = 0
    · have := (floor_time C.base r).mono_left hV
      exact ⟨_, this, lim_flat C.base C.tree C.fine hr h0 hV this k⟩
    · obtain ⟨I, hI⟩ := jump_at C.base C.tree hr h0
      have := time_succ C.base.scale hV ((at_tendsto C.base C.tree hI).mono_left hV)
      exact ⟨_, this, lim_after C.base C.tree hr h0 hI hV this (.of_forall fun j => Nat.lt_succ_self _) k⟩
  obtain ⟨r', h3, h4⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h2
  refine lim_le C.base.scale hV hu hl ?_
  filter_upwards [h, hi.2 r' h4, hm.eventually_lt_const (NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 h3)), hf.eventually_lt hm (NNReal.coe_lt_coe.2 h1), C.Tpos hV] with j ⟨a1, a2, _⟩ a3 a4 a5 a6
  have b1 : f j ≤ m j := by exact_mod_cast ((div_lt_div_iff_of_pos_right a6).1 a5).le
  have b2 : m j ≤ i j := by exact_mod_cast (((div_lt_iff₀ a6).1 a4).le.trans a3)
  exact (a2 _ b1 b2).lt.le

theorem Ctx.above_at {r : ℝ≥0} (h1 : s ≤ r) (h2 : (r : ℝ≥0∞) < Θ) : h₀ ≤ sw v k r := by
  obtain ⟨r', h3, h4⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h2
  exact P143.le_value_of (side (path v) k).property (ENNReal.coe_lt_coe.1 h3) fun q hq => C.above hV h hu hf hi (h1.trans_lt hq.1) ((ENNReal.coe_lt_coe.2 hq.2).trans h4)

theorem Ctx.above_fwd {r : ℝ≥0} (h1 : s ≤ r) (h2 : (r : ℝ≥0∞) < Θ) : FwdAt (sw v k) r h₀ := by
  obtain ⟨r', h3, h4⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h2
  exact ⟨r', ENNReal.coe_lt_coe.1 h3, fun q hq => C.above hV h hu hf hi (h1.trans_lt hq.1) ((ENNReal.coe_lt_coe.2 hq.2).trans h4)⟩

/-- Another slot of the same limit height which leaves earlier, at a jump time, leaves before the jump step. -/
theorem Ctx.all_pre {w m iw : ℕ → ℕ} (hw : Lv y ω a k V f w m iw) (hh : Hgt y V w h₀) {t : ℝ≥0} (h1 : s ≤ t) (h2 : (t : ℝ≥0∞) < Θ) (ht : Time y V iw t) (h0 : G (path v) t ≠ 0) {I : ℕ → ℕ} (hI : At y.primary ω a v I t) :
    ∀ᶠ j in V, iw j < I j := by
  have hl := h2.trans_le hi.1
  have hA := C.above_at hV h hu hf hi h1 h2
  have hF := C.above_fwd hV h hu hf hi h1 h2
  obtain ⟨k', hne, hs'⟩ := other k
  have no : ¬ sw v k t = h₀ := fun e => no_fwd C.fine hne hs' hl h0 (e.symm ▸ hF)
  have tri : (∀ᶠ j in V, iw j < I j) ∨ (∀ᶠ j in V, iw j = I j) ∨ ∀ᶠ j in V, I j < iw j := by
    rw [← Ultrafilter.eventually_or, ← Ultrafilter.eventually_or]; exact .of_forall fun j => lt_trichotomy _ _
  rcases tri with q | q | q
  · exact q
  · exact absurd (le_antisymm (C.lev_at hV hl hw ht hh h0 hI q).1 hA) no
  · exact absurd (C.lev_post hV hl hw ht hh h0 hI q) no

/-- The level is a value at such a time. -/
theorem Ctx.val_at {w m iw : ℕ → ℕ} (hw : Lv y ω a k V f w m iw) (hh : Hgt y V w h₀) {t : ℝ≥0} (h1 : s ≤ t) (h2 : (t : ℝ≥0∞) < Θ) (ht : Time y V iw t) : Val (sw v k) t h₀ := by
  have hl := h2.trans_le hi.1
  by_cases h0 : G (path v) t = 0
  · exact .inl (C.lev_flat hV hl hw ht hh h0)
  · obtain ⟨I, hI⟩ := jump_at C.base C.tree hl h0
    exact .inr (C.lev_pre hV hl hw ht hh h0 hI (C.all_pre hV h hu hf hi hw hh h1 h2 ht h0 hI))

/-- **The level is a value at most once between the two times.** -/
theorem Ctx.no_two {t t' : ℝ≥0} (h1 : s < t) (h2 : t < t') (h3 : (t' : ℝ≥0∞) < Θ) (hv : Val (sw v k) t h₀) (hv' : Val (sw v k) t' h₀) : False := by
  obtain ⟨k', hne, -⟩ := other k
  have h4 : (t : ℝ≥0∞) < Θ := (ENNReal.coe_lt_coe.2 h2).trans h3
  refine C.fine t t' h₀ (h3.trans_le hi.1) ⟨k, k', hne, .inr (.inr (.inr (.inr (.inr ⟨h2, .inl ⟨hv, .inr (.inr ⟨⟨s, h1, fun r hr => ?_⟩, ?_⟩)⟩, hv'⟩))))⟩
  · exact C.above hV h hu hf hi hr.1 ((ENNReal.coe_lt_coe.2 hr.2).trans h4)
  · exact C.above_fwd hV h hu hf hi h1.le h4

theorem Ctx.free_time {t : ℝ≥0} (h1 : s ≤ t) (h2 : (t : ℝ≥0∞) < Θ) : ∃ τ : ℝ≥0, t < τ ∧ (τ : ℝ≥0∞) < Θ ∧ ∀ r, t < r → r ≤ τ → ¬ Val (sw v k) r h₀ := by
  by_cases he : ∃ t₁ : ℝ≥0, t < t₁ ∧ (t₁ : ℝ≥0∞) < Θ ∧ Val (sw v k) t₁ h₀
  · obtain ⟨t₁, h3, h4, h5⟩ := he
    obtain ⟨τ, h6, h7⟩ := exists_between h3
    exact ⟨τ, h6, (ENNReal.coe_lt_coe.2 h7).trans h4, fun r h8 h9 hr => C.no_two hV h hu hf hi (h1.trans_lt h8) (h9.trans_lt h7) h4 hr h5⟩
  · push Not at he
    obtain ⟨τ, h3, h4⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h2
    exact ⟨τ, ENNReal.coe_lt_coe.1 h3, h4, fun r h8 h9 => he r h8 ((ENNReal.coe_le_coe.2 h9).trans_lt h4)⟩

/-- **One step**: from the upper slot, which leaves at an earlier time t, without loss to a slot between the two which leaves at a later time. -/
theorem Ctx.step {u' ℓ' i' : ℕ → ℕ} (h' : Lv y ω a k V f u' ℓ' i') (hu' : Hgt y V u' h₀) (ho : ∀ᶠ j in V, u j ≤ u' j) {t : ℝ≥0} (ht : Time y V i' t) (h2 : (t : ℝ≥0∞) < Θ) :
    ∃ w m iw : ℕ → ℕ, Lv y ω a k V f w m iw ∧ Hgt y V w h₀ ∧ (∀ᶠ j in V, u j ≤ w j) ∧ Cl y ω V 0 m ℓ' ∧ ∃ τ : ℝ≥0, t < τ ∧ ∀ᶠ j in V, (τ : ℝ) * T y.primary j ≤ iw j := by
  have h1 : s ≤ t := C.time_le hV hf ht (Eventually.mono h' fun j h => h.1)
  obtain ⟨τ, t1, t2, t3⟩ := C.free_time hV h hu hf hi h1 h2
  set m₀ : ℕ → ℕ := fun j => ⌈(τ : ℝ) * T y.primary j⌉₊ with hm₀
  have b1 : ∀ᶠ j in V, m₀ j ≤ i j := (hi.2 τ t2).mono fun j h => Nat.ceil_le.2 h
  have b2 : ∀ᶠ j in V, i' j < m₀ j := by
    filter_upwards [ht.eventually_lt_const (NNReal.coe_lt_coe.2 t1), C.Tpos hV] with j h3 h4
    exact Nat.lt_ceil.2 ((div_lt_iff₀ h4).1 h3)
  let P : ℕ → ℕ → Prop := fun j w => ∀ m, f j ≤ m → m ≤ m₀ j → ∃ l, On (y.primary.finite j ω) a k m w l
  have b3 : ∀ᶠ j in V, ∃ w, u j ≤ w ∧ w < u' j ∧ P j w ∧ ¬ P j (w + 1) := by
    filter_upwards [h, h', ho, b1, b2] with j ⟨_, a2, _⟩ ⟨a4, _, a6⟩ a7 a8 a9
    refine cut a7 (fun m c1 c2 => ⟨_, a2 m c1 (c2.trans a8)⟩) fun hP => ?_
    obtain ⟨l, hl⟩ := hP (i' j + 1) (by omega) (by omega)
    exact a6 l hl
  let w : ℕ → ℕ := fun j => if q : ∃ w, u j ≤ w ∧ w < u' j ∧ P j w ∧ ¬ P j (w + 1) then q.choose else 0
  have hw : ∀ᶠ j in V, u j ≤ w j ∧ w j < u' j ∧ P j (w j) ∧ ¬ P j (w j + 1) := b3.mono fun j q => by
    simp only [w, dite_eq_left q]; exact q.choose_spec
  have o1 : ∀ᶠ j in V, On (y.primary.finite j ω) a k (f j) (w j + 1) (lab (y.primary.finite j ω) a k (f j) (w j + 1)) := by
    filter_upwards [h', hw] with j ⟨a1, a2, _⟩ a4 using lab_of ((a2 _ le_rfl a1).down a4.2.1)
  have o0 : ∀ᶠ j in V, On (y.primary.finite j ω) a k (f j) (w j) (lab (y.primary.finite j ω) a k (f j) (w j)) := o1.mono fun j h => lab_of (h.down (Nat.le_succ _))
  obtain ⟨iw, l0⟩ := lv_exists o0
  obtain ⟨i₂, l1⟩ := lv_exists o1
  have e0 : ∀ᶠ j in V, m₀ j ≤ iw j := by
    filter_upwards [l0, hw] with j ⟨a1, _, a3⟩ a4
    by_contra hn
    obtain ⟨l, hl⟩ := a4.2.2.1 (iw j + 1) (by omega) (by omega)
    exact a3 l hl
  have e1 : ∀ᶠ j in V, i₂ j < m₀ j := by
    filter_upwards [l1, hw] with j ⟨_, a2, _⟩ a4
    by_contra hn
    exact a4.2.2.2 fun m c1 c2 => ⟨_, a2 m c1 (by omega)⟩
  have e2 := l1.order h' (hw.mono fun j h => h.2.1)
  have hh : ∀ {w' : ℕ → ℕ}, (∀ᶠ j in V, u j ≤ w' j ∧ w' j ≤ u' j) → Hgt y V w' h₀ := fun h => by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hu hu' ?_ ?_ <;> filter_upwards [h, hV (C.base.scale.eventually_gt_atTop 0)] with j h1 h2
    · exact div_le_div_of_nonneg_right (by exact_mod_cast h1.1) h2.le
    · exact div_le_div_of_nonneg_right (by exact_mod_cast h1.2) h2.le
  have hw0 := hh (w' := w) (hw.mono fun j h => ⟨h.1, h.2.1.le⟩)
  have hw1 := hh (w' := fun j => w j + 1) (hw.mono fun j h => ⟨h.1.trans (Nat.le_succ _), h.2.1⟩)
  refine ⟨w, _, iw, l0, hw0, hw.mono fun j h => h.1, ?_, τ, t1, e0.mono fun j h => Nat.ceil_le.1 h⟩
  -- the slot above leaves at the time t
  have ht2 : Time y V i₂ t := by
    rcases C.time_or hV i₂ with ⟨t₂, c1, c2⟩ | c
    · have c3 : t₂ ≤ τ := NNReal.coe_le_coe.1 (le_of_tendsto c2 (by
        filter_upwards [e1, C.Tpos hV] with j h3 h4 using (div_le_iff₀ h4).2 (Nat.lt_ceil.1 h3).le))
      have c4 := C.time_le hV ht c2 e2
      rcases c4.eq_or_lt with rfl | c4
      · exact c2
      · exact absurd (C.val_at hV h hu hf hi l1 hw1 (h1.trans c4.le) ((ENNReal.coe_le_coe.2 c3).trans_lt t2) c2) (t3 _ c4 c3)
    · obtain ⟨j, h3, h4⟩ := ((c.2 τ (t2.trans_le hi.1)).and e1).exists
      exact absurd h3 (not_le.2 (Nat.lt_ceil.1 h4))
  have c1 : Cl y ω V 0 (fun j => lab (y.primary.finite j ω) a k (f j) (w j + 1)) ℓ' := by
    have hl := h2.trans_le hi.1
    by_cases h0 : G (path v) t = 0
    · exact C.same_side hV hl l1 h' ht2 ht (I := i₂) (fun h => absurd h0 h) (fun h => absurd h0 h)
    · obtain ⟨I, hI⟩ := jump_at C.base C.tree hl h0
      refine C.same_side hV hl l1 h' ht2 ht (fun _ => hI) fun _ => ?_
      filter_upwards [C.all_pre hV h hu hf hi l1 hw1 h1 h2 ht2 h0 hI, C.all_pre hV h hu hf hi h' hu' h1 h2 ht h0 hI] with j c1 c2 using .inl (max_lt c1 c2)
  refine Cl.left (Cl.link C.fit hV 1 ?_) c1 ?_
  · filter_upwards [o0, o1, hV C.ev] with j c1 c2 ⟨c3, c4⟩ using Link.one (side_meet c3 c4 c1 c2)
  · filter_upwards [o1, hV C.ev] with j c2 ⟨c3, c4⟩
    obtain ⟨z, hz, -⟩ := id c2
    exact (on_cell c3 c4 c2 hz).1

end level

variable {c h₀ : ℝ} (hc : 0 ≤ c) (hK : ∀ i, Rnd y ω c (P873.child a i)) {f u u' ℓ ℓ' i i' : ℕ → ℕ} {s : ℝ≥0}
include hc hK

/-- The upper slot does not leave earlier. -/
theorem Ctx.last (h : Lv y ω a k V f u ℓ i) (h' : Lv y ω a k V f u' ℓ' i') (hu : Hgt y V u h₀) (hu' : Hgt y V u' h₀) (ho : ∀ᶠ j in V, u j ≤ u' j) {Θ : ℝ≥0∞}
    (hi : (∃ θ : ℝ≥0, (θ : ℝ≥0∞) < life v ∧ Time y V i θ ∧ Θ = θ) ∨ Θ = life v) (hn : ¬ ∃ θ' : ℝ≥0, Time y V i' θ' ∧ (θ' : ℝ≥0∞) < Θ) : Cl y ω V c ℓ ℓ' := by
  have o := h.order h' ho
  rcases C.time_or hV i' with ⟨θ', c1, c2⟩ | c1
  · have c3 : Θ ≤ θ' := not_lt.1 fun h => hn ⟨θ', c2, h⟩
    rcases hi with ⟨θ, d1, d2, rfl⟩ | rfl
    · obtain rfl : θ = θ' := le_antisymm (ENNReal.coe_le_coe.1 c3) (C.time_le hV c2 d2 o)
      exact C.same_time hV d1 hc hK h h' d2 c2 hu hu' ho
    · exact absurd c3 (not_le.2 c1)
  · exact (C.late_pair hV h h' (c1.mono o) c1).le hc

/-- **Two slots with one limit height.** -/
theorem Ctx.pair (h : Lv y ω a k V f u ℓ i) (h' : Lv y ω a k V f u' ℓ' i') (hu : Hgt y V u h₀) (hu' : Hgt y V u' h₀) (hf : Time y V f s) (ho : ∀ᶠ j in V, u j ≤ u' j) : Cl y ω V c ℓ ℓ' := by
  obtain ⟨Θ, hi, hE⟩ : ∃ Θ, Up y v V i Θ ∧ ((∃ θ : ℝ≥0, (θ : ℝ≥0∞) < life v ∧ Time y V i θ ∧ Θ = θ) ∨ Θ = life v) := by
    rcases C.time_or hV i with ⟨θ, c1, c2⟩ | c1
    · exact ⟨θ, C.up_time hV c1 c2, .inl ⟨θ, c1, c2, rfl⟩⟩
    · exact ⟨_, c1, .inr rfl⟩
  have real : ∀ {w m iw : ℕ → ℕ}, Lv y ω a k V f w m iw → ∀ᶠ j in V, (edge y ω j (m j)).Nonempty := fun hw => by
    filter_upwards [hw, hV C.ev] with j ⟨a1, a2, _⟩ ⟨c3, c4⟩
    have c2 := a2 _ le_rfl a1
    obtain ⟨z, hz, -⟩ := id c2
    exact (on_cell c3 c4 c2 hz).1
  by_cases h1 : ∃ θ' : ℝ≥0, Time y V i' θ' ∧ (θ' : ℝ≥0∞) < Θ
  swap
  · exact C.last hV hc hK h h' hu hu' ho hE h1
  obtain ⟨θ', h2, h3⟩ := h1
  obtain ⟨w, m, iw, a1, a2, a3, a4, τ, a5, a6⟩ := C.step hV h hu hf hi h' hu' ho h2 h3
  by_cases h4 : ∃ t : ℝ≥0, Time y V iw t ∧ (t : ℝ≥0∞) < Θ
  swap
  · exact (C.last hV hc hK h a1 hu a2 a3 hE h4).right a4 (real a1)
  obtain ⟨t, h5, h6⟩ := h4
  obtain ⟨w₂, m₂, i₂, b1, b2, b3, b4, τ₂, b5, b6⟩ := C.step hV h hu hf hi a1 a2 a3 h5 h6
  have low : ∀ {iw : ℕ → ℕ} {τ t : ℝ≥0}, (∀ᶠ j in V, (τ : ℝ) * T y.primary j ≤ iw j) → Time y V iw t → τ ≤ t := fun h h' =>
    NNReal.coe_le_coe.1 (ge_of_tendsto h' (by filter_upwards [h, C.Tpos hV] with j h3 h4 using (le_div_iff₀ h4).2 h3))
  have st : s < t := (C.time_le hV hf h2 (Eventually.mono h' fun j h => h.1)).trans_lt (a5.trans_le (low a6 h5))
  refine ((C.last hV hc hK h b1 hu b2 b3 hE ?_).right b4 (real b1)).right a4 (real a1)
  rintro ⟨t₂, h7, h8⟩
  have h9 : t < t₂ := b5.trans_le (low b6 h7)
  exact C.no_two hV h hu hf hi st h9 h8 (C.val_at hV h hu hf hi a1 a2 st.le h6 h5) (C.val_at hV h hu hf hi b1 b2 (st.trans h9).le h8 h7)

omit hc hK in
/-- The lengths of a side have a limit. -/
theorem Ctx.len_lim (hs : (s : ℝ≥0∞) < life v) (hf : Time y V f s) : ∃ x, Hgt y V (fun j => Len (y.primary.finite j ω) a k (f j)) x := by
  by_cases h0 : G (path v) s = 0
  · exact ⟨_, lim_flat C.base C.tree C.fine hs h0 hV hf k⟩
  · obtain ⟨I, hI⟩ := jump_at C.base C.tree hs h0
    rcases Ultrafilter.eventually_or.1 (Eventually.of_forall (f := (V : Filter ℕ)) fun j => le_or_gt (f j) (I j)) with q | q
    · exact ⟨_, lim_before C.base C.tree hs h0 hI hV hf q k⟩
    · exact ⟨_, lim_after C.base C.tree hs h0 hI hV hf q k⟩

omit V hV in
/-- **Close slots of one side.** -/
theorem Ctx.side_pair {U : Filter ℕ} (hU : U ≤ atTop) (hs : (s : ℝ≥0∞) < life v) (hf : Time y U f s) (h : ∀ᶠ j in U, On (y.primary.finite j ω) a k (f j) (u j) (ℓ j)) (h' : ∀ᶠ j in U, On (y.primary.finite j ω) a k (f j) (u' j) (ℓ' j))
    (hd : Tendsto (fun j => |(u j : ℝ) - u' j| / y.primary.scale j) U (𝓝 0)) : Cl y ω U c ℓ ℓ' := by
  refine Cl.ultra fun V hVU => ?_
  have hV := hVU.trans hU
  obtain ⟨x, hx⟩ := C.len_lim hV hs (k := k) (hf.mono_left hVU)
  obtain ⟨h₀, -, hh⟩ := (isCompact_Icc (a := (0:ℝ)) (b := x + 1)).ultrafilter_le_nhds (V.map fun j => (u j : ℝ) / y.primary.scale j) (by
    rw [le_principal_iff]
    change ∀ᶠ j in (V : Filter ℕ), (u j : ℝ) / y.primary.scale j ∈ Icc (0:ℝ) (x + 1)
    filter_upwards [hVU h, hV (C.base.scale.eventually_gt_atTop 0), hx.eventually_lt_const (show x < x + 1 by linarith)] with j h1 h2 h3
    exact ⟨div_nonneg (Nat.cast_nonneg _) h2.le, (div_le_div_of_nonneg_right (by exact_mod_cast h1.lt.le) h2.le).trans h3.le⟩)
  have hu : Hgt y V u h₀ := hh
  have hu' : Hgt y V u' h₀ := by
    have h1 : Tendsto (fun j => ((u j : ℝ) - u' j) / y.primary.scale j) V (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (hd.mono_left hVU)
      filter_upwards [hV (C.base.scale.eventually_gt_atTop 0)] with j hj
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hj]
    have h2 := hu.sub h1
    rw [sub_zero] at h2
    exact h2.congr fun j => by rw [← sub_div]; congr 1; ring
  obtain ⟨i, l1⟩ := lv_exists (hVU h)
  obtain ⟨i', l2⟩ := lv_exists (hVU h')
  rcases Ultrafilter.eventually_or.1 (Eventually.of_forall (f := (V : Filter ℕ)) fun j => le_total (u j) (u' j)) with q | q
  · exact C.pair hV hc hK l1 l2 hu hu' (hf.mono_left hVU) q
  · exact (C.pair hV hc hK l2 l1 hu' hu (hf.mono_left hVU) q).symm

end CriticalFK.P2218
