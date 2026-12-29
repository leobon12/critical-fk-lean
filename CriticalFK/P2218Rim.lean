import CriticalFK.P2218Side

/-! P2218, part 6: the whole rim of a caller. Every place of the rim is next to a slot of one of the two sides at time 0 (`rim_slot`); close places are close slots of one side, or both near the active slot (`top0`), or both near the target
(`bot0`). Hence the rim of a caller inherits the bound c from the rims of its children (`rnd_up`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2218
open I01 S08 S03 S48 P1153 P1374 P1644 P1376 P2178 P143
open P1798 (sg state_ex state_next src first_ev start_lim)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {a : S12.Address} {v : S12.PrimaryNode} {n : S12.Address}

/-- Places which follow each other in the rim of a caller. -/
theorem rim_meet {x : PalmSample} {a n : S12.Address} {c} (hf : mosaicCaller x n = finiteCaller x a) (hc : finiteCaller x a = some c) (h2 : 2 ≤ c.disk.boundary.length) {q u w : ℕ}
    (hu : c.disk.boundary[q % c.disk.boundary.length]? = some u) (hw : c.disk.boundary[(q + 1) % c.disk.boundary.length]? = some w) : Meet (ST1.representative x.2.1.1.1) u w := by
  have hc' := hf.trans hc
  refine rotate_meet (P872.exact_mosaic hc') (vert_mosaic hc') (i := q) (j := 0) ?_ ?_
  · rw [List.getElem?_rotate (by omega), zero_add]; exact hu
  · rw [List.getElem?_rotate (by omega), show 0 + 1 + q = q + 1 by omega]; exact hw

/-- The place q (counted from the root, possibly once more around) and the slot h of the side k at time 0. -/
def Place (s l₀ l₁ : ℕ) (k : Fin 2) (h q : ℕ) : Prop := (k = 0 ∧ q + h = s + l₀ ∧ h < l₀) ∨ (k = 1 ∧ q = s + l₀ + 2 + h ∧ h < l₁)

variable (C : Ctx y ω a v n)
include C

/-- **Every place of the rim is next to a slot.** -/
theorem Ctx.rim_slot : ∀ᶠ j in atTop, src y.primary ω a j < len y.primary ω a j 0 0 + len y.primary ω a j 0 1 + 2 ∧ ∀ q ℓ, RimAt y ω j a q ℓ → ∃ (d : Fin 2 × ℕ × ℕ) (e : ℕ × ℕ), On (y.primary.finite j ω) a d.1 0 d.2.1 d.2.2 ∧
    Link (ST1.representative (y.primary.finite j ω).2.1.1.1) 1 ℓ d.2.2 ∧ q < len y.primary ω a j 0 0 + len y.primary ω a j 0 1 + 2 ∧ (e.1 = q ∨ e.1 = q + (len y.primary ω a j 0 0 + len y.primary ω a j 0 1 + 2)) ∧
    (e.2 = e.1 ∨ e.2 = e.1 + 1 ∨ e.2 + 1 = e.1) ∧ Place (src y.primary ω a j) (len y.primary ω a j 0 0) (len y.primary ω a j 0 1) d.1 d.2.1 e.2 := by
  have hl : (0 : ℝ≥0∞) < life v := (ENNReal.toReal_pos_iff.1 C.life_pos).1
  have m0 := start_lim C.base C.tree C.fine hl 0
  have p0 : 0 < sw v 0 0 := not_le.1 fun h => C.fine 0 0 0 (by simpa using hl) ⟨0, 1, by decide, .inr (.inl (.inl h))⟩
  have l0 : ∀ᶠ j in atTop, 0 < len y.primary ω a j 0 0 := by
    filter_upwards [m0.eventually_const_lt p0] with j hj
    by_contra h
    simp [Nat.eq_zero_of_not_pos h] at hj
  filter_upwards [first_ev C.fit.sam.typ C.tree, P1697.data_ev C.fit.sam.typ a, l0, C.ev] with j ⟨c, z0, c1, c2, c3, _, c4, c5⟩ ⟨c', a1, _, _, _, a5, _⟩ hpos ⟨hf, ht⟩
  cases a1.symm.trans c1
  have hs : src y.primary ω a j = c.sourceIndex := by simp [src, a1]
  have hsl : src y.primary ω a j < len y.primary ω a j 0 0 + len y.primary ω a j 0 1 + 2 := by rw [hs]; exact a5.trans_eq c3
  refine ⟨hsl, fun q ℓ ⟨c', d1, d2⟩ => ?_⟩
  cases a1.symm.trans d1
  have hq := (List.getElem?_eq_some_iff.1 d2).1
  rw [c3] at hq
  set s := src y.primary ω a j
  set l₀ := len y.primary ω a j 0 0
  set l₁ := len y.primary ω a j 0 1
  have left : ∀ h l, h < l₀ → c.disk.boundary[(s + l₀ - h) % c.disk.boundary.length]? = some l → On (y.primary.finite j ω) a 0 0 h l := fun h l h1 h2 => ⟨z0, c2, (c4 h h1).trans h2⟩
  have right : ∀ h l, h < l₁ → c.disk.boundary[(s + l₀ + 2 + h) % c.disk.boundary.length]? = some l → On (y.primary.finite j ω) a 1 0 h l := fun h l h1 h2 => ⟨z0, c2, (c5 h h1).trans h2⟩
  obtain ⟨x, x1, x2, x3⟩ : ∃ x, (x = q ∨ x = q + (l₀ + l₁ + 2)) ∧ s ≤ x ∧ x < s + (l₀ + l₁ + 2) := by
    by_cases h : s ≤ q
    · exact ⟨q, .inl rfl, h, by omega⟩
    · exact ⟨q + (l₀ + l₁ + 2), .inr rfl, by omega, by omega⟩
  have hx : x % c.disk.boundary.length = q := by
    rw [c3]
    rcases x1 with rfl | rfl
    · exact Nat.mod_eq_of_lt hq
    · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hq]
  have d2' : c.disk.boundary[x % c.disk.boundary.length]? = some ℓ := by rw [hx]; exact d2
  have some_at : ∀ x, ∃ l, c.disk.boundary[x % c.disk.boundary.length]? = some l := fun x => ⟨_, List.getElem?_eq_getElem (Nat.mod_lt _ (by omega))⟩
  rcases (show x = s ∨ (s < x ∧ x ≤ s + l₀) ∨ x = s + l₀ + 1 ∨ s + l₀ + 2 ≤ x by omega) with h | h | h | h
  · obtain ⟨l, hl⟩ := some_at (x + 1)
    refine ⟨(0, l₀ - 1, l), (x, x + 1), left _ _ (by dsimp only; omega) ?_, Link.one (rim_meet hf c1 (by omega) d2' hl), hq, x1, .inr (.inl rfl), .inl ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩⟩
    rw [show s + l₀ - (l₀ - 1) = x + 1 by omega]; exact hl
  · refine ⟨(0, s + l₀ - x, ℓ), (x, x), left _ _ (by dsimp only; omega) ?_, Link.le (Nat.zero_le _) rfl, hq, x1, .inl rfl, .inl ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩⟩
    rw [show s + l₀ - (s + l₀ - x) = x by omega]; exact d2'
  · obtain ⟨l, hl⟩ := some_at (x - 1)
    refine ⟨(0, 0, l), (x, x - 1), left _ _ (by dsimp only; omega) ?_, Link.one (rim_meet hf c1 (by omega) hl (by rw [show x - 1 + 1 = x by omega]; exact d2')).symm, hq, x1, .inr (.inr (by dsimp only; omega)), .inl ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩⟩
    rw [show s + l₀ - 0 = x - 1 by omega]; exact hl
  · refine ⟨(1, x - (s + l₀ + 2), ℓ), (x, x), right _ _ (by dsimp only; omega) ?_, Link.le (Nat.zero_le _) rfl, hq, x1, .inl rfl, .inr ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩⟩
    rw [show s + l₀ + 2 + (x - (s + l₀ + 2)) = x by omega]; exact d2'

variable {V : Ultrafilter ℕ} (hV : (V : Filter ℕ) ≤ atTop) {k : Fin 2} {u ℓ : ℕ → ℕ} (h : ∀ᶠ j in V, On (y.primary.finite j ω) a k 0 (u j) (ℓ j))
include hV h

/-- Slots near the active slot at time 0. -/
theorem Ctx.top0 (hu : Tendsto (fun j => |(u j : ℝ) - Len (y.primary.finite j ω) a k 0| / y.primary.scale j) V (𝓝 0)) : Cl y ω V 0 ℓ (fun j => act (y.primary.finite j ω) a 0) := by
  have hl : (0 : ℝ≥0∞) < life v := (ENNReal.toReal_pos_iff.1 C.life_pos).1
  have hl0 : ((0 : ℝ≥0) : ℝ≥0∞) < life v := by simpa using hl
  have m0 : Hgt y V (fun j => Len (y.primary.finite j ω) a k 0) (sw v k 0) := (start_lim C.base C.tree C.fine hl k).mono_left hV
  have hh : Hgt y V u (sw v k 0) := by
    have h1 : Tendsto (fun j => ((u j : ℝ) - Len (y.primary.finite j ω) a k 0) / y.primary.scale j) V (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hu
      filter_upwards [hV (C.base.scale.eventually_gt_atTop 0)] with j hj
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hj]
    have h2 := m0.add h1
    rw [add_zero] at h2
    exact h2.congr fun j => by rw [← add_div]; congr 1; ring
  have h00 : Time y V (fun _ => 0) 0 := by simp [Time]
  obtain ⟨i, li⟩ := lv_exists h
  have no : ∀ Θ : ℝ≥0∞, 0 < Θ → ¬ Up y v V i Θ := fun Θ h1 h2 => by
    obtain ⟨k', hne, -⟩ := other k
    exact C.fine 0 0 0 hl0 ⟨k, k', hne, .inr (.inr (.inr (.inr (.inl (C.above_fwd hV li hh h00 h2 le_rfl (by simpa using h1))))))⟩
  rcases C.time_or hV i with ⟨θ, h1, h2⟩ | h1
  · obtain rfl : θ = 0 := by
      by_contra h3
      exact no θ (by simpa using pos_iff_ne_zero.2 h3) (C.up_time hV h1 h2)
    have g0 : G (path v) 0 = 0 := G_zero _
    exact (C.off_act hV h1 h2 (I := i) (fun h => absurd g0 h) (fun h => absurd g0 h) (C.off hV li h1 h2)).left
      (C.act_act hV h1 h2 h00 (I := i) (fun h => absurd g0 h) (.of_forall fun j h => absurd g0 h)) (C.act_real hV h1 h2)
  · exact absurd h1 (no _ hl)

/-- Slots near the target at time 0 leave late. -/
theorem Ctx.late0 (hu : Hgt y V u 0) : ∃ i, Lv y ω a k V (fun _ => 0) u ℓ i ∧ Up y v V i (life v) := by
  obtain ⟨i, li⟩ := lv_exists h
  refine ⟨i, li, (C.time_or hV i).resolve_left ?_⟩
  rintro ⟨θ, h1, h2⟩
  obtain ⟨k', hne, -⟩ := other k
  have no : ¬ (sw v k θ ≤ 0 ∨ Function.leftLim (sw v k) θ ≤ 0) := fun h => C.fine θ θ 0 h1 ⟨k, k', hne, .inr (.inl h)⟩
  by_cases h0 : G (path v) θ = 0
  · exact no (.inl (C.lev_flat hV h1 li h2 hu h0).le)
  obtain ⟨I, hI⟩ := jump_at C.base C.tree h1 h0
  have tri : (∀ᶠ j in V, i j < I j) ∨ (∀ᶠ j in V, i j = I j) ∨ ∀ᶠ j in V, I j < i j := by
    rw [← Ultrafilter.eventually_or, ← Ultrafilter.eventually_or]; exact .of_forall fun j => lt_trichotomy _ _
  rcases tri with q | q | q
  · exact no (.inr (C.lev_pre hV h1 li h2 hu h0 hI q).le)
  · exact no (.inl (C.lev_at hV h1 li h2 hu h0 hI q).1)
  · exact no (.inl (C.lev_post hV h1 li h2 hu h0 hI q).le)

/-- Slots near the target at time 0. -/
theorem Ctx.bot0 (hu : Hgt y V u 0) : Cl y ω V 0 ℓ (fun j => lab (y.primary.finite j ω) a k 0 0) ∧ ∀ᶠ j in V, On (y.primary.finite j ω) a k 0 0 (lab (y.primary.finite j ω) a k 0 0) := by
  have h' : ∀ᶠ j in V, On (y.primary.finite j ω) a k 0 0 (lab (y.primary.finite j ω) a k 0 0) := h.mono fun j h => lab_of (h.down (Nat.zero_le _))
  obtain ⟨i, a1, a2⟩ := C.late0 hV h hu
  obtain ⟨i', b1, b2⟩ := C.late0 hV h' (u := fun _ => 0) (by simp [Hgt])
  exact ⟨C.late_pair hV a1 b1 a2 b2, h'⟩

omit hV h V k u ℓ in
/-- **From the children to the caller.** -/
theorem Ctx.rnd_up {c : ℝ} (hc : 0 ≤ c) (hK : ∀ i, Rnd y ω c (P873.child a i)) : Rnd y ω c a := by
  intro U hU q q' ℓ ℓ' hq hq' hd
  refine Cl.ultra fun V hVU => ?_
  have hV := hVU.trans hU
  have hl : (0 : ℝ≥0∞) < life v := (ENNReal.toReal_pos_iff.1 C.life_pos).1
  have hl0 : ((0 : ℝ≥0) : ℝ≥0∞) < life v := by simpa using hl
  have hsc := C.base.scale
  have sk : ∀ {q ℓ : ℕ → ℕ}, (∀ᶠ j in V, RimAt y ω j a (q j) (ℓ j)) → ∃ (d : ℕ → Fin 2 × ℕ × ℕ) (e : ℕ → ℕ × ℕ), ∀ᶠ j in V, On (y.primary.finite j ω) a (d j).1 0 (d j).2.1 (d j).2.2 ∧
      Link (ST1.representative (y.primary.finite j ω).2.1.1.1) 1 (ℓ j) (d j).2.2 ∧ q j < len y.primary ω a j 0 0 + len y.primary ω a j 0 1 + 2 ∧ ((e j).1 = q j ∨ (e j).1 = q j + (len y.primary ω a j 0 0 + len y.primary ω a j 0 1 + 2)) ∧
      ((e j).2 = (e j).1 ∨ (e j).2 = (e j).1 + 1 ∨ (e j).2 + 1 = (e j).1) ∧ Place (src y.primary ω a j) (len y.primary ω a j 0 0) (len y.primary ω a j 0 1) (d j).1 (d j).2.1 (e j).2 := fun h => by
    have h1 := (Filter.Eventually.filter_mono hV C.rim_slot).and h
    obtain ⟨d, hd⟩ := Filter.skolem.1 (h1.mono fun j ⟨h2, h3⟩ => h2.2 _ _ h3)
    obtain ⟨e, he⟩ := Filter.skolem.1 hd
    exact ⟨d, e, he⟩
  obtain ⟨d, e, h1⟩ := sk (hVU hq)
  obtain ⟨d', e', h1'⟩ := sk (hVU hq')
  have side : ∀ d : ℕ → Fin 2 × ℕ × ℕ, ∃ k, ∀ᶠ j in V, (d j).1 = k := fun d => by
    rcases Ultrafilter.eventually_or.1 (Eventually.of_forall (f := (V : Filter ℕ)) fun j => (show (d j).1 = 0 ∨ (d j).1 = 1 by omega)) with h | h
    exacts [⟨0, h⟩, ⟨1, h⟩]
  obtain ⟨k, hk⟩ := side d
  obtain ⟨k', hk'⟩ := side d'
  have on1 : ∀ᶠ j in V, On (y.primary.finite j ω) a k 0 (d j).2.1 (d j).2.2 := by filter_upwards [h1, hk] with j h h'; rw [← h']; exact h.1
  have on2 : ∀ᶠ j in V, On (y.primary.finite j ω) a k' 0 (d' j).2.1 (d' j).2.2 := by filter_upwards [h1', hk'] with j h h'; rw [← h']; exact h.1
  have real : ∀ {k : Fin 2} {u m : ℕ → ℕ}, (∀ᶠ j in V, On (y.primary.finite j ω) a k 0 (u j) (m j)) → ∀ᶠ j in V, (edge y ω j (m j)).Nonempty := fun hw => by
    filter_upwards [hw, hV C.ev] with j c2 ⟨c3, c4⟩
    obtain ⟨z, hz, -⟩ := id c2
    exact (on_cell c3 c4 c2 hz).1
  suffices H : Cl y ω V c (fun j => (d j).2.2) (fun j => (d' j).2.2) from
    ((Cl.link C.fit hV 1 (h1.mono fun j h => h.2.1)).left H (real on1)).right (Cl.link C.fit hV 1 (h1'.mono fun j h => h.2.1)).symm (real on2)
  -- the distance as a number
  set D : ℕ → ℕ := fun j => max (q j) (q' j) - min (q j) (q' j) with hD
  have eD : ∀ j, (D j : ℝ) = |(q j : ℝ) - q' j| := fun j => by
    simp only [hD]
    rcases le_total (q j) (q' j) with h | h
    · rw [max_eq_right h, min_eq_left h, Nat.cast_sub h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast h))]
    · rw [max_eq_left h, min_eq_right h, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast h))]
  have lD : Tendsto (fun j => ((D j + 3 : ℕ) : ℝ) / y.primary.scale j) V (𝓝 0) := by
    have h2 := (hd.mono_left hVU).add (((tendsto_const_nhds (x := (3 : ℝ))).div_atTop hsc).mono_left hV)
    rw [add_zero] at h2
    exact h2.congr fun j => by rw [← add_div, ← eD]; push_cast; rfl
  have big : ∀ k : Fin 2, ∀ᶠ j in V, D j + 3 < len y.primary ω a j 0 k := fun k => by
    obtain ⟨k₁, hne, -⟩ := other k
    have p0 : 0 < sw v k 0 := not_le.1 fun h => C.fine 0 0 0 hl0 ⟨k, k₁, hne, .inr (.inl (.inl h))⟩
    filter_upwards [lD.eventually_lt ((start_lim C.base C.tree C.fine hl k).mono_left hV) p0, hV (hsc.eventually_gt_atTop 0)] with j h2 h3
    exact_mod_cast (div_lt_div_iff_of_pos_right h3).1 h2
  have small : ∀ w w' : ℕ → ℕ, (∀ᶠ j in V, max (w j) (w' j) ≤ min (w j) (w' j) + (D j + 3)) → Tendsto (fun j => |(w j : ℝ) - w' j| / y.primary.scale j) V (𝓝 0) := fun w w' h => by
    refine diff_le hsc hV (d := fun j => ((D j + 3 : ℕ) : ℝ)) lD (h.mono fun j hj => ⟨abs_nonneg _, ?_⟩)
    have a1 : (w j : ℝ) ≤ w' j + (D j + 3 : ℕ) := by exact_mod_cast (show w j ≤ w' j + (D j + 3) by omega)
    have a2 : (w' j : ℝ) ≤ w j + (D j + 3 : ℕ) := by exact_mod_cast (show w' j ≤ w j + (D j + 3) by omega)
    rw [abs_le]; constructor <;> linarith
  have geo : ∀ᶠ j in V, (k = k' ∧ max (d j).2.1 (d' j).2.1 ≤ min (d j).2.1 (d' j).2.1 + (D j + 3)) ∨ (len y.primary ω a j 0 k ≤ (d j).2.1 + (D j + 3) ∧ len y.primary ω a j 0 k' ≤ (d' j).2.1 + (D j + 3)) ∨
      ((d j).2.1 ≤ D j + 3 ∧ (d' j).2.1 ≤ D j + 3) := by
    filter_upwards [h1, h1', hk, hk', big 0, big 1, hV C.rim_slot] with j ⟨_, _, a1, a2, a3, a4⟩ ⟨_, _, b1, b2, b3, b4⟩ c1 c2 c3 c4 ⟨c5, _⟩
    rw [c1] at a4
    rw [c2] at b4
    unfold Place at a4 b4
    simp only [hD] at c3 c4 ⊢
    rcases a4 with ⟨rfl, a4, a5⟩ | ⟨rfl, a4, a5⟩ <;> rcases b4 with ⟨rfl, b4, b5⟩ | ⟨rfl, b4, b5⟩
    · left; refine ⟨rfl, ?_⟩; omega
    · right; omega
    · right; omega
    · left; refine ⟨rfl, ?_⟩; omega
  have h00 : Time y V (fun _ => 0) 0 := by simp [Time]
  rcases Ultrafilter.eventually_or.1 geo with g | g
  · obtain ⟨-, rfl, -⟩ := g.exists
    exact C.side_pair hc hK hV hl0 h00 on1 on2 (small _ _ (g.mono fun j h => h.2))
  rcases Ultrafilter.eventually_or.1 g with g | g
  · have t1 := C.top0 hV on1 (small _ _ (by
      filter_upwards [g, on1] with j h h'
      have a1 : (d j).2.1 < len y.primary ω a j 0 k := h'.lt
      have a2 := h.1
      change max (d j).2.1 (len y.primary ω a j 0 k) ≤ min (d j).2.1 (len y.primary ω a j 0 k) + _
      omega))
    have t2 := C.top0 hV on2 (small _ _ (by
      filter_upwards [g, on2] with j h h'
      have a1 : (d' j).2.1 < len y.primary ω a j 0 k' := h'.lt
      have a2 := h.2
      change max (d' j).2.1 (len y.primary ω a j 0 k') ≤ min (d' j).2.1 (len y.primary ω a j 0 k') + _
      omega))
    exact (t1.left t2.symm (C.act_real hV hl0 h00)).le hc
  · have z : ∀ w : ℕ → ℕ, (∀ᶠ j in V, w j ≤ D j + 3) → Hgt y V w 0 := fun w h => by
      refine diff_le hsc hV (d := fun j => ((D j + 3 : ℕ) : ℝ)) (d' := fun j => (w j : ℝ)) lD (h.mono fun j hj => ⟨Nat.cast_nonneg _, by exact_mod_cast hj⟩)
    obtain ⟨t1, r1⟩ := C.bot0 hV on1 (z _ (g.mono fun j h => h.1))
    obtain ⟨t2, r2⟩ := C.bot0 hV on2 (z _ (g.mono fun j h => h.2))
    refine ((t1.left (Cl.link C.fit hV 2 ?_) (real r1)).left t2.symm (real r2)).le hc
    filter_upwards [r1, r2, hV C.ev] with j c1 c2 ⟨c3, c4⟩
    obtain ⟨z, hz, -⟩ := id c1
    exact (Link.one (bot_meet c3 c4 c1 hz rfl)).trans (Link.one (bot_meet c3 c4 c2 hz rfl).symm)

end CriticalFK.P2218
