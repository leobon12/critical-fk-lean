import CriticalFK.P2260Read
import CriticalFK.P2221

/-! P2260, part 5 (one sample): a passage which has the partner slot of a bridge at a place x ≠ 0. `joint`: its caller has the roof of the caller of the bridge, and the height of the slot was no value of the side before the end of the passage;
so (`ride`) the slot was created by a birth in the passage, and x lies inside of the part of the interface which runs along this ring. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2260
open I01 S08 P1153 P1374 P1644 P1548 P2153 P2179 P2250
open P143 (Val leftNeBot)
open P1798 (sg ev_lt)
open P598 (nodeAt sideOf perimOf sourceOf lifeOf kid BornAt)
open P2178 (SlotAt RimAt Goes Spent Rises sideName)
open P1823 (Stop)
open P2220 (side_len stay)
open P2036 (nd)
open P865 (Under)
open P873 (child)
open P1676 (lset)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {v : ℕ → ℕ}

/-- **The caller of the passage and the caller of the bridge.** -/
theorem joint (T : P2262.Tidy y ω) (S : Still y ω) {a c : S12.Address} {m : ℕ} {k κ : Fin 2} {τ t : ℝ≥0} (hb : BornAt (surfaceInput y ω) c m κ τ) (hs : (nd (surfaceInput y ω) (kid c m)).2.1 = false)
    {I : ℕ → ℕ} (hI : P1847.Kid y.primary ω c (nd (surfaceInput y ω) c) τ I m)
    (hv : ∀ᶠ j in atTop, ∃ e, (requestTrace (y.primary.finite j ω) c)[I j]? = some e ∧ Sit (y.primary.finite j ω) c (I j) (sg κ) (len y.primary ω c j (I j + 1) κ + 1) (v j) ∧ v j ∉ e.after.disk.boundary ++ e.child.boundary)
    {H h' : ℕ → ℕ} {g : ℝ} (hH : Stop y.primary ω a (nd (surfaceInput y ω) a) 0 H t) (ht : (t : ℝ≥0∞) < lifeOf (nd (surfaceInput y ω) a))
    (hP : ∀ᶠ j in atTop, Sit (y.primary.finite j ω) a (H j) (sg k) (h' j) (v j)) (hg : Goes y h' g) :
    roof (surfaceInput y ω) a = roof (surfaceInput y ω) c ∧ ∀ r < t, ¬ Val (sideOf (nd (surfaceInput y ω) a) k) r g := by
  have G := S.calm.fit.sam.fine.base
  obtain ⟨-, up, l1, l2⟩ := land T S hb hs hI (hv.mono fun j ⟨e, _, h, _⟩ => h)
  -- the same label at another caller or height
  have one : ∀ {k' : Fin 2} {H' : ℕ → ℕ} {h : ℝ}, Goes y H' h → (∀ᶠ j in atTop, ∃ N, Sit (y.primary.finite j ω) a N (sg k') (H' j) (v j)) → k' = k ∧ h = g := fun {k' H' h} h1 h2 => by
    have h3 : ∀ᶠ j in atTop, sg k' = sg k ∧ H' j = h' j := by
      filter_upwards [h2, hP, nice0 S a] with j ⟨N, h3⟩ h4 h5 using sit_one h5 h3 h4
    exact ⟨sg_inj h3.exists.choose_spec.1, tendsto_nhds_unique (Tendsto.congr' (h3.mono fun j h => by simp only [h.2]) h1) hg⟩
  by_cases e : a = c
  · subst e
    refine ⟨rfl, ?_⟩
    obtain ⟨rfl, rfl⟩ := one l1 (hv.mono fun j ⟨e, _, h, _⟩ => ⟨_, h⟩)
    have : t ≤ τ := by
      by_contra hn
      have h3 := lt_ev G tendsto_id (at_tendsto G (S.calm.ready.facts.tree.node a) hI.1) hH.1 (NNReal.coe_lt_coe.2 (not_le.1 hn))
      obtain ⟨j, h3, h4, ⟨e, h5, h6, h7⟩, h8⟩ := (h3.and (hP.and (hv.and (nice0 S a)))).exists
      exact nev_after h8 h5 h6 h7 h3 _ _ h4
    exact fun r hr => l2 r (hr.trans_le this)
  by_cases h1 : P594.Above a c
  · obtain ⟨i, hi⟩ := P2253.above_way h1
    rcases up a i hi with ⟨h2, k', H', h, h3, h4, h5⟩ | h2
    · obtain ⟨rfl, rfl⟩ := one h3 h4
      exact ⟨h2, fun r hr => h5 r (lt_trans (ENNReal.coe_lt_coe.2 hr) ht)⟩
    · obtain ⟨j, h3, h4⟩ := (h2.and hP).exists
      exact absurd h4 (h3 _ _ _)
  exfalso
  by_cases h2 : P594.Above c a
  · obtain ⟨i, hi⟩ := P2253.above_way h2
    obtain ⟨j, h3, ⟨e, h5, h6, h7⟩, h8, h9, h10, h11⟩ := (hP.and (hv.and ((nice0 S a).and ((nice0 S c).and ((way0 S hi).and (P2253.born_ev S.calm.fit c i)))))).exists
    exact nev_below h9 h5 h6 h7 h11 h10 h8 _ _ _ h3
  · obtain ⟨j, h3, ⟨e₀, h5, h6, h7⟩, h8, h9⟩ := (hP.and (hv.and ((nice0 S a).and (nice0 S c)))).exists
    exact nev_apart h8 h9 e h1 h2 h6 _ _ _ h3

/-- **The slot was created in the passage.** -/
theorem ride (S : Still y ω) {a : S12.Address} {s t : ℝ≥0} {k : Fin 2} {E L L' x : ℝ} (hst : s < t) (ht : (t : ℝ≥0∞) < lifeOf (nd (surfaceInput y ω) a)) (hE : Spent (nd (surfaceInput y ω) a) k s t E L L') (x0 : 0 < x) (x1 : x ≤ L')
    (miss : ∀ r < t, ¬ Val (sideOf (nd (surfaceInput y ω) a) k) r (E - x)) :
    x < L' ∧ ∃ i c e, 0 < c ∧ c < x ∧ Rises (surfaceInput y ω) a s t k E c i e ∧ e + (x - c) < perimOf (nd (surfaceInput y ω) (kid a i)) := by
  have R := S.calm.ready
  obtain ⟨hE, -, hG⟩ := hE
  have t0 : 0 < t := zero_le.trans_lt hst
  set f := sideOf (nd (surfaceInput y ω) a) k with hf
  have hc : IsCadlag f := P2219.cad (surfaceInput y ω) a k
  -- a cut shortly before t
  obtain ⟨l, hl, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' t0).1 (hE.eventually_const_lt (show E - x / 2 < E by linarith))
  obtain ⟨t₁, h1, h2⟩ := exists_between (show max l s < t from max_lt hl hst)
  have l1 : l < t₁ := (le_max_left _ _).trans_lt h1
  have s1 : s < t₁ := (le_max_right _ _).trans_lt h1
  have late : ∀ u, t₁ ≤ u → u < t → E - x / 2 < f u := fun u u1 u2 => hsub ⟨l1.trans_le u1, u2⟩
  have low : ∀ {σ : ℝ≥0} {g : ℝ}, g < sInf (lset f (σ, true) (t₁, true)) → ∀ u, σ ≤ u → u ≤ t₁ → g < f u := fun {σ g} h u u1 u2 => by
    refine h.trans_le (csInf_le ⟨0, ?_⟩ (.inl ⟨u, u1, u2, fun _ => rfl, rfl⟩))
    rintro x (⟨r, -, r2, -, rfl⟩ | ⟨r1, -⟩)
    · exact (R.pos a k r (lt_of_le_of_lt (by exact_mod_cast r2) (lt_trans (ENNReal.coe_lt_coe.2 h2) ht))).le
    · cases r1
  -- the level was passed in the window
  obtain ⟨u, u1, u2⟩ : ∃ u ∈ Ico s t, f u < E - x := by
    by_contra hn
    push Not at hn
    have h3 : E - x < sInf (lset f (s, true) (t₁, true)) := by
      refine P2186.low_gt hc ⟨_, .inl ⟨t₁, s1.le, le_rfl, fun _ => rfl, rfl⟩⟩ ?_ fun r hr => miss r (lt_of_le_of_lt hr.2 h2)
      rintro z (⟨r, r1, r2, -, rfl⟩ | ⟨r1, -⟩)
      · exact hn r ⟨r1, lt_of_le_of_lt r2 h2⟩
      · cases r1
    obtain ⟨g, g1, g2⟩ := exists_between (lt_min h3 (show E - x < E - x / 2 by linarith))
    have : g ≤ E - L' := hG.2 (by
      rintro _ ⟨r, r1, rfl⟩
      rcases le_total r t₁ with h | h
      · exact (low (g2.trans_le (min_le_left _ _)) r r1.1 h).le
      · exact (g2.trans_le (min_le_right _ _)).le.trans (late r h r1.2).le)
    linarith
  have xL : x < L' := by have := hG.1 ⟨u, u1, rfl⟩; change E - L' ≤ f u at this; linarith
  have ut : u ≤ t₁ := by
    by_contra h
    exact absurd (late u (not_le.1 h).le u1.2) (by linarith)
  rcases P2186.last_below hc (t := (t₁, true)) (g := E - x) (fun h => by cases h) (by simp only [ite_true]; have := late t₁ le_rfl h2; linarith) (fun r hr => miss r (lt_of_le_of_lt hr h2)) with h | ⟨σ, -, h4, -, h6, h7, h8⟩
  · exact absurd (low h u zero_le ut) (lt_asymm u2)
  have hσt : σ < t := h4.trans_lt h2
  have hsσ : s < σ := by
    by_contra hn
    exact lt_asymm u2 (low h8 u ((not_lt.1 hn).trans u1.1) ut)
  have hd : 0 < f σ - Function.leftLim f σ := by linarith
  obtain ⟨i, b1, b2, b3⟩ := P2219.birth R (lt_trans (by exact_mod_cast hσt) ht) hd.ne'
  rw [decide_eq_true hd] at b2
  rw [abs_of_pos hd] at b3
  obtain ⟨g, g1, g2⟩ := exists_between (lt_min h8 (show E - x < E - x / 2 by linarith))
  have up : ∀ u, σ ≤ u → u < t → g < f u := fun u u1 u2 => by
    rcases le_total u t₁ with h | h
    · exact low (g2.trans_le (min_le_left _ _)) u u1 h
    · exact (g2.trans_le (min_le_right _ _)).trans (late u h u2)
  have g3 : g < E - x / 2 := g2.trans_le (min_le_right _ _)
  refine ⟨xL, i, E - g, f σ - E + (E - g), by linarith, by linarith, ⟨_, _, σ, R.facts.node_at _, R.facts.node_at _, b1, hsσ, hσt, b2, ?_, ?_, by ring⟩, ?_⟩
  · rw [b3, sub_sub_cancel, sub_sub_cancel]; exact h6.trans g1
  · rw [sub_sub_cancel]; exact up
  · rw [b3]; linarith

end CriticalFK.P2260
#print axioms CriticalFK.P2260.joint
#print axioms CriticalFK.P2260.ride
