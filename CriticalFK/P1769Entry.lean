import CriticalFK.P1471
import CriticalFK.P1696Index
import CriticalFK.P1694Site
import CriticalFK.P1824Sample

/-! P1769: the callers below an entry of a chart. Their disks have the triangles which their darts count, and every caller of the tree
is from some size on inside, outside, or around the entry. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1769
open I01 S08 P1159 P1471 P1153 P560
open P1822 (entryAt)

section one
variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

theorem cut_fit (hx : c.Realized x P m) {b : Option (Fin c.blocks)} {i : ℕ} {d} (hd : cutEntry c x P m b i = some d) :
    P1158.Crosses d.disk ∧ Function.Injective d.disk.dart := by
  by_cases h : TermIndex c b i
  · obtain ⟨i', n, t, hr, h1⟩ := P1694.read_both hx h
    rw [(h1 x P m).1] at hd
    unfold terminalEntry at hd
    obtain ⟨ca, hc, hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain ⟨D, hD, hd⟩ := Option.bind_eq_some_iff.1 hd
    split_ifs at hd
    · obtain rfl := Option.some.inj hd
      have := P1118.mosaicCaller_fit hc
      exact ⟨this.exact.2.1, this.injective⟩
    · obtain rfl := Option.some.inj hd
      have := (P1118.terminal_darts (P1159.piece_at hr) rfl hD).1
      exact ⟨this.exact.2.1, this.injective⟩
  · obtain ⟨-, n, -, -, ca, -, hc, hd⟩ := P1696.sweep_read h hd
    have := P1118.mosaicCaller_fit hc
    refine ⟨P1158.child_crosses this.exact.2.1 hd, ?_⟩
    exact P505.descendCaller_injective x.2.1 ca this.injective [(List.mem_iff_getElem?.1 hd).choose]
      (by simp only [descendCaller, (List.mem_iff_getElem?.1 hd).choose_spec, Option.bind_some])

theorem entry_fit (hx : c.Realized x P m) {b : Fin c.blocks} {i : ℕ} {a : S12.Address} {d} (hd : entryAt c b i a x P m = some d) :
    P1158.Crosses d.disk ∧ Function.Injective d.disk.dart := by
  obtain ⟨e, he, hd⟩ := Option.bind_eq_some_iff.1 hd
  obtain ⟨h1, h2⟩ := cut_fit hx he
  exact ⟨P1158.descend_crosses a h1 hd, P505.descendCaller_injective _ _ h2 a hd⟩

/-- The flags of the caller below the entry. -/
def entryFlags (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ) (a : S12.Address) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    Finset (ST1.Flag (ST4.size x.1)) :=
  Finset.univ.filter fun t => ∃ d, entryAt c b i a x P m = some d ∧ Sum.inl t ∈ range d.disk.dart

theorem entryFlags_card (hx : c.Realized x P m) {b : Fin c.blocks} {i : ℕ} {a : S12.Address} {d} (hd : entryAt c b i a x P m = some d) :
    (entryFlags c b i a x P m).card = 2 * S03.diskVolume d.disk.filling.2 := by
  obtain ⟨h1, h2⟩ := entry_fit hx hd
  have h3 := P1158.crosses_card h1 h2
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h3
  rw [← h3]
  congr 1
  ext t
  simp [entryFlags, hd]

end one

section
variable {P : ℕ → ℝ} {x : ℕ → PalmSample} {t : S12.PrimaryInput} {H : ∀ j, Placement (x j)} {l : S12.Address} {v : S12.PrimaryNode}
  {f : ℕ → ℕ} {θ : ℝ≥0}

/-- **Inside, outside or around.** -/
theorem site_place (K : Good P x t H) {E : ∀ j, Option (FanCaller (ST1.representative (x j).2.1.1.1))} (S : Site P x t H E l v f θ)
    (e : S12.Address) :
    (∀ᶠ j in atTop, ∃ d d', E j = some d ∧ finiteCaller (x j) e = some d' ∧ range d'.disk.dart ⊆ range d.disk.dart) ∨
    (∀ᶠ j in atTop, ∃ d d', E j = some d ∧ finiteCaller (x j) e = some d' ∧ Disjoint (range d'.disk.dart) (range d.disk.dart)) ∨
    ∀ᶠ j in atTop, ∃ d d', E j = some d ∧ finiteCaller (x j) e = some d' ∧ range d.disk.dart ⊆ range d'.disk.dart := by
  have step : ∀ k, ∃ I, P1696.Cuts x l k I := fun k => by
    obtain ⟨I, -, -, -, h⟩ := P1483.kid_step K.base K.full S.node k; exact ⟨I, h⟩
  by_cases hr : e ∈ Region x l f
  · exact .inl (((S.region K e).1 hr).mono fun j ⟨d, d', h1, h2, h3⟩ => ⟨d, d', h1, h2, h3.subset⟩)
  by_cases hc : ∃ k, Under (P873.child l k) e
  · obtain ⟨k, hu⟩ := hc
    have hk : ¬ Kept x l f k := fun h => hr ⟨k, h, hu⟩
    obtain ⟨I, hI⟩ := step k
    obtain ⟨h, -⟩ | ⟨-, hlt⟩ := kept_or K S.node S.stop k hI
    · exact absurd h hk
    refine .inr (.inl ?_)
    filter_upwards [S.spot, hI, hlt, K.full e] with j ⟨d, z, h1, h2, h3, _⟩ ⟨ev, ca, q1, q2, q3⟩ h5 ⟨g, h7, h8⟩
    have r4 := sub_of_under h7 q3 hu
    rw [P505.detachedCaller_disk] at r4
    exact ⟨d, g, h1, h7, by rw [h3]; exact (early_apart h5 h2 q1).mono_left r4⟩
  · have key : ∀ᶠ j in atTop, ∃ d z ca g, E j = some d ∧ finiteCaller (x j) e = some g ∧ finiteCaller (x j) l = some ca ∧
        range d.disk.dart = range z.disk.dart ∧ range z.disk.dart ⊆ range ca.disk.dart ∧ requestState (x j) l (f j) = some z := by
      filter_upwards [S.spot, K.full e, K.full l] with j ⟨d, z, h1, h2, h3, _⟩ ⟨g, h7, _⟩ ⟨ca, h9, _⟩
      obtain ⟨y, hy, hyd⟩ := state_zero h9
      exact ⟨d, z, ca, g, h1, h7, h9, h3, by rw [← hyd]; exact state_anti (Nat.zero_le _) hy h2, h2⟩
    by_cases hu : Under e l
    · refine .inr (.inr (key.mono fun j ⟨d, z, ca, g, h1, h2, h3, h4, h5, _⟩ => ⟨d, g, h1, h2, ?_⟩))
      rw [h4]; exact h5.trans (sub_of_under h3 h2 hu)
    · have hu' : ¬ Under l e := fun h => hc (strict_child h hu)
      refine .inr (.inl (key.mono fun j ⟨d, z, ca, g, h1, h2, h3, h4, h5, _⟩ => ⟨d, g, h1, h2, ?_⟩))
      rw [h4]; exact ((apart_of h3 h2 hu' hu).mono_left h5).symm

end

/-- The same along every rope: no entry from some size on, or each caller of the tree is inside, outside or around. -/
theorem rope_place {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {t : S12.PrimaryInput} {m : MosaicMarks} (h : Rope c P x t m)
    (b : Fin c.blocks) (i : ℕ) (a : S12.Address) :
    (∀ᶠ j in atTop, entryAt c b i a (x j) (P j) m = none) ∨ ∀ e,
    (∀ᶠ j in atTop, ∃ d d', entryAt c b i a (x j) (P j) m = some d ∧ finiteCaller (x j) e = some d' ∧ range d'.disk.dart ⊆ range d.disk.dart) ∨
    (∀ᶠ j in atTop, ∃ d d', entryAt c b i a (x j) (P j) m = some d ∧ finiteCaller (x j) e = some d' ∧
      Disjoint (range d'.disk.dart) (range d.disk.dart)) ∨
    ∀ᶠ j in atTop, ∃ d d', entryAt c b i a (x j) (P j) m = some d ∧ finiteCaller (x j) e = some d' ∧
      range d.disk.dart ⊆ range d'.disk.dart := by
  obtain ⟨N, hN⟩ := h.line
  have L := hN fun j => (h.chain.track.place _).some
  rcases stand L b i a with h | ⟨l, v, f, θ, S⟩
  · exact .inl ((shift_ev (Q := fun j => entryAt c b i a (x j) (P j) m = none) N).1 h)
  · refine .inr fun e => ?_
    have back : ∀ {Q : ℕ → Prop}, (∀ᶠ j in atTop, Q (j + N)) → ∀ᶠ j in atTop, Q j := fun {Q} h => (shift_ev (Q := Q) N).1 h
    rcases site_place L.good S e with h | h | h
    · exact .inl (back (Q := fun j => ∃ d d', entryAt c b i a (x j) (P j) m = some d ∧ finiteCaller (x j) e = some d' ∧
        range d'.disk.dart ⊆ range d.disk.dart) h)
    · exact .inr (.inl (back (Q := fun j => ∃ d d', entryAt c b i a (x j) (P j) m = some d ∧ finiteCaller (x j) e = some d' ∧
        Disjoint (range d'.disk.dart) (range d.disk.dart)) h))
    · exact .inr (.inr (back (Q := fun j => ∃ d d', entryAt c b i a (x j) (P j) m = some d ∧ finiteCaller (x j) e = some d' ∧
        range d.disk.dart ⊆ range d'.disk.dart) h))

end CriticalFK.P1769
