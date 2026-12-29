import CriticalFK.P2210

/-! P2212, part 1: **markers on the way out** (`out_of`): for P in O₁ there is ONE finite set M in O₁ for all copies such that every route which runs from P to the outside of O₁ passes a point of M
between. The twin of `P2210.Gap5_of` (way in): the bands of `P2077.exists_markers` serve both directions. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2212
open CriticalFK.I01
open S11 P227
open P1552
open P598 (Inside)
open P2077 (smp)

/-- A route which runs from P to the outside of O₁ passes a point of M between. -/
def Leaves (M : Set Sph) (P O₁ : Window) (w : Full) (V : Visits) : Prop :=
  ∀ n, Visited V n → ∀ j (a u : ℝ≥0), a ≤ u → (u : ℝ≥0∞) < life w.2 n j → track w.2 n j a ∈ onSphere P → track w.2 n j u ∉ onSphere O₁ →
    ∃ c, a ≤ c ∧ c ≤ u ∧ track w.2 n j c ∈ M

/-- **One class of copies.** -/
theorem marks_of {P O₁ : Window} {ω : ℕ → Full} {e : ℕ → ℕ} (Z : Wins (closure (points P)) O₁) {m : ℕ} (A : Balls (closure (points Z.V')) O₁ Z.δ m)
    (slots : ∀ t n, K13.Met (ω t).2.1 n → Slot K13.depth (K13.alone (ω t).2.1) 0 n) {B : Fin m → Window} (hB : Base K13.depth (smp ω e).1 O₁ A B)
    (lev : ∀ t V, Tour (ω t) V → Level (ω t) V) :
    ∃ M : Set Sph, M.Finite ∧ M ⊆ onSphere O₁ ∧ ∀ s V, Tour (ω (e s)) V → Leaves M P O₁ (ω (e s)) V := by
  have hs : ∀ s n, K13.Met (ω (e s)).2.1 n → Slot K13.depth (smp ω e) s n := fun s n h => by
    have H := slots _ n h
    exact ⟨H.pres, ⟨⟨H.all.ok.valid, H.all.ok.disc, H.all.ok.rim, H.all.ok.most, H.all.ok.off⟩, H.all.region, H.all.lay⟩, H.pull⟩
  obtain ⟨L, l1, l2, -, l3⟩ := P2077.exists_markers (G := fun s n => K13.Met (ω (e s)).2.1 n) hB hs subset_closure Z.bands Z.bands_ok
  let C : Set Sph := pt '' closure (points P)
  have cV : points Z.V ⊆ points O₁ := Z.s0.trans (Z.s1.trans (Z.s2.trans (Z.s3.trans Z.s4)))
  refine ⟨{z | ∃ a ∈ L, z = markerPoint a}, ?_, ?_, ?_⟩
  · refine (L.toFinset.finite_toSet.image markerPoint).subset ?_
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, by simpa using ha, rfl⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact image_mono Z.s4 ((l1 a ha).2 (image_mono Ioo_subset_Icc_self (marker_open _)))
  intro s V hV n hn j a u hau hu hP ho
  have hm : K13.Met (ω (e s)).2.1 n := by
    obtain ⟨b, rfl⟩ := hn
    exact P1855.visit_met (r := ((ω (e s)).1.1, (ω (e s)).2)) hV.1 b
  have l := lev _ V hV
  obtain ⟨x, y, x0, xy, y1, ex, ey, hf⟩ := (l.line n hn j _ _).1 ⟨a, u, hau, hu, rfl, rfl⟩
  let p := fanPortion K13.depth (smp ω e) s n (targetPoint (smp ω e) s n j)
  change p.run x = _ at ex
  change p.run y = _ at ey
  have hb : A.Big (slotCaller K13.depth (smp ω e).1 s n) :=
    P2210.big_of A (hs s n hm).all.ok j (z := track (ω (e s)).2 n j u) ⟨y, ⟨x0.trans xy, y1⟩, ey⟩ ho
  have HL := l2 s n hm
  have ht := slot_test HL j
  have hsim := (slot_ok HL).simple _ ht
  have hband := ((l3 s n hm hb).2 (C, onSphere Z.V) (by simp [Wins.bands, C]) _ ht).band hsim
  rw [slot_path HL ht] at hband hsim
  obtain ⟨c, hc, r, hr, r3⟩ := hband x ⟨x0, xy.trans y1⟩ y ⟨x0.trans xy, y1⟩ (show p.run x ∈ C by rw [ex]; exact image_mono subset_closure hP)
    (show p.run y ∉ onSphere Z.V by rw [ey]; exact fun hh => ho (image_mono cV hh))
  obtain ⟨r1, r2⟩ : r ∈ Ioo x y := hr.resolve_right fun hh => absurd (hh.1.trans hh.2) (not_lt.2 xy)
  change p.run r = _ at r3
  have hrf : markerPoint c ≠ p.finish := by
    rw [← r3]
    intro hh
    have := hsim ⟨x0.trans r1.le, (r2.trans_le y1).le⟩ (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1) hh
    exact absurd (r2.trans_le y1) (by rw [this]; exact lt_irrefl _)
  obtain ⟨u₁, u₂, k1, k2, k3, k4⟩ := (l.line n hn j (track (ω (e s)).2 n j a) (markerPoint c)).2 ⟨x, r, x0, r1.le, (r2.trans_le y1).le, ex, r3, hrf⟩
  obtain ⟨u₃, u₄, k5, k6, k7, k8⟩ := (l.line n hn j (markerPoint c) (track (ω (e s)).2 n j u)).2 ⟨r, y, x0.trans r1.le, r2.le, y1, r3, ey, hf⟩
  have hin := l.inj n hn j
  have e1 : u₁ = a := hin (P2040.low k1 k2) (P2040.low hau hu) k3
  have e4 : u₄ = u := hin k6 hu k8
  have e3 : u₃ = u₂ := hin (P2040.low k5 k6) k2 (k7.trans k4.symm)
  subst e1; subst e4; subst e3
  exact ⟨u₃, k1, k5, by rw [k4]; exact ⟨c, hc, rfl⟩⟩

/-- **Markers on the way out**, for all copies of a pool. -/
theorem out_of (hC : CriticalFK.S02.CLE4SphereLaw) (h6 : CriticalFK.S10.P6_1) (hm : CriticalFK.S10.L6_8)
    (hl : CriticalFK.S10.P5_7_line) (hc : CriticalFK.S44.Q16_curve) (hk : CriticalFK.S44.Q17_clock) {P O₁ : Window} (hP : Inside P O₁) (h1 : IsPreconnected (O₁ : Set ℂ)) :
    P2006.OnPools fun U ω => Inside O₁ U → ∃ M : Set Sph, M.Finite ∧ M ⊆ onSphere O₁ ∧ ∀ s V, Tour (ω s) V → Leaves M P O₁ (ω s) V := by
  have hF : FieldInputMeasurable := P545.fieldInputs hC h6.1
  intro Ω _ x T F L hb q hq U hU κ hκ hK
  obtain ⟨p1, p2, p3, -⟩ := hF .free Ω x hb.1 .marks (by decide)
  have i1 : IsProbabilityMeasure x.primary.law := by
    rw [← p2]; exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 p1
  have i2 : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff p3).2 p1
  have i3 := hq.markov
  have i4 := hκ.1
  obtain ⟨Z⟩ := exists_wins hP.1 hP.2
  obtain ⟨m, ⟨A⟩⟩ := exists_balls Z.comp Z.c4 Z.pos
  have a1 := onCopies_typical (κ := κ) (U := U) (P2073.Gap2_of hC h6 hF Ω _ x T F L hb q hq)
  have a2 := onCopies_typical (κ := κ) (U := U) (P2038.Gap3_of hC h6 hl P463.Q13_transport_of hc hk Ω _ x T F L hb q hq)
  have a3 := P2076.Gap5_of hC h6 hm hF O₁ _ _ m A Z.comp Z.c4 h1 Ω _ x T F L hb q hq U hU κ hκ hK
  intro i5 a₀
  filter_upwards [a1, a2, a3] with l l1 l2 l3
  filter_upwards [l1, l2, l3] with ω b1 b2 b3 hOU
  obtain ⟨N, c, h⟩ := b3 hOU
  have one : ∀ i : Fin N, ∃ M : Set Sph, M.Finite ∧ M ⊆ onSphere O₁ ∧ ∀ s, c s = i → ∀ V, Tour (ω s) V → Leaves M P O₁ (ω s) V := fun i => by
    by_cases hi : ∃ s₀, c s₀ = i
    swap
    · exact ⟨∅, finite_empty, empty_subset _, fun s hs => absurd ⟨s, hs⟩ hi⟩
    obtain ⟨s₀, h0⟩ := hi
    let e : ℕ → ℕ := fun s => if c s = i then s else s₀
    have he : ∀ s, c (e s) = i := fun s => by show c (if _ then _ else _) = i; split_ifs with h <;> assumption
    obtain ⟨B, hB⟩ := h e fun s t => (he s).trans (he t).symm
    obtain ⟨M, m1, m2, m4⟩ := marks_of Z A b1 hB b2
    refine ⟨M, m1, m2, fun s hs => ?_⟩
    have := m4 s
    rwa [show e s = s from ite_eq_left hs] at this
  choose M m1 m2 m4 using one
  refine ⟨⋃ i, M i, finite_iUnion m1, iUnion_subset m2, fun s V hV n hn j a u h1 h2 h3 h4 => ?_⟩
  obtain ⟨v, v1, v2, v3⟩ := m4 _ s rfl V hV n hn j a u h1 h2 h3 h4
  exact ⟨v, v1, v2, mem_iUnion.2 ⟨_, v3⟩⟩

end CriticalFK.P2212
#print axioms CriticalFK.P2212.out_of
