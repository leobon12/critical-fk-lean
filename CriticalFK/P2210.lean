import CriticalFK.P2040Plan
import CriticalFK.P2077Final
import CriticalFK.P2072
import CriticalFK.P2073
import CriticalFK.P2075
import CriticalFK.P2076
import CriticalFK.P2038
import CriticalFK.P1855Geo
import CriticalFK.P463Transport

/-! P2210: **`P2040.Gap5`** (markers). The copies of one class of `P2006.Bases` are one sample of P227, so `P2077.exists_markers` gives ONE finite list of arcs L for all their callers:
between a point of closure P and a point outside of a neighbourhood N of it every route runs through the middle of an arc of L. Take the FIRST point of the route in closure P after the
time outside of O₁: the marker before it lies off P. So M = the middles of the arcs of L which are not in P. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2210
open CriticalFK.I01
open S11 P227
open P1552
open P598 (Inside)
open P2006 (Based)
open P2077 (smp)

/-- A simple curve from outside of N to a point of C passes a marker off C on the way. -/
theorem first_marker {L : List DirectedPortion} {C N : Set Sph} {p : Curve} (hC : IsClosed C) (h : Band L C N p) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (h1 : p.run s ∉ N) (h2 : p.run t ∈ C) : ∃ a ∈ L, ∃ r, s ≤ r ∧ r < t ∧ p.run r = markerPoint a ∧ markerPoint a ∉ C := by
  have hc := P222.continuous_run p
  let T : Set ℝ := Icc s t ∩ p.run ⁻¹' C
  have hT : IsCompact T := isCompact_Icc.inter_right (hC.preimage hc)
  obtain ⟨m, ⟨hm, hmC⟩, hmin⟩ := hT.exists_isLeast ⟨t, ⟨hst, le_rfl⟩, h2⟩
  obtain ⟨a, ha, r, hr, e⟩ := h m ⟨hs.trans hm.1, hm.2.trans ht⟩ s ⟨hs, hst.trans ht⟩ hmC h1
  have hr' : r ∈ Ioo s m := hr.resolve_left fun hh => absurd (hh.1.trans hh.2) (not_lt.2 hm.1)
  refine ⟨a, ha, r, hr'.1.le, hr'.2.trans_le hm.2, e, fun hh => ?_⟩
  exact absurd (hmin ⟨⟨hr'.1.le, (hr'.2.trans_le hm.2).le⟩, show p.run r ∈ C from e ▸ hh⟩) (not_le.2 hr'.2)

/-- A route which leaves O₁ belongs to a caller which is in no ball. -/
theorem big_of {d : DepthReader} {w : ComparisonSample} {s n : ℕ} {K₂ : Set ℂ} {O₁ : Window} {δ : ℝ} {m : ℕ} (A : Balls K₂ O₁ δ m) (H : SlotOK ∅ d w s n) (j : ℕ) {z : Sph}
    (hz : z ∈ (fanPortion d w s n (targetPoint w s n j)).trace) (hO : z ∉ onSphere O₁) : A.Big (slotCaller d w.1 s n) := by
  intro i hi
  refine hO (image_mono (A.le i) ?_)
  have ht := slot_test H j
  rw [← slot_path H ht] at hz
  have hcl : z ∈ closure (callerRegion w s n) := by
    rw [← slot_region (M := ∅) (d := d)]
    exact ((slot_ok H).inside _ ht z hz).elim (fun h => subset_closure h) fun h => frontier_subset_closure h
  obtain ⟨⟨R, hR, hu⟩, -, -⟩ := H.valid
  have eR : callerRegion w s n = R := P223.embed_image hu
  have hop : IsOpen (callerRegion w s n) := by rw [← slot_region (M := ∅) (d := d)]; exact (slot_ok H).isOpen
  have hb : Bornology.IsBounded (points (A.B' i)) := Metric.isBounded_iff.2 ⟨δ, fun x hx y hy => (A.small i x hx y hy).le⟩
  have hK : IsCompact (closure (points (slotCaller d w.1 s n).node.domain)) := Metric.isCompact_of_isClosed_isBounded isClosed_closure (hb.subset hi)
  have hCl : IsClosed (pt '' closure (points (slotCaller d w.1 s n).node.domain)) := (hK.image OnePoint.continuous_coe).isClosed
  have pre : ∀ x : ℂ, pt x ∈ callerRegion w s n → x ∈ points (slotCaller d w.1 s n).node.domain := fun x hx => by rw [← hR, ← eR]; exact hx
  -- the region is open, so it has points of the plane near each of its points
  have hsub : callerRegion w s n ⊆ closure (callerRegion w s n ∩ range (pt : ℂ → Sph)) :=
    (OnePoint.denseRange_coe : DenseRange (pt : ℂ → Sph)).open_subset_closure_inter hop
  have h2 : closure (callerRegion w s n) ⊆ pt '' closure (points (slotCaller d w.1 s n).node.domain) := by
    refine closure_minimal (hsub.trans (closure_minimal ?_ hCl)) hCl
    rintro _ ⟨hx, x, rfl⟩
    exact ⟨x, subset_closure (pre x hx), rfl⟩
  exact image_mono hi (h2 hcl)

/-- **One class of copies.** -/
theorem marks_of {P O₁ : Window} {ω : ℕ → Full} {e : ℕ → ℕ} (Z : Wins (closure (points P)) O₁) {m : ℕ} (A : Balls (closure (points Z.V')) O₁ Z.δ m)
    (slots : ∀ t n, K13.Met (ω t).2.1 n → Slot K13.depth (K13.alone (ω t).2.1) 0 n) {B : Fin m → Window} (hB : Base K13.depth (smp ω e).1 O₁ A B)
    (lev : ∀ t V, Tour (ω t) V → Level (ω t) V) :
    ∃ M : Set Sph, M.Finite ∧ M ⊆ onSphere O₁ ∧ Disjoint M (onSphere P) ∧ ∀ s V, Tour (ω (e s)) V → P2040.Marked M P O₁ (ω (e s)) V := by
  have hs : ∀ s n, K13.Met (ω (e s)).2.1 n → Slot K13.depth (smp ω e) s n := fun s n h => by
    have H := slots _ n h
    exact ⟨H.pres, ⟨⟨H.all.ok.valid, H.all.ok.disc, H.all.ok.rim, H.all.ok.most, H.all.ok.off⟩, H.all.region, H.all.lay⟩, H.pull⟩
  obtain ⟨L, l1, l2, -, l3⟩ := P2077.exists_markers (G := fun s n => K13.Met (ω (e s)).2.1 n) hB hs subset_closure Z.bands Z.bands_ok
  let C : Set Sph := pt '' closure (points P)
  have hC : IsClosed C := (Z.hK.image OnePoint.continuous_coe).isClosed
  have cV : points Z.V ⊆ points O₁ := Z.s0.trans (Z.s1.trans (Z.s2.trans (Z.s3.trans Z.s4)))
  refine ⟨{z | (∃ a ∈ L, z = markerPoint a) ∧ z ∉ C}, ?_, ?_, ?_, ?_⟩
  · refine (L.toFinset.finite_toSet.image markerPoint).subset ?_
    rintro _ ⟨⟨a, ha, rfl⟩, -⟩
    exact ⟨a, by simpa using ha, rfl⟩
  · rintro _ ⟨⟨a, ha, rfl⟩, -⟩
    exact image_mono Z.s4 ((l1 a ha).2 (image_mono Ioo_subset_Icc_self (marker_open _)))
  · exact disjoint_left.2 fun z hz hP => hz.2 (image_mono subset_closure hP)
  intro s V hV n hn j a u hau hu ha hP
  have hm : K13.Met (ω (e s)).2.1 n := by
    obtain ⟨b, rfl⟩ := hn
    exact P1855.visit_met (r := ((ω (e s)).1.1, (ω (e s)).2)) hV.1 b
  have l := lev _ V hV
  obtain ⟨x, y, x0, xy, y1, ex, ey, hf⟩ := (l.line n hn j _ _).1 ⟨a, u, hau, hu, rfl, rfl⟩
  let p := fanPortion K13.depth (smp ω e) s n (targetPoint (smp ω e) s n j)
  change p.run x = _ at ex
  change p.run y = _ at ey
  have HS := (hs s n hm).all.ok
  have hb : A.Big (slotCaller K13.depth (smp ω e).1 s n) :=
    big_of A HS j (z := track (ω (e s)).2 n j a) ⟨x, ⟨x0, xy.trans y1⟩, ex⟩ ha
  have HL := l2 s n hm
  have ht := slot_test HL j
  have hsim := (slot_ok HL).simple _ ht
  have hband := ((l3 s n hm hb).2 (C, onSphere Z.V) (by simp [Wins.bands, C]) _ ht).band hsim
  rw [slot_path HL ht] at hband hsim
  obtain ⟨c, hc, r, r1, r2, r3, r4⟩ := first_marker (p := p) hC hband x0 xy y1 (by rw [ex]; exact fun hh => ha (image_mono cV hh))
    (by rw [ey]; exact image_mono subset_closure hP)
  have hrf : markerPoint c ≠ p.finish := by
    rw [← r3]
    intro hh
    have := hsim ⟨x0.trans r1, (r2.trans_le y1).le⟩ (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1) hh
    exact absurd (r2.trans_le y1) (by rw [this]; exact lt_irrefl _)
  obtain ⟨u₁, u₂, k1, k2, k3, k4⟩ := (l.line n hn j (track (ω (e s)).2 n j a) (markerPoint c)).2 ⟨x, r, x0, r1, (r2.trans_le y1).le, ex, r3, hrf⟩
  obtain ⟨u₃, u₄, k5, k6, k7, k8⟩ := (l.line n hn j (markerPoint c) (track (ω (e s)).2 n j u)).2 ⟨r, y, x0.trans r1, r2.le, y1, r3, ey, hf⟩
  have hin := l.inj n hn j
  have e1 : u₁ = a := hin (P2040.low k1 k2) (P2040.low hau hu) k3
  have e4 : u₄ = u := hin k6 hu k8
  have e3 : u₃ = u₂ := hin (P2040.low k5 k6) k2 (k7.trans k4.symm)
  subst e1; subst e4; subst e3
  exact ⟨u₃, k1, k5, by rw [k4]; exact ⟨⟨c, hc, rfl⟩, r4⟩⟩

/-- **`P2040.Gap5`.** -/
theorem Gap5_of (hC : CriticalFK.S02.CLE4SphereLaw) (h6 : CriticalFK.S10.P6_1) (hm : CriticalFK.S10.L6_8)
    (hl : CriticalFK.S10.P5_7_line) (hc : CriticalFK.S44.Q16_curve) (hk : CriticalFK.S44.Q17_clock) : CriticalFK.P2040.Gap5 := by
  have hF : FieldInputMeasurable := P545.fieldInputs hC h6.1
  intro P O₁ O hP hO h1 _ Ω _ x T F L hb q hq U hU κ hκ hK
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
  obtain ⟨N, c, h⟩ := b3 ⟨hO.1, hO.2.trans (subset_closure.trans hOU.2)⟩
  have one : ∀ i : Fin N, ∃ M : Set Sph, M.Finite ∧ M ⊆ onSphere O₁ ∧ Disjoint M (onSphere P) ∧ ∀ s, c s = i → ∀ V, Tour (ω s) V → P2040.Marked M P O₁ (ω s) V := fun i => by
    by_cases hi : ∃ s₀, c s₀ = i
    swap
    · exact ⟨∅, finite_empty, empty_subset _, empty_disjoint _, fun s hs => absurd ⟨s, hs⟩ hi⟩
    obtain ⟨s₀, h0⟩ := hi
    let e : ℕ → ℕ := fun s => if c s = i then s else s₀
    have he : ∀ s, c (e s) = i := fun s => by show c (if _ then _ else _) = i; split_ifs with h <;> assumption
    obtain ⟨B, hB⟩ := h e fun s t => (he s).trans (he t).symm
    obtain ⟨M, m1, m2, m3, m4⟩ := marks_of Z A b1 hB b2
    refine ⟨M, m1, m2, m3, fun s hs => ?_⟩
    have := m4 s
    rwa [show e s = s from ite_eq_left hs] at this
  choose M m1 m2 m3 m4 using one
  refine ⟨⋃ i, M i, finite_iUnion m1, iUnion_subset m2, disjoint_iUnion_left.2 m3, fun s V hV n hn j a u h1 h2 h3 h4 => ?_⟩
  obtain ⟨v, v1, v2, v3⟩ := m4 _ s rfl V hV n hn j a u h1 h2 h3 h4
  exact ⟨v, v1, v2, mem_iUnion.2 ⟨_, v3⟩⟩

end CriticalFK.P2210
#print axioms CriticalFK.P2210.Gap5_of
