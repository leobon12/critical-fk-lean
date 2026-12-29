import CriticalFK.P466Disk
import CriticalFK.P466Fork

/-! P466: **`S44.Q13_target`**. The trunks agree (`ae_track`), the loops are the cells of one layer of the disk (`Q13_chart`), and trunk and
loops determine the path (`walk_match`). `Q13_restart` is not used. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P466
open S44
open S07 (geometricMarks)
open P110 (Mo)

/-- The loops of `crit` in the disk, from the pairs (region, label). -/
theorem loo_iff {c : ℝ} {x y : ℂ} (hd : GoodMarks x y) {h : HField} {R : Set (Set ℂ × ℝ)}
    (H : {q : Set ℂ × ℝ | ∃ n, S10.CellIndex dWin (loopLayer h) n ∧
      q = (localCoord (S05.parentChart (geometricMarks x y)) '' filling h n, (loopLayer h).label n + c)} = R) (V : Set ℂ) (k : ℤ) :
    Loo x y h V k ↔ ∃ l, (V, l + c) ∈ R ∧ k = if 0 < l then 1 else -1 := by
  have e : ∀ n, S10.CellIndex dWin (loopLayer h) n →
      localCoord (S05.parentChart (geometricMarks x y)) '' filling h n = Mo x (P101.mid x y) '' filling h n := fun n hn => by
    refine image_congr ?_
    rintro _ ⟨w, hw, rfl⟩
    exact chart_value hd (le_of_lt (show 0 < (toHalf w).im from toHalf_conf'.maps (P202.cell_le' _ _ _ hw)))
  constructor
  · rintro ⟨n, hn, rfl, rfl⟩
    exact ⟨(loopLayer h).label n, by rw [← H]; exact ⟨n, hn, by rw [e n hn]⟩, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    rw [← H] at hl
    obtain ⟨n, hn, e1⟩ := hl
    obtain ⟨e2, e3⟩ := Prod.mk.inj e1
    exact ⟨n, hn, by rw [e2, e n hn], by unfold turn; rw [add_right_cancel e3]⟩

/-- **`S44.Q13_target`.** -/
theorem Q13_target_of (h1 : CriticalFK.S44.CritMap_exists) (h2 : CriticalFK.S44.Q13_loops) (h3 : CriticalFK.S44.Q13_trunk)
    (h4 : CriticalFK.S44.Q13_transport) (h5 : CriticalFK.S44.Q13_chart) : CriticalFK.S44.Q13_target := by
  intro c ν hν
  have := hν.1
  have hc : Fair c := h4.2.1 c
  have mX : Measurable fun e : ℂ × ℂ × ℂ => e.1 := measurable_fst
  have mY : Measurable fun e : ℂ × ℂ × ℂ => e.2.1 := measurable_snd.fst
  have mY' : Measurable fun e : ℂ × ℂ × ℂ => e.2.2 := measurable_snd.snd
  have g1 : ∀ᵐ e ∂ν, GoodMarks e.1 e.2.1 := hν.2.mono fun _ h => h.1
  have g2 : ∀ᵐ e ∂ν, GoodMarks e.1 e.2.2 := hν.2.mono fun _ h => h.2.1
  have hp : ∀ᵐ k ∂zeroLaw, IsTour k (crit k) ∧ (Continuous (trunkAt k) ∧ Function.Injective (trunkAt k) ∧ ∀ u, 0 ≤ (trunkAt k u).im) ∧
      ∀ n, S10.CellIndex dWin (loopLayer k) n → closure (points (S10.cell dWin (loopLayer k) n)) ⊆ IGBlueprint.D := by
    filter_upwards [(crit_spec h1).2.2, h3.2.2.2, h2.2] with k b1 b2 b3
    exact ⟨b1, ⟨b2.2.2.1, b2.2.2.2.1, b2.2.2.2.2.2.1⟩, fun n hn => (b3.2.1 n hn).2.2⟩
  have a1 := ae_field' (ν := ν) hc mX mY g1 hp
  have a2 := ae_field' (ν := ν) hc mX mY' g2 hp
  have a3 := ae_track h3 hc hν
  have a4 := ae_half (ν := ν) h1 hc h2 h3 mX mY mY' hν.2
  have a5 : ∀ᵐ w ∂ν.prod (levelLaw c), GoodMarks w.1.1 w.1.2.1 ∧ GoodMarks w.1.1 w.1.2.2 ∧ w.1.2.1 ≠ w.1.2.2 :=
    Measure.quasiMeasurePreserving_fst.ae hν.2
  have hg0 : S10.heightGap ≠ 0 := S10.heightGap_pos.ne'
  have ec : c / S10.heightGap * S10.heightGap = c := div_mul_cancel₀ _ hg0
  have chart : ∀ q : ℂ × ℂ × ℂ → ℂ × ℂ, Measurable q → (∀ᵐ e ∂ν, GoodMarks (q e).1 (q e).2) → ∀ᵐ w ∂ν.prod (levelLaw c),
      {p : Set ℂ × ℝ | ∃ n, S10.CellIndex dWin (loopLayer (chordField c (q w.1).1 (q w.1).2 w.2)) n ∧
        p = (localCoord (S05.parentChart (geometricMarks (q w.1).1 (q w.1).2)) '' filling (chordField c (q w.1).1 (q w.1).2 w.2) n,
          (loopLayer (chordField c (q w.1).1 (q w.1).2 w.2)).label n + c)} =
      {p | ∃ n, S10.CellIndex dWin (S10.fullLayer dWin (c / S10.heightGap) w.2) n ∧
        p = (points (S10.cell dWin (S10.fullLayer dWin (c / S10.heightGap) w.2) n), (S10.fullLayer dWin (c / S10.heightGap) w.2).label n)} := by
    intro q hq hgq
    have hm : MarkLaw (ν.map q) := ⟨(Measure.isProbabilityMeasure_map_iff hq.aemeasurable).2 inferInstance, (ae_map_iff hq.aemeasurable measurableSet_good).2 hgq⟩
    have := hm.1
    have h := h5 (c / S10.heightGap) (ν.map q) hm
    rw [ec] at h
    have hpq : Measure.QuasiMeasurePreserving (Prod.map q id) (ν.prod (levelLaw c)) ((ν.map q).prod (levelLaw c)) := by
      refine ⟨hq.prodMap measurable_id, ?_⟩
      rw [← Measure.map_prod_map ν (levelLaw c) hq measurable_id, Measure.map_id]
    exact (hpq.ae h).mono fun w hw => hw.2
  have a6 := chart (fun e => (e.1, e.2.1)) (mX.prodMk mY) g1
  have a7 := chart (fun e => (e.1, e.2.2)) (mX.prodMk mY') g2
  filter_upwards [a1, a2, a3, a4, a5, a6, a7] with w b1 b2 b3 b4 b5 b6 b7
  obtain ⟨⟨x, y, y'⟩, J⟩ := w
  obtain ⟨g, g', hne⟩ := b5
  have W := walk_of g b1.1 b1.2.1.1 b1.2.1.2.1 b1.2.1.2.2 b1.2.2
  have W' := walk_of g' b2.1 b2.2.1.1 b2.2.1.2.1 b2.2.1.2.2 b2.2.2
  have eL : Loo x y (chordField c x y J) = Loo x y' (chordField c x y' J) := by
    funext V k
    exact propext ((loo_iff g b6 V k).trans (loo_iff g' b7 V k).symm)
  rw [← eL] at W'
  have eg : geo c x y J = crit (chordField c x y J) := geometry_eq _ _ _ _ g
  have eg' : geo c x y' J = crit (chordField c x y' J) := geometry_eq _ _ _ _ g'
  show ∀ s, S05.targetCollar (S05.targetComponent (geometricMarks x y) (geo c x y J) s) y' → ∃ t, SameUntil x y y' (geo c x y J) (geo c x y' J) s t
  have b4' : Half x y y' (geo c x y J) := b4
  intro s hs
  have hno := (Fork.collar_iff g g' hne b4'.gen.tame b4'.gen.full0 b4'.miss s).1 hs
  rw [eg] at hno ⊢
  rw [eg']
  obtain ⟨ψ, hψ⟩ := b3 ((crit (chordField c x y J)).clock s) fun u hu => by
    obtain ⟨r, hr, e⟩ := W.trunk_mem hu
    show tr c x y J u ∉ _
    rw [← e]; exact hno r hr
  obtain ⟨φ, r1, r2, r3, r4⟩ := walk_match W W' hψ le_rfl
  refine ⟨φ s, φ, r1, r2, r3, rfl, fun r hr => ⟨(r4 r hr).1, ?_⟩⟩
  have e : ∀ (f : S05.Geometry) (t : ℝ≥0), InTour f t ↔ ∃ a b, (∃ j, f.excursion j = some (a, b)) ∧ t ∈ Ioo a b := fun f t =>
    ⟨fun ⟨j, a, b, hj, hI⟩ => ⟨a, b, ⟨j, hj⟩, hI⟩, fun ⟨a, b, ⟨j, hj⟩, hI⟩ => ⟨j, a, b, hj, hI⟩⟩
  rw [e, e]
  exact (r4 r hr).2

end CriticalFK.P466
