import CriticalFK.P1863Size
import CriticalFK.P1853Ends
import CriticalFK.P1853Rim

/-! P1854: two charts of one caller, one by one (the proof of `P1863.exists_move`, for two bases): lengths, areas and labels agree. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1854
open K13 (depth arc)
open S04 (autMap DiskAut boundaryCircle)

variable {b b' : S11.ComparisonBase} {n : ℕ}

theorem chart_move (v : S11.ValidQuantumChart depth b 0 n) (v' : S11.ValidQuantumChart depth b' 0 n)
    (hD : (S11.slotCaller depth b 0 n).node.domain = (S11.slotCaller depth b' 0 n).node.domain) (hL : b.liouville 0 = b'.liouville 0)
    (g : P1863.GoodDisk (b.quantum 0 n).disk) (g' : P1863.GoodDisk (b'.quantum 0 n).disk) :
    ∃ A : DiskAut, (∀ z ∈ Metric.closedBall (0 : ℂ) 1, (b'.quantum 0 n).embed z = (b.quantum 0 n).embed (autMap A z)) ∧
      (((b.quantum 0 n).disk.2.2 : Measure ℂ) = ((b'.quantum 0 n).disk.2.2 : Measure ℂ).map (autMap A)) ∧
      (((b.quantum 0 n).disk.2.1 : Measure ℂ) = ((b'.quantum 0 n).disk.2.1 : Measure ℂ).map (autMap A)) := by
  have f := P231.fits_slot v
  have f' := P231.fits_slot v'
  rw [← hD] at f'
  obtain ⟨A, hA⟩ := P231.exists_relative f' f
  have hf : S05.unitField 2 (b'.quantum 0 n).disk = MoT.chg 2 dWin (autMap A) (S05.unitField 2 (b.quantum 0 n).disk) := by
    have := P231.reading_eq f f' hA 2 le_top le_top (c := 0) (by rw [P231.Q_two]; exact v.2.2) (by rw [P231.Q_two]; exact v'.2.2)
      (by rw [IGBlueprint.Lib.N25_2Pin.shift_zero, hL])
    rwa [IGBlueprint.Lib.N25_2Pin.shift_zero] at this
  exact ⟨A, fun z hz => hA.2.2 z hz, g.intr.boundary g'.intr hf, (P475.fine_move g.fine g'.read hf).2⟩

theorem embed_inj (v : S11.ValidQuantumChart depth b 0 n) : InjOn (b.quantum 0 n).embed (Metric.closedBall 0 1) := by
  have e : closure IGBlueprint.D = Metric.closedBall (0 : ℂ) 1 := closure_ball _ one_ne_zero
  have := v.2.1
  rwa [e] at this

theorem good_rim {d : S04.DiskState} (g : P1863.GoodDisk d) : P1853.GoodRim (d.2.2 : Measure ℂ) := (P1853.goodRim_iff _).2 ⟨g.rim, g.pos⟩

/-- **Same lengths, same areas.** -/
theorem chart_same (v : S11.ValidQuantumChart depth b 0 n) (v' : S11.ValidQuantumChart depth b' 0 n)
    (hD : (S11.slotCaller depth b 0 n).node.domain = (S11.slotCaller depth b' 0 n).node.domain) (hL : b.liouville 0 = b'.liouville 0)
    (g : P1863.GoodDisk (b.quantum 0 n).disk) (g' : P1863.GoodDisk (b'.quantum 0 n).disk) :
    P1853.Rims (b.quantum 0 n).disk.2.2 (b'.quantum 0 n).disk.2.2 (b.quantum 0 n).embed (b'.quantum 0 n).embed ∧
    ∀ B B' : Set ℂ, B ⊆ Metric.ball 0 1 → B' ⊆ Metric.ball 0 1 → (b.quantum 0 n).embed '' B = (b'.quantum 0 n).embed '' B' →
      ((b.quantum 0 n).disk.2.1 : Measure ℂ) B = ((b'.quantum 0 n).disk.2.1 : Measure ℂ) B' := by
  obtain ⟨A, hA, hr, ha⟩ := chart_move v v' hD hL g g'
  have hi := embed_inj v
  have cc : ∀ {z : ℂ}, z ∈ boundaryCircle → z ∈ Metric.closedBall (0 : ℂ) 1 := P1863.circle_closed
  have pt : ∀ x ∈ boundaryCircle, ∀ x' ∈ boundaryCircle, (b.quantum 0 n).embed x = (b'.quantum 0 n).embed x' → x = autMap A x' := by
    intro x hx x' hx' e
    rw [hA x' (cc hx')] at e
    exact hi (cc hx) (cc (P88.autMap_circle A hx')) e
  refine ⟨⟨good_rim g, good_rim g', ?_, hi.mono fun z hz => cc hz, ?_⟩, ?_⟩
  · ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨autMap (P88.autI A) x, P88.autMap_circle _ hx, ?_⟩
      rw [hA _ (cc (P88.autMap_circle _ hx)), P88.autMap_autI A (le_of_eq hx)]
    · rintro ⟨x, hx, rfl⟩
      exact ⟨autMap A x, P88.autMap_circle A hx, (hA x (cc hx)).symm⟩
  · intro x hx y hy x' hx' y' hy' ex ey
    rw [pt x hx x' hx' ex, pt y hy y' hy' ey, P1863.arc_val, P1863.arc_val, P1863.arc_move hr g'.rim.1 hx' hy']
  · intro B B' hB hB' hE
    have hb : ∀ {C : Set ℂ}, C ⊆ Metric.ball 0 1 → C ⊆ Metric.closedBall 0 1 := fun h => h.trans Metric.ball_subset_closedBall
    have e1 : B = autMap A '' B' := by
      have : (b.quantum 0 n).embed '' B = (b.quantum 0 n).embed '' (autMap A '' B') := by
        rw [hE, image_image]
        exact image_congr fun z hz => hA z (hb hB' hz)
      refine (hi.image_eq_image_iff (hb hB) ?_).1 this
      rintro _ ⟨z, hz, rfl⟩
      exact P1863.aut_closed A (hb hB' hz)
    rw [e1]
    refine P1863.area_move ha ?_ hB'
    rw [g'.fine.2]
    have := P99.chaos_off (S05.unitField 2 (b'.quantum 0 n).disk)
    rwa [show points dWin = Metric.ball (0 : ℂ) 1 from IGBlueprint.Lib.N21_1Pair.points_diskWin] at this

end CriticalFK.P1854
