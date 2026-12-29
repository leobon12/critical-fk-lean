import CriticalFK.P1832Hist
import CriticalFK.P231Charts
import CriticalFK.P231Critical
import CriticalFK.P475Area
import CriticalFK.P228Circle
import CriticalFK.P104Arc

/-! P1863, part 1: two charts of one caller differ by an automorphism of the disk, which carries lengths and areas. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1863
open I01 P704 K13 P1832
open S04 (DiskState DiskAut autMap boundaryCircle lengthTurn initialArc turn arcMeasure)

/-- A disk with its own area and length, and with a good rim. -/
structure GoodDisk (d : DiskState) : Prop where
  intr : P231.Intr d
  fine : P158.Fine d
  read : d = S04.diskState 2 d.1
  rim : P228.CircleGood (d.2.2 : Measure ℂ)
  pos : 0 < (d.2.2 : Measure ℂ) univ

/-- All charts of callers are good. -/
structure GoodCharts (r : Tour) : Prop where
  real : r.2.1.1.2.1 = realField r.1
  charts : ∀ n, Met r.2.1 n → S11.ValidQuantumChart depth (alone r.2.1).1 0 n
  disks : ∀ n, Met r.2.1 n → GoodDisk (quantum r.2.1 n).disk

variable {r r' : Tour} {n n' : ℕ}

/-- **The automorphism between two charts of one caller.** -/
theorem exists_move (h : GoodCharts r) (h' : GoodCharts r') (e : realField r.1 = realField r'.1) (hc : SameCaller r r' n n') :
    ∃ A : DiskAut, (∀ z ∈ Metric.closedBall (0 : ℂ) 1, (quantum r'.2.1 n').embed z = (quantum r.2.1 n).embed (autMap A z)) ∧
      (rim r.2.1 n = (rim r'.2.1 n').map (autMap A)) ∧
      (((quantum r.2.1 n).disk.2.1 : Measure ℂ) = ((quantum r'.2.1 n').disk.2.1 : Measure ℂ).map (autMap A)) := by
  obtain ⟨m, m', hR, -⟩ := hc
  have v := h.charts n m
  have v' := h'.charts n' m'
  have f := P231.fits_slot v
  have f' := P231.fits_slot v'
  have hD : (S11.slotCaller depth (alone r.2.1).1 0 n).node.domain = (S11.slotCaller depth (alone r'.2.1).1 0 n').node.domain := by
    have hR' : ((alone r.2.1).1.quantum 0 n).embed '' IGBlueprint.D = ((alone r'.2.1).1.quantum 0 n').embed '' IGBlueprint.D := hR
    refine SetLike.coe_injective (Set.ext fun z => ?_)
    exact (f.mem_iff (z := z)).symm.trans ((by rw [hR'] : _ ↔ _).trans (f'.mem_iff (z := z)))
  rw [← hD] at f'
  obtain ⟨A, hA⟩ := P231.exists_relative f' f
  have hL : (alone r'.2.1).1.liouville 0 = (alone r.2.1).1.liouville 0 := by
    show r'.2.1.1.2.1 = r.2.1.1.2.1
    rw [h.real, h'.real, e]
  have hf : S05.unitField 2 (quantum r'.2.1 n').disk = MoT.chg 2 dWin (autMap A) (S05.unitField 2 (quantum r.2.1 n).disk) := by
    have := P231.reading_eq f f' hA 2 le_top le_top (c := 0) (by rw [P231.Q_two]; exact v.2.2) (by rw [P231.Q_two]; exact v'.2.2)
      (by rw [IGBlueprint.Lib.N25_2Pin.shift_zero, hL])
    rwa [IGBlueprint.Lib.N25_2Pin.shift_zero] at this
  have g := h.disks n m
  have g' := h'.disks n' m'
  exact ⟨A, fun z hz => hA.2.2 z hz, g.intr.boundary g'.intr hf, (P475.fine_move g.fine g'.read hf).2⟩

theorem embed_inj (h : GoodCharts r) (m : Met r.2.1 n) : InjOn (quantum r.2.1 n).embed (Metric.closedBall 0 1) := by
  have := (h.charts n m).2.1
  have e : closure IGBlueprint.D = Metric.closedBall (0 : ℂ) 1 := closure_ball _ one_ne_zero
  rwa [e] at this

theorem circle_closed {z : ℂ} (h : z ∈ boundaryCircle) : z ∈ Metric.closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (le_of_eq h)

theorem arc_move {ν ν' : Measure ℂ} {A : DiskAut} (h : ν = ν'.map (autMap A)) (hν : ν' boundaryCircleᶜ = 0) {x y : ℂ}
    (hx : x ∈ boundaryCircle) (hy : y ∈ boundaryCircle) :
    ν (initialArc (autMap A x) (turn (autMap A x) (autMap A y))) = ν' (initialArc x (turn x y)) := by
  by_cases hne : x = y
  · subst hne
    have t : ∀ w ∈ boundaryCircle, turn w w = 0 := fun w hw => by
      have := P91.turn_circleFrom hw (u := 0) ⟨le_rfl, one_pos⟩
      rwa [P91.circleFrom_zero] at this
    rw [t _ hx, t _ (P88.autMap_circle A hx), P91.arc_zero, P91.arc_zero, measure_empty, measure_empty]
  · rw [h]; exact P104.arc_mass A hν hx hy hne

theorem arc_val (ν : Measure ℂ) (x y : ℂ) : arc ν x y = (ν (initialArc x (turn x y))).toReal := by
  unfold K13.arc S04.arcMeasure; rw [Measure.restrict_apply_univ]

theorem aut_ball (A : DiskAut) {z : ℂ} (h : z ∈ Metric.ball (0 : ℂ) 1) : autMap A z ∈ Metric.ball (0 : ℂ) 1 :=
  mem_ball_zero_iff.2 (P88.mem_disk.1 ((P104.aut_onto A).2.mapsTo (P88.mem_disk.2 (mem_ball_zero_iff.1 h))))

theorem aut_closed (A : DiskAut) {z : ℂ} (h : z ∈ Metric.closedBall (0 : ℂ) 1) : autMap A z ∈ Metric.closedBall (0 : ℂ) 1 := by
  rcases (mem_closedBall_zero_iff.1 h).lt_or_eq with h1 | h1
  · exact Metric.ball_subset_closedBall (aut_ball A (mem_ball_zero_iff.2 h1))
  · exact circle_closed (P88.autMap_circle A h1)

/-- Areas follow the automorphism, for all sets. -/
theorem area_move {ν ν' : Measure ℂ} {A : DiskAut} (h : ν = ν'.map (autMap A)) (hν : ν' (Metric.ball 0 1)ᶜ = 0) {B : Set ℂ}
    (hB : B ⊆ Metric.ball 0 1) : ν (autMap A '' B) = ν' B := by
  have hm := P88.measurable_autMap A
  refine le_antisymm ?_ ?_
  · let T := toMeasurable ν' B ∩ Metric.ball (0 : ℂ) 1
    have mT : MeasurableSet T := (measurableSet_toMeasurable _ _).inter Metric.isOpen_ball.measurableSet
    let S : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ autMap (P88.autI A) ⁻¹' T
    have mS : MeasurableSet S := Metric.isOpen_ball.measurableSet.inter (P88.measurable_autMap _ mT)
    have h1 : autMap A '' B ⊆ S := by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨aut_ball A (hB hz), ?_⟩
      show autMap (P88.autI A) (autMap A z) ∈ T
      rw [P88.autI_autMap A (mem_ball_zero_iff.1 (hB hz)).le]
      exact ⟨subset_toMeasurable _ _ hz, hB hz⟩
    calc ν (autMap A '' B) ≤ ν S := measure_mono h1
      _ = ν' (autMap A ⁻¹' S) := by rw [h, Measure.map_apply hm mS]
      _ ≤ ν' (toMeasurable ν' B ∪ (Metric.ball 0 1)ᶜ) := measure_mono fun z hz => by
          by_cases hb : z ∈ Metric.ball (0 : ℂ) 1
          · left
            have : autMap (P88.autI A) (autMap A z) ∈ T := hz.2
            rw [P88.autI_autMap A (mem_ball_zero_iff.1 hb).le] at this
            exact this.1
          · exact Or.inr hb
      _ ≤ ν' (toMeasurable ν' B) + ν' (Metric.ball 0 1)ᶜ := measure_union_le _ _
      _ = ν' B := by rw [hν, add_zero, measure_toMeasurable]
  · calc ν' B ≤ ν' (autMap A ⁻¹' (autMap A '' B)) := measure_mono (subset_preimage_image _ _)
      _ ≤ ν (autMap A '' B) := by rw [h]; exact Measure.le_map_apply hm.aemeasurable _

/-- Points of the sphere seen in both charts. -/
theorem point_move (h : GoodCharts r) (m : Met r.2.1 n) {A : DiskAut}
    (hA : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, (quantum r'.2.1 n').embed z = (quantum r.2.1 n).embed (autMap A z)) {x x' : ℂ}
    (hx : SamePoint r r' n n' x x') : x = autMap A x' := by
  obtain ⟨h1, h2, h3⟩ := hx
  rw [hA x' (circle_closed h2)] at h3
  exact embed_inj h m (circle_closed h1) (circle_closed (P88.autMap_circle A h2)) h3

/-- **Lengths and areas of one caller are the same in both charts.** -/
theorem same_size (h : GoodCharts r) (h' : GoodCharts r') (e : realField r.1 = realField r'.1) (hc : SameCaller r r' n n') :
    SameSize r r' n n' := by
  obtain ⟨A, hA, hr, ha⟩ := exists_move h h' e hc
  have hν : rim r'.2.1 n' boundaryCircleᶜ = 0 := (h'.disks n' hc.2.1).rim.1
  refine ⟨fun x y x' y' hx hy => ?_, fun B B' hB hB' hE => ?_⟩
  · rw [point_move h hc.1 hA hx, point_move h hc.1 hA hy, arc_val, arc_val, arc_move hr hν hx.2.1 hy.2.1]
  · have hb : ∀ {C : Set ℂ}, C ⊆ Metric.ball 0 1 → C ⊆ Metric.closedBall 0 1 := fun h => h.trans Metric.ball_subset_closedBall
    have e1 : B = autMap A '' B' := by
      have : (quantum r.2.1 n).embed '' B = (quantum r.2.1 n).embed '' (autMap A '' B') := by
        rw [hE, image_image]
        exact image_congr fun z hz => hA z (hb hB' hz)
      refine (embed_inj h hc.1).image_eq_image_iff (hb hB) ?_ |>.1 this
      rintro _ ⟨z, hz, rfl⟩
      exact aut_closed A (hb hB' hz)
    rw [e1]
    refine area_move ha ?_ hB'
    rw [(h'.disks n' hc.2.1).fine.2]
    have := P99.chaos_off (S05.unitField 2 (quantum r'.2.1 n').disk)
    rwa [show points dWin = Metric.ball (0 : ℂ) 1 from IGBlueprint.Lib.N21_1Pair.points_diskWin] at this

end CriticalFK.P1863
