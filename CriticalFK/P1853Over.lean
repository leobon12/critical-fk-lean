import CriticalFK.P1853Tour
import CriticalFK.P1853Ends
import CriticalFK.P1853Rim
import CriticalFK.P231Charts
import CriticalFK.P231Critical
import CriticalFK.P209Nice
import CriticalFK.P104Rep

/-! P1853. **Two explorations over the same seen sphere and the same signed field.** They have the same number of the central wall (`over_of`), each caller
has the same region (`region_over`), and the rims match when the lengths do (`rims_of`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1853
open K13 P1832

/-- Slot of a wall of odd level. -/
theorem odd_slot {J : S10.AuxiliaryField} (N : P209.Nice J) {i : ℕ} {w : S10.Wall} (h : S11.comparisonWalls J i = some w) (hp : S10.WallParity false w) :
    i % 2 = 1 ∧ S10.walls false J (i / 2) = some w := by
  unfold S11.comparisonWalls at h
  split_ifs at h with h2
  · exfalso
    have h3 := ((N.valid true).1 w ⟨_,h⟩).2.1
    unfold S10.WallParity at hp h3
    simp at hp h3
    omega
  · exact ⟨by omega,h⟩

/-- Walls with one trace have one number. -/
theorem slot_unique {J : S10.AuxiliaryField} (N : P209.Nice J) {i j : ℕ} {w v : S10.Wall} (h : S11.comparisonWalls J i = some w)
    (hp : S10.WallParity false w) (h' : S11.comparisonWalls J j = some v) (hp' : S10.WallParity false v) (ht : w.loop.trace = v.loop.trace) :
    i = j := by
  obtain ⟨a,b⟩ := odd_slot N h hp
  obtain ⟨a',b'⟩ := odd_slot N h' hp'
  have hl : w.loop = v.loop := by
    by_contra hne
    have hd := (N.valid false).2.2.2 w v ⟨_,b⟩ ⟨_,b'⟩ hne
    rw [ht, disjoint_self] at hd
    have : v.loop.trace.Nonempty := range_nonempty _
    exact this.ne_empty hd
  have := (N.valid false).2.1 _ _ _ _ b b' hl
  omega

variable {r r' : Tour}

theorem seen_real {v v' : Input} (h : seen v = seen v') : realField v = realField v' := by
  have h1 : (framed v.2.1.1.1).1 = (framed v'.2.1.1.1).1 := congrArg (fun t => t.1.1) h
  have h2 : v.2.1.2 = v'.2.1.2 := congrArg (fun t => t.2.2) h
  unfold realField
  rw [h1, h2]

theorem seen_loops {v v' : Input} (h : seen v = seen v') : loops v = loops v' := congrArg (fun t => t.1.2) h

theorem seen_central {v v' : Input} (h : seen v = seen v') :
    frame v.2.1.1.1 '' v.2.1.1.2.1.trace = frame v'.2.1.1.1 '' v'.2.1.1.2.1.trace := by
  have h1 : v.2.1.1.2.1.map (frame v.2.1.1.1) = v'.2.1.1.2.1.map (frame v'.2.1.1.1) := congrArg (fun t => t.2.1.1) h
  rw [← P38.loop_map_trace, ← P38.loop_map_trace, h1]

/-- **The central wall has one number.** -/
theorem over_of (h : Realizes r.1 r.2) (h' : Realizes r'.1 r'.2) (N : P209.Nice r.2.1.1.1) (hJ : r.2.1.1.1 = r'.2.1.1.1) (hs : seen r.1 = seen r'.1) :
    Over r r' := by
  refine ⟨hJ,?_⟩
  obtain ⟨w,a,b,c⟩ := h.central
  obtain ⟨w',a',b',c'⟩ := h'.central
  rw [← hJ] at a'
  exact slot_unique N a b a' b' (c.trans ((seen_central hs).trans c'.symm))

/-- **The automorphism between the two charts of one caller.** -/
theorem chart_over (h : Realizes r.1 r.2) (h' : Realizes r'.1 r'.2) (o : Over r r') {n : ℕ} (hn : Met r.2.1 n) :
    ∃ A : S04.DiskAut, ∀ z ∈ Metric.closedBall (0 : ℂ) 1, (quantum r'.2.1 n).embed z = (quantum r.2.1 n).embed (S04.autMap A z) := by
  have f := P231.fits_slot (h.charts n hn)
  have f' := P231.fits_slot (h'.charts n ((met_over o n).1 hn))
  have hD : (S11.slotCaller depth (alone r.2.1).1 0 n).node.domain = (S11.slotCaller depth (alone r'.2.1).1 0 n).node.domain :=
    congrArg (fun C : S11.UnroutedCaller => C.node.domain) (caller_over o n)
  rw [← hD] at f'
  obtain ⟨A,hA⟩ := P231.exists_relative f' f
  exact ⟨A,fun z hz => hA.2.2 z hz⟩

theorem ball_onto (A : S04.DiskAut) : S04.autMap A '' Metric.ball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact mem_ball_zero_iff.2 (P88.mem_disk.1 ((P104.aut_onto A).2.mapsTo (P88.mem_disk.2 (mem_ball_zero_iff.1 hz))))
  · intro hw
    have hw' : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
    exact ⟨S04.autMap (P88.autI A) w,
      mem_ball_zero_iff.2 (P88.mem_disk.1 ((P104.aut_onto _).2.mapsTo (P88.mem_disk.2 hw'))),P88.autMap_autI A hw'.le⟩

theorem circle_onto (A : S04.DiskAut) : S04.autMap A '' S04.boundaryCircle = S04.boundaryCircle := by
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩; exact P88.autMap_circle A hz
  · intro hw
    have hw' : ‖w‖ = 1 := hw
    exact ⟨S04.autMap (P88.autI A) w,P88.autMap_circle _ hw,P88.autMap_autI A hw'.le⟩

theorem circle_closed {z : ℂ} (h : z ∈ S04.boundaryCircle) : z ∈ Metric.closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (le_of_eq h)

/-- **Each caller has one region.** -/
theorem region_over (h : Realizes r.1 r.2) (h' : Realizes r'.1 r'.2) (o : Over r r') {n : ℕ} (hn : Met r.2.1 n) :
    S11.callerRegion (alone r.2.1) 0 n = S11.callerRegion (alone r'.2.1) 0 n := by
  obtain ⟨A,hA⟩ := chart_over h h' o hn
  change (quantum r.2.1 n).embed '' Metric.ball 0 1 = (quantum r'.2.1 n).embed '' Metric.ball 0 1
  rw [image_congr fun z hz => hA z (Metric.ball_subset_closedBall hz), ← ball_onto A, image_image, ball_onto A]

theorem same_over (h : Realizes r.1 r.2) (h' : Realizes r'.1 r'.2) (o : Over r r') {n : ℕ} (hn : Met r.2.1 n) : SameCaller r r' n n :=
  ⟨hn,(met_over o n).1 hn,region_over h h' o hn,by rw [caller_over o]⟩

/-- **The rims match.** -/
theorem rims_of (h : Realizes r.1 r.2) (h' : Realizes r'.1 r'.2) (o : Over r r') {n : ℕ} (hn : Met r.2.1 n) (g : GoodRim (rim r.2.1 n))
    (g' : GoodRim (rim r'.2.1 n)) (hz : SameSize r r' n n) :
    Rims (rim r.2.1 n) (rim r'.2.1 n) (quantum r.2.1 n).embed (quantum r'.2.1 n).embed := by
  obtain ⟨A,hA⟩ := chart_over h h' o hn
  refine ⟨g,g',?_,fun x hx y hy e => (h.charts n hn).2.1 (circle_mem_closure hx) (circle_mem_closure hy) e,
    fun x hx y hy x' hx' y' hy' e1 e2 => hz.1 _ _ _ _ ⟨hx,hx',e1⟩ ⟨hy,hy',e2⟩⟩
  rw [image_congr (f := (quantum r'.2.1 n).embed) fun z hz => hA z (circle_closed hz)]
  conv_lhs => rw [← circle_onto A, image_image]

end CriticalFK.P1853
#print axioms CriticalFK.P1853.over_of
#print axioms CriticalFK.P1853.rims_of
