import CriticalFK.P472Hang
import CriticalFK.P472Jor
import CriticalFK.P472SeamE

/-! P472, part 29: the labels on the boundary of a loop follow the curve. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal
namespace CriticalFK.P472
open S05 S44 P112 S04
open P106 (Gen)

theorem circle_add_one (p : ℂ) (u : ℝ) : circleFrom p (u + 1) = circleFrom p u := by
  unfold circleFrom
  have : ((2 * Real.pi * (u + 1) : ℝ) : ℂ) * Complex.I = ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- A label is the point at which the rest of the run has the rest of the length. -/
theorem label_run {ν : Measure ℂ} {l : ℝ} {p₀ : ℂ} (hl : 0 < l) (H : CircleLength ν l) (hp : p₀ ∈ boundaryCircle) {k : ℤ} (hk : k = 1 ∨ k = -1)
    {u q : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hq : q ≤ l) (hm : ν ((fun v : ℝ => circleFrom p₀ (k * v)) '' Ioo u 1) = ENNReal.ofReal (l - q)) :
    boundaryLabel ν p₀ ((if k = 1 then q else -q) / l) = circleFrom p₀ (k * u) := by
  have hfin := P91.CircleLength.finite H
  have hu' : u ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hu
  have hv' : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have a0 : ∀ z, ν {z} = 0 := H.2.2.1
  rcases hk with rfl | rfl
  · have e : ν ((fun v : ℝ => circleFrom p₀ ((1 : ℤ) * v)) '' Ioo u 1) + ν (initialArc p₀ u) = ENNReal.ofReal l := by
      rw [← P91.circle_mass H, ← measure_union_add_inter _ (P91.measurableSet_arc p₀ u)]
      have h1 : (fun v : ℝ => circleFrom p₀ ((1 : ℤ) * v)) '' Ioo u 1 ∩ initialArc p₀ u = ∅ := by
        refine eq_empty_of_forall_notMem ?_
        rintro _ ⟨⟨v, hv, rfl⟩, h2⟩
        have h3 := h2.2
        simp only [Int.cast_one, one_mul] at h3
        rw [P91.turn_circleFrom hp ⟨hu.1.le.trans hv.1.le, hv.2⟩] at h3
        exact absurd h3 (not_lt.2 hv.1.le)
      rw [h1, measure_empty, add_zero]
      refine measure_eq_measure_of_null_sdiff (union_subset ?_ fun z hz => hz.1) (measure_mono_null (fun z hz => ?_) (a0 (circleFrom p₀ u)))
      · rintro _ ⟨v, -, rfl⟩; exact P91.circleFrom_mem hp _
      · by_contra hne
        refine hz.2 ?_
        rcases lt_trichotomy (S04.turn p₀ z) u with h | h | h
        · exact Or.inr ⟨hz.1, by simpa using h⟩
        · exact absurd (show z = _ by rw [← h]; simpa using (P91.circleFrom_turn hp hz.1).symm) hne
        · exact Or.inl ⟨S04.turn p₀ z, ⟨by simpa using h, (P91.turn_mem _ _).2⟩, by simpa using P91.circleFrom_turn hp hz.1⟩
    rw [hm, P91.arc_eq hl H, ← ENNReal.ofReal_add (by linarith) (mul_nonneg (P91.cdf_mem hl H hu').1 hl.le),
      ENNReal.ofReal_eq_ofReal_iff (by nlinarith [(P91.cdf_mem (x := p₀) hl H hu').1]) hl.le] at e
    have e1 : q / l = P91.cdf ν l p₀ u := by rw [div_eq_iff hl.ne']; linarith
    simp only [ite_true, Int.cast_one, one_mul]
    rw [e1, P91.label_cdf hl H hp hu']
  · have e : ν ((fun v : ℝ => circleFrom p₀ ((-1 : ℤ) * v)) '' Ioo u 1) = ν (initialArc p₀ (1 - u)) := by
      refine measure_eq_measure_of_null_sdiff ?_ (measure_mono_null (fun z hz => ?_) (a0 p₀))
      · rintro _ ⟨v, hv, rfl⟩
        have h1 : circleFrom p₀ ((-1 : ℤ) * v) = circleFrom p₀ (1 - v) := by
          rw [← circle_add_one]; congr 1; push_cast; ring
        have h2 : 1 - v ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1, hu.1]⟩
        refine ⟨P91.circleFrom_mem hp _, ?_⟩
        simp only [h1]
        rw [P91.turn_circleFrom hp h2]; linarith [hv.1]
      · by_contra hne
        refine hz.2 ⟨1 - S04.turn p₀ z, ⟨?_, ?_⟩, ?_⟩
        · linarith [hz.1.2]
        · have h1 := (P91.turn_mem p₀ z).1
          rcases h1.lt_or_eq with h | h
          · linarith
          · refine absurd ?_ hne
            have := P91.circleFrom_turn hp hz.1.1
            rw [← h, P91.circleFrom_zero] at this
            exact this.symm
        · show circleFrom p₀ ((-1 : ℤ) * (1 - S04.turn p₀ z)) = z
          rw [← circle_add_one, ← P91.circleFrom_turn hp hz.1.1]
          congr 1
          rw [P91.circleFrom_turn hp hz.1.1]; push_cast; ring
    rw [hm, P91.arc_eq hl H, ENNReal.ofReal_eq_ofReal_iff (by linarith) (mul_nonneg (P91.cdf_mem hl H hv').1 hl.le)] at e
    have e1 : -q / l + 1 = P91.cdf ν l p₀ (1 - u) := by
      field_simp; linarith
    have h0 : ¬ ((-1 : ℤ) = 1) := by decide
    simp only [h0, ite_false]
    rw [← P91.label_add_one, e1, P91.label_cdf hl H hp hv', ← circle_add_one p₀ ((-1 : ℤ) * u)]
    congr 1; push_cast; ring

variable {h : IGBlueprint.HField} {d : MarkedD} {g : Geometry}

/-- A tour is a closed excursion in the disk. -/
theorem tour_hang (C : Crit h g) (hd : Marks d) {m j : ℕ} {a b : ℝ≥0} (hm : Met h m) (e : g.excursion j = some (a, b)) (T : Tours h g m a b) :
    Hang d g a b := by
  have hg := C.gen.tame
  have im0 : ∀ t, 0 ≤ (g.full t).im := hg.2
  have hP : ∀ {s t}, parentTrace d g s = parentTrace d g t → g.full s = g.full t := fun {s t} k => by
    rw [P114.ma_trace hd hg, P114.ma_trace hd hg] at k
    exact P114.ma_inj hd (im0 s) (im0 t) k
  refine ⟨T.lt, ?_, fun s hs t ht k => T.once hs ht (hP k), fun t ht r hr k => ?_, fun t ht => ?_⟩
  · rw [P114.ma_trace hd hg, P114.ma_trace hd hg, T.closed]
  · exact C.fresh_in hm e T (hr.trans_lt ht.1) ⟨ht.1.le, ht.2⟩ (hP k)
  · have h1 : g.full t ∈ QuantumZipper.H := C.fill_half hm.1 (C.ring_sub hm.1 (T.onto ▸ mem_image_of_mem _ ht))
    rw [P114.ma_trace hd hg, ← mem_ball_zero_iff]
    exact (P114.ma_bij hd).mapsTo h1

/-- The facts on the disk of a loop. -/
structure LoopDisk (d : MarkedD) (g : Geometry) (x : PinchDisk S05.D) (a : ℝ≥0) : Prop where
  hang : Hang d g a x.time
  last : ∀ r : ℝ≥0, g.clock r < g.clock x.time → r ≤ a
  cont : ContinuousOn x.chart (closedBall 0 1)
  inj : InjOn x.chart (closedBall 0 1)
  rim : x.chart '' sphere 0 1 = parentTrace d g '' Icc a x.time
  label : ∀ t ∈ Ioo a x.time, ∀ q ≤ x.perimeter, (x.disk.1.2.2 : Measure ℂ) (x.chart ⁻¹' (parentTrace d g '' Ioo t x.time)) = ENNReal.ofReal (x.perimeter - q) →
    (pinchChild 2 d g x).image q = parentTrace d g t

theorem Env.loop_disk (E : Env h d g) {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) (hp : x.positive = true) :
    ∃ a, LoopDisk d g x a := by
  have C := E.smp.crit
  have hd := E.smp.marks
  have hg := C.gen
  have hf := C.fair
  obtain ⟨j, a, he⟩ := Crit.raw_end hx hp
  obtain ⟨m, hm, T⟩ := C.tour.tours j a _ he
  have hang := tour_hang C hd hm he T
  have hcut := (P100.raw_iff.1 hx).1
  -- the region
  have hreg : bornRegion d g (rationalPoint n) = P114.Ma d '' filling h m := by
    obtain ⟨n', x', hx', e1, -, e2⟩ := C.loop_raw 2 hd hm he T
    obtain rfl := E.smp.one hx hx' (by rw [e1])
    exact e2
  have hch : Cht (P114.Ma d '' filling h m) x.chart := by
    rw [← hreg, (P100.raw_iff.1 hx).2.2]; exact hcut.chart hd hf
  obtain ⟨φ, J⟩ := C.fill_jor hm.1
  obtain ⟨G, JG, hG⟩ := J.chart hd (C.fill_half hm.1) hch
  have hcl : G '' closedBall 0 1 = closure (filling h m) := by
    refine Subset.antisymm ?_ (closure_minimal ?_ ((isCompact_closedBall _ _).image_of_continuousOn JG.cont).isClosed)
    · have h1 : G '' closure (ball 0 1) ⊆ closure (G '' ball 0 1) := ContinuousOn.image_closure (by rw [clo_unit]; exact JG.cont)
      rwa [clo_unit, JG.img] at h1
    · rw [← JG.img]; exact image_mono ball_subset_closedBall
  have hGH : MapsTo G (closedBall 0 1) {z | 0 ≤ z.im} := fun z hz =>
    show (0 : ℝ) ≤ _ from le_of_lt (show 0 < (G z).im from C.fill_half hm.1 (hcl ▸ mem_image_of_mem _ hz))
  have hrim : G '' sphere 0 1 = ring h m := by
    rw [C.ring_eq hm.1, ← hcl, ← JG.img, ← JG.inj.image_sdiff_subset ball_subset_closedBall, closedBall_sdiff_ball]
  have cinj : InjOn x.chart (closedBall 0 1) := fun z hz w hw e => by
    rw [hG z hz, hG w hw] at e
    exact JG.inj hz hw (P114.ma_inj hd (hGH hz) (hGH hw) e)
  have hs : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  have rim : x.chart '' sphere 0 1 = parentTrace d g '' Icc a x.time := by
    have h1 : x.chart '' sphere 0 1 = P114.Ma d '' (G '' sphere 0 1) := by
      rw [image_image]; exact image_congr fun z hz => hG z (hs hz)
    rw [h1, hrim, ← T.onto, image_image]
    exact image_congr fun t _ => (P114.ma_trace hd hg.tame t).symm
  refine ⟨a, hang, fun r hr => ?_, hch.cont, cinj, rim, ?_⟩
  · by_contra k
    push Not at k
    rcases le_or_gt r x.time with h1 | h1
    · rw [T.still r ⟨k.le, h1⟩, T.still x.time ⟨T.lt.le, le_rfl⟩] at hr; exact lt_irrefl _ hr
    · exact absurd (C.tour.clock.2.1 h1.le) (not_le.2 hr)
  -- the run
  have ht2 := turn_eq h m
  obtain ⟨p₀, hp0, ϑ, c1, c2, c3, c4, c5⟩ := JG.run T.lt hg.tame.1.continuousOn T.closed T.once
    (fun t ht => by rw [hrim, ← T.onto]; exact mem_image_of_mem _ ht) (k := turn h m)
    (by rcases ht2 with k | k <;> rw [k] <;> norm_num) (T.winds _ (JG.img ▸ mem_image_of_mem _ (mem_ball_self one_pos)))
  have hcirc : ∀ u : ℝ, circleFrom p₀ u ∈ closedBall (0 : ℂ) 1 := fun u => mem_closedBall_zero_iff.2 (le_of_eq (P91.circleFrom_mem hp0 u))
  have hrun : ∀ t ∈ Icc a x.time, x.chart (circleFrom p₀ (turn h m * ϑ t)) = parentTrace d g t := fun t ht => by
    rw [hG _ (hcirc _), c5 t ht, P114.ma_trace hd hg.tame]
  -- the root
  have hroot : incomingPrime d g x = p₀ := by
    obtain ⟨-, -, k1, k2⟩ := P112.pinch_run hd hg.tame hg.full0 hx
    refine cinj (mem_closedBall_zero_iff.2 (le_of_eq k1)) (mem_closedBall_zero_iff.2 hp0.le) ?_
    have h1 := hrun a ⟨le_rfl, T.lt.le⟩
    rw [c2, mul_zero, P91.circleFrom_zero] at h1
    rw [k2, h1, hang.closed, (P100.raw_iff.1 hx).2.2]; rfl
  have hside : x.side = true ↔ turn h m = -1 := by
    have e1 : x.side = birthSide d g (rationalPoint n) := by rw [(P100.raw_iff.1 hx).2.2]; rfl
    have e2 : x.time = (birthTime d g (rationalPoint n)).toNNReal := by rw [(P100.raw_iff.1 hx).2.2]; rfl
    rw [e1, P100.side_exc C.fine (by rw [← e2]; exact he), ← e2, decide_eq_true_iff]
    exact T.mid
  intro t ht q hq hν
  have D := E.child n x hx
  have ht' := Ioo_subset_Icc_self ht
  have hut : ϑ t ∈ Ioo (0 : ℝ) 1 := ⟨by rw [← c2]; exact c4 ⟨le_rfl, T.lt.le⟩ ht' ht.1, by rw [← c3]; exact c4 ht' ⟨T.lt.le, le_rfl⟩ ht.2⟩
  have key := label_run (k := turn h m) (u := ϑ t) D.per D.circle hp0 ht2 hut hq (by
    rw [← hν]
    refine measure_congr ?_
    have h0 : ∀ᵐ z ∂(x.disk.1.2.2 : Measure ℂ), z ∈ boundaryCircle := by rw [ae_iff]; exact D.circle.1
    filter_upwards [h0] with z hz
    refine propext ⟨?_, ?_⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨s, hs1, hs2⟩ := intermediate_value_Icc ht.2.le (c1.mono (Icc_subset_Icc_left ht.1.le)) (show v ∈ Icc (ϑ t) (ϑ x.time) by rw [c3]; exact Ioo_subset_Icc_self hv)
      refine ⟨s, ⟨lt_of_le_of_ne hs1.1 fun k => ?_, lt_of_le_of_ne hs1.2 fun k => ?_⟩, ?_⟩
      · rw [← k] at hs2; exact hv.1.ne hs2
      · rw [k, c3] at hs2; exact hv.2.ne hs2.symm
      · rw [← hrun s ⟨ht.1.le.trans hs1.1, hs1.2⟩, hs2]
    · rintro ⟨s, hs1, hs2⟩
      have hs' : s ∈ Icc a x.time := ⟨(ht.1.trans hs1.1).le, hs1.2.le⟩
      refine ⟨ϑ s, ⟨c4 ht' hs' hs1.1, by rw [← c3]; exact c4 hs' ⟨T.lt.le, le_rfl⟩ hs1.2⟩, ?_⟩
      exact cinj (hcirc _) (mem_closedBall_zero_iff.2 (le_of_eq hz)) (by rw [hrun s hs', hs2]))
  have e3 : (pinchChild 2 d g x).image q = x.chart (boundaryLabel x.disk.1.2.2 (incomingPrime d g x) ((if x.side != x.positive then q else -q) / x.perimeter)) := rfl
  rw [e3, hroot, hp]
  have e4 : (if (x.side != true) = true then q else -q) = if turn h m = 1 then q else -q := by
    rcases ht2 with k | k
    · have : x.side = false := by
        by_contra c; rw [Bool.not_eq_false, hside, k] at c; exact absurd c (by decide)
      rw [this, k]; simp
    · rw [hside.2 k, k]; simp
  rw [e4, key, hrun t ht']

end CriticalFK.P472
