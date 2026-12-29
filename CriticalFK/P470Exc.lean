import CriticalFK.P470Par
import CriticalFK.P470Corr

/-! P470, part 7: two linked explorations: excursions, positive births, charts, sizes and roots of the cut disks correspond. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P470
open S05 S44
open S04 (DiskAut autMap)
open P112 (Cht Marks)
open P100 (Fine2 Cuts)

/-- The open excursions are disjoint: no end of one is inside another. -/
def Ends (g : Geometry) : Prop := ∀ j a b, g.excursion j = some (a, b) → a < b ∧ ¬ InTour g a ∧ ¬ InTour g b

theorem ends_tour {h : HField} {g : Geometry} (H : IsTour h g) : Ends g := by
  intro j a b hj
  obtain ⟨n, -, T⟩ := H.tours j a b hj
  have h0 : ∀ t ∈ Icc a b, min ((t : ℝ) - a) (b - t) = 0 → ¬ InTour g t := fun t ht e => by
    rw [← H.zeroGap_iff]
    show g.driver t = g.force t
    rw [T.gap t ht, e]; simp
  have hab : (a : ℝ) ≤ b := NNReal.coe_le_coe.2 T.lt.le
  exact ⟨T.lt, h0 a ⟨le_rfl, T.lt.le⟩ (by rw [sub_self]; exact min_eq_left (by linarith)),
    h0 b ⟨T.lt.le, le_rfl⟩ (by rw [sub_self]; exact min_eq_right (by linarith))⟩

variable {f : ℂ → ℂ} {φ : ℝ≥0 → ℝ≥0} {d d' : MarkedD} {g g' : Geometry} {x₀ : ℝ≥0} {X X' : ℝ≥0∞}

namespace Par
variable (P : Par f φ d d' g g' x₀ X X')
include P

theorem exc_fwd (E : Ends g) (E' : Ends g') {j : ℕ} {a b : ℝ≥0} (hj : g.excursion j = some (a, b)) (ha : x₀ ≤ a) (hb : (b : ℝ≥0∞) < X) :
    ∃ j', g'.excursion j' = some (φ a, φ b) := by
  obtain ⟨hab, na, nb⟩ := E j a b hj
  obtain ⟨m, hm⟩ := exists_between hab
  have lX : ∀ s ≤ b, (s : ℝ≥0∞) < X := fun s hs => (ENNReal.coe_le_coe.2 hs).trans_lt hb
  have hm0 := ha.trans hm.1.le
  obtain ⟨j', a', b', hj', hm'⟩ := (P.tour m hm0 (lX m hm.2.le)).1 ⟨j, a, b, hj, hm⟩
  obtain ⟨hab', na', nb'⟩ := E' j' a' b' hj'
  have e1 : a' = φ a := by
    rcases lt_trichotomy a' (φ a) with h | h | h
    · refine absurd ((P.tour a ha (lX a hab.le)).2 ⟨j', a', b', hj', h, ?_⟩) na
      exact (P.mono a m ha hm.1 (lX m hm.2.le)).trans hm'.2
    · exact h
    · obtain ⟨s, h1, h2, rfl⟩ := P.onto a' ((ENNReal.coe_lt_coe.2 hm'.1).trans (P.maps m hm0 (lX m hm.2.le)))
      refine absurd ((P.tour s h1 h2).1 ⟨j, a, b, hj, (P.lt_iff ha (lX a hab.le) h1 h2).1 h, ?_⟩) na'
      exact ((P.lt_iff h1 h2 hm0 (lX m hm.2.le)).1 hm'.1).trans hm.2
  have e2 : b' = φ b := by
    rcases lt_trichotomy b' (φ b) with h | h | h
    · obtain ⟨s, h1, h2, rfl⟩ := P.onto b' ((ENNReal.coe_lt_coe.2 h).trans (P.maps b (ha.trans hab.le) hb))
      refine absurd ((P.tour s h1 h2).1 ⟨j, a, b, hj, ?_, (P.lt_iff h1 h2 (ha.trans hab.le) hb).1 h⟩) nb'
      exact hm.1.trans ((P.lt_iff hm0 (lX m hm.2.le) h1 h2).1 hm'.2)
    · exact h
    · refine absurd ((P.tour b (ha.trans hab.le) hb).2 ⟨j', a', b', hj', ?_, h⟩) nb
      exact hm'.1.trans (P.mono m b hm0 hm.2 hb)
  exact ⟨j', by rw [hj', e1, e2]⟩

theorem exc_back (E : Ends g) (E' : Ends g') (h0 : ¬ InTour g x₀) {j' : ℕ} {a' b' : ℝ≥0} (hj' : g'.excursion j' = some (a', b'))
    (hb' : (b' : ℝ≥0∞) < X') : ∃ j a b, g.excursion j = some (a, b) ∧ x₀ ≤ a ∧ (b : ℝ≥0∞) < X ∧ φ a = a' ∧ φ b = b' := by
  obtain ⟨hab', na', nb'⟩ := E' j' a' b' hj'
  obtain ⟨m', hm'⟩ := exists_between hab'
  have lX' : ∀ s ≤ b', (s : ℝ≥0∞) < X' := fun s hs => (ENNReal.coe_le_coe.2 hs).trans_lt hb'
  obtain ⟨m, m1, m2, rfl⟩ := P.onto m' (lX' m' hm'.2.le)
  obtain ⟨p, p1, p2, rfl⟩ := P.onto a' (lX' a' hab'.le)
  obtain ⟨q, q1, q2, rfl⟩ := P.onto b' hb'
  obtain ⟨j, a, b, hj, hm⟩ := (P.tour m m1 m2).2 ⟨j', _, _, hj', hm'⟩
  obtain ⟨hab, na, nb⟩ := E j a b hj
  have pm := (P.lt_iff p1 p2 m1 m2).1 hm'.1
  have mq := (P.lt_iff m1 m2 q1 q2).1 hm'.2
  have ha : x₀ ≤ a := by
    by_contra h
    exact h0 ⟨j, a, b, hj, not_le.1 h, m1.trans_lt hm.2⟩
  have aX : (a : ℝ≥0∞) < X := (ENNReal.coe_lt_coe.2 hm.1).trans m2
  have e1 : p = a := by
    rcases lt_trichotomy p a with h | h | h
    · exact absurd ((P.tour a ha aX).2 ⟨j', _, _, hj', P.mono p a p1 h aX, P.mono a q ha (hm.1.trans mq) q2⟩) na
    · exact h
    · exact absurd ((P.tour p p1 p2).1 ⟨j, a, b, hj, h, pm.trans hm.2⟩) na'
  have e2 : q = b := by
    rcases lt_trichotomy q b with h | h | h
    · exact absurd ((P.tour q q1 q2).1 ⟨j, a, b, hj, hm.1.trans mq, h⟩) nb'
    · exact h
    · have bX : (b : ℝ≥0∞) < X := (ENNReal.coe_lt_coe.2 h).trans q2
      have b0 := ha.trans hab.le
      exact absurd ((P.tour b b0 bX).2 ⟨j', _, _, hj', P.mono p b p1 (pm.trans hm.2) bX, P.mono b q b0 h q2⟩) nb
  exact ⟨j, a, b, hj, ha, by rw [← e2]; exact q2, by rw [e1], by rw [e2]⟩

theorem positive (E : Ends g) (E' : Ends g') (h0 : ¬ InTour g x₀) {T : ℝ≥0} (hT : x₀ < T) (hT' : (T : ℝ≥0∞) < X) :
    isPositiveBirth g T ↔ isPositiveBirth g' (φ T) := by
  constructor
  · rintro ⟨j, a, b, hj, rfl⟩
    have ha : x₀ ≤ a := by
      by_contra h
      exact h0 ⟨j, a, T, hj, not_le.1 h, hT⟩
    obtain ⟨j', hj'⟩ := P.exc_fwd E E' hj ha hT'
    exact ⟨j', _, _, hj', rfl⟩
  · rintro ⟨j', a', b', hj', e⟩
    obtain ⟨j, a, b, hj, ha, hb, -, eb⟩ := P.exc_back E E' h0 hj' (e ▸ P.maps T hT.le hT')
    refine ⟨j, a, b, hj, ?_⟩
    exact P.inj hT.le hT' (ha.trans (E j a b hj).1.le) hb (by rw [eb, e])

/-- **The partner of a cut in the interval**: region, chart, field and root correspond, by one automorphism of the disk. -/
theorem partner {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) (h0 : x₀ < x.time) (h1 : (x.time : ℝ≥0∞) < X) :
    ∃ n' x', rawCut 2 d' g' n' = some x' ∧ x'.time = φ x.time ∧ x.chart '' IGBlueprint.D = f '' (x'.chart '' IGBlueprint.D) ∧
      bornRegion d g (rationalPoint n) = f '' bornRegion d' g' (rationalPoint n') ∧
      ∃ θ : DiskAut, (∀ z : ℂ, ‖z‖ ≤ 1 → x.chart (autMap θ z) = f (x'.chart z)) ∧
        unitField 2 x'.disk.1 = chg 2 dWin (autMap θ) (unitField 2 x.disk.1) ∧
        autMap θ (incomingPrime d' g' x') = incomingPrime d g x ∧ ‖incomingPrime d' g' x'‖ = 1 := by
  obtain ⟨c, hn, ex⟩ := P100.raw_iff.1 hx
  have et : x.time = (birthTime d g (rationalPoint n)).toNNReal := by rw [ex]; rfl
  obtain ⟨z, hz, ez, hb, hr, c'⟩ := P.cut_back c (et ▸ h0) (by rw [cut_time c, ← et]; exact h1)
  have hf' := P.fin'.fair
  have hp := c'.probe P.marks' hf'
  have cp := c'.of_mem P.marks' hf' hp
  have er := c'.region_eq P.marks' hf' hp
  have eb := c'.birth_eq P.marks' hf' hp
  have hx' := c'.raw P.marks' hf' 2
  set n' := firstProbe (bornRegion d' g' z)
  set x' := P100.recd 2 d' g' (rationalPoint n') with ex'
  have et' : x'.time = φ x.time := by
    show (birthTime d' g' (rationalPoint n')).toNNReal = _
    rw [eb, hb, ENNReal.toNNReal_coe, et]
  have hR : bornRegion d g (rationalPoint n) = f '' bornRegion d' g' (rationalPoint n') := by rw [er]; exact hr
  have cF : Cht (bornRegion d g (rationalPoint n)) x.chart := by rw [ex]; exact c.chart P.marks P.fin.fair
  have cF' : Cht (bornRegion d' g' (rationalPoint n')) x'.chart := cp.chart P.marks' hf'
  obtain ⟨θ, hθ⟩ := chart_comp P.cht cF cF' cp.sub hR.symm
  have hu : unitField 2 x'.disk.1 = chg 2 dWin (autMap θ) (unitField 2 x.disk.1) := by
    have h := field_comp (D := d.1.1) (D' := d'.1.1) P.cht (P100.target_sub d g P.marks P.fin.fair x₀) cF c.sub cF' cp.sub P.field hθ
    rw [ex] at h ⊢
    exact h
  obtain ⟨a1, a2, a3⟩ := prime_acc P.marks P.fin.fair hx
  obtain ⟨b1, b2, b3⟩ := prime_acc P.marks' hf' hx'
  refine ⟨n', x', hx', et', ?_, hR, θ, hθ, hu, ?_, b1⟩
  · have i1 : x.chart '' IGBlueprint.D = _ := cF.bij.image_eq
    have i2 : x'.chart '' IGBlueprint.D = _ := cF'.bij.image_eq
    rw [i1, i2, hR]
  have hcut : P112.Cut (parentTrace d g) x.time (bornRegion d g (rationalPoint n)) (targetComponent d g x.time) := by
    rw [et]; exact c.cut P.marks P.fin.fair
  have k1 : ‖autMap θ (incomingPrime d' g' x')‖ = 1 := P88.autMap_circle θ b1
  have k2 : x.chart (autMap θ (incomingPrime d' g' x')) = parentTrace d g x.time := by
    rw [hθ _ b1.le, b2, et', P.trace x.time h0.le h1]
  refine P112.acc_unique hcut cF k1 a1 k2 a2 ?_ a3
  intro m hm O hO hpO
  have hm1 : max m x₀ < x.time := max_lt hm h0
  have hc := (P104.cont_autMap θ b1.le).preimage_mem_nhds (hO.mem_nhds hpO)
  obtain ⟨O', h2, h3, h4⟩ := mem_nhds_iff.1 hc
  have m1 : (max m x₀ : ℝ≥0) < X := (ENNReal.coe_lt_coe.2 hm1).trans h1
  obtain ⟨s', hs', q', hq', k3, k4⟩ := b3 (φ (max m x₀)) (by rw [et']; exact P.mono _ _ (le_max_right _ _) hm1 h1) O' h3 h4
  rw [et'] at hs'
  obtain ⟨s, s1, s2, rfl⟩ := P.onto s' ((ENNReal.coe_lt_coe.2 hs'.2).trans (P.maps _ h0.le h1))
  refine ⟨s, ⟨(le_max_left _ _).trans_lt ((P.lt_iff (le_max_right _ _) m1 s1 s2).1 hs'.1), (P.lt_iff s1 s2 h0.le h1).1 hs'.2⟩,
    autMap θ q', h2 hq', P88.autMap_circle θ k3, ?_⟩
  rw [hθ _ k3.le, k4, P.trace s s1 s2]

/-- Every cut of the second exploration in the interval is a partner. -/
theorem onto_cut {n' : ℕ} {x' : PinchDisk S05.D} (hx' : rawCut 2 d' g' n' = some x') (h1 : (x'.time : ℝ≥0∞) < X') :
    ∃ n x, rawCut 2 d g n = some x ∧ x₀ < x.time ∧ (x.time : ℝ≥0∞) < X ∧ φ x.time = x'.time ∧
      bornRegion d g (rationalPoint n) = f '' bornRegion d' g' (rationalPoint n') := by
  obtain ⟨c', -, ex'⟩ := P100.raw_iff.1 hx'
  have et' : x'.time = (birthTime d' g' (rationalPoint n')).toNNReal := by rw [ex']; rfl
  obtain ⟨T, hT, hT', hb, eT, hr, c⟩ := P.cut_fwd c' (by rw [cut_time c', ← et']; exact h1)
  have hf := P.fin.fair
  have e2 : (P100.recd 2 d g (rationalPoint (firstProbe (bornRegion d g (f (rationalPoint n')))))).time = T := by
    show (birthTime d g _).toNNReal = T
    rw [c.birth_eq P.marks hf (c.probe P.marks hf), hb, ENNReal.toNNReal_coe]
  refine ⟨_, _, c.raw P.marks hf 2, by rw [e2]; exact hT, by rw [e2]; exact hT', by rw [e2, eT, et'], ?_⟩
  rw [c.region_eq P.marks hf (c.probe P.marks hf), hr]

end Par
end CriticalFK.P470
