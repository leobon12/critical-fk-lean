import CriticalFK.S10DefsFans
import IGBlueprint.Lib.SphereRiemann
import IGBlueprint.Lib.N47_2FinEdgReg
import IGBlueprint.Lib.N78_MemberStraight

/-! `S10.chordChart` is a chord chart. `chordChart_strip` replaces the old `Classical.epsilon_spec`; `chordChart_disc`
gives the explicit formula in the unit disk, which is what random ends need. The
helper lemmas are in the namespace `S10.Chord`. -/
noncomputable section
open Set Filter Topology IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.SphereTopology IGBlueprint.Lib.SphereRiemann
open scoped Classical ComplexConjugate
namespace CriticalFK.S10.Chord

theorem chordShift_im {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : x ≠ y) :
    0 < (chordShift x y).im := by
  have hn : Complex.normSq (x - y) > 0 := Complex.normSq_pos.2 (sub_ne_zero.2 h)
  have hx' : Complex.normSq x = 1 := by rw [Complex.normSq_eq_norm_sq, hx]; norm_num
  have hy' : Complex.normSq y = 1 := by rw [Complex.normSq_eq_norm_sq, hy]; norm_num
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hn hx' hy'
  simp only [chordShift, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_re,
    Complex.one_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith

theorem chord_factor_ne {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : x ≠ y) :
    (x - y) * chordShift x y ≠ 0 := by
  refine mul_ne_zero (sub_ne_zero.2 h) fun h0 => ?_
  have := chordShift_im hx hy h
  rw [h0] at this
  simp at this

theorem discChord_pt {x y z : ℂ} (hz : z + chordShift x y ≠ 0) :
    discChord x y (pt z) = pt (y + (x - y) * chordShift x y / (z + chordShift x y)) := by
  change translate y (atInfinity _ (invert (pt (z + chordShift x y)))) = _
  rw [invert_pt_of_ne hz]
  change pt _ = pt _
  congr 1
  rw [div_eq_mul_inv]; ring

theorem discChord_pole (x y : ℂ) : discChord x y pole = pt y := by
  change translate y (atInfinity _ (pt 0)) = _
  change pt ((x - y) * chordShift x y * 0 + y) = pt y
  simp

theorem discChord_zero {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : x ≠ y) :
    discChord x y (pt 0) = pt x := by
  have h0 : chordShift x y ≠ 0 := right_ne_zero_of_mul (chord_factor_ne hx hy h)
  rw [discChord_pt (by simpa using h0)]
  congr 1
  rw [zero_add, mul_div_assoc, div_self h0]; ring

theorem continuous_atInfinity_mul {a : ℂ} (ha : a ≠ 0) :
    Continuous (atInfinity (fun z => a * z)) :=
  ((Homeomorph.mulLeft₀ a ha).onePointCongr).continuous

theorem continuous_translate (a : ℂ) : Continuous (IGBlueprint.translate a) :=
  ((Homeomorph.addRight a).onePointCongr).continuous

theorem injective_atInfinity_mul {a : ℂ} (ha : a ≠ 0) :
    Function.Injective (atInfinity (fun z => a * z)) :=
  ((Homeomorph.mulLeft₀ a ha).onePointCongr).injective

theorem injective_translate (a : ℂ) : Function.Injective (IGBlueprint.translate a) :=
  ((Homeomorph.addRight a).onePointCongr).injective

theorem continuous_discChord {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : x ≠ y) :
    Continuous (discChord x y) :=
  (continuous_translate y).comp ((continuous_atInfinity_mul (chord_factor_ne hx hy h)).comp
    (continuous_invert.comp (continuous_translate _)))

theorem injective_discChord {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : x ≠ y) :
    Function.Injective (discChord x y) :=
  (injective_translate y).comp ((injective_atInfinity_mul (chord_factor_ne hx hy h)).comp
    (invertHomeo.injective.comp (injective_translate _)))

theorem chord_norm_identity {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (z : ℂ) :
    Complex.normSq (z + chordShift x y) -
      Complex.normSq (y * (z + chordShift x y) + (x - y) * chordShift x y) =
      2 * Complex.normSq (x - y) * z.im := by
  have hx' : Complex.normSq x = 1 := by rw [Complex.normSq_eq_norm_sq, hx]; norm_num
  have hy' : Complex.normSq y = 1 := by rw [Complex.normSq_eq_norm_sq, hy]; norm_num
  have hs : x * chordShift x y = Complex.I * (x - y) := by
    have hc : x * conj x = 1 := by rw [Complex.mul_conj, hx']; norm_num
    unfold chordShift
    linear_combination (-(Complex.I * y)) * hc
  have he : y * (z + chordShift x y) + (x - y) * chordShift x y =
      y * z + Complex.I * (x - y) := by rw [← hs]; ring
  rw [he]
  have ht : Complex.normSq (chordShift x y) = Complex.normSq (x - y) := by
    have := congrArg Complex.normSq hs
    simpa [Complex.normSq_mul, hx'] using this
  rw [Complex.normSq_add, Complex.normSq_add, ht, Complex.normSq_mul, Complex.normSq_mul,
    hy', Complex.normSq_I]
  simp only [chordShift, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.conj_re, Complex.conj_im, map_mul, map_sub, map_one,
    Complex.conj_I, Complex.neg_re, Complex.neg_im, Complex.conj_conj] at hx' hy' ⊢
  linear_combination (-(2 * z.im)) * hx'

theorem half_iff (z : ℂ) : pt z ∈ half ↔ 0 < z.im := by
  constructor
  · rintro ⟨w, hw, he⟩
    rw [← OnePoint.coe_injective he]; exact hw
  · exact fun h => ⟨z, h, rfl⟩

theorem disc_iff (z : ℂ) : pt z ∈ disc ↔ ‖z‖ < 1 := by
  constructor
  · rintro ⟨w, hw, he⟩
    rw [← OnePoint.coe_injective he]; exact mem_ball_zero_iff.1 hw
  · exact fun h => ⟨z, mem_ball_zero_iff.2 h, rfl⟩

theorem shift_ne {x y z : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : x ≠ y) (hz : 0 ≤ z.im) :
    z + chordShift x y ≠ 0 := by
  intro h0
  have h1 := congrArg Complex.im h0
  have h2 := chordShift_im hx hy h
  simp only [Complex.add_im, Complex.zero_im] at h1
  linarith

theorem discChord_norm {x y z : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : x ≠ y)
    (hz : z + chordShift x y ≠ 0) :
    ‖y + (x - y) * chordShift x y / (z + chordShift x y)‖ < 1 ↔ 0 < z.im := by
  have hp : 0 < Complex.normSq (z + chordShift x y) := Complex.normSq_pos.2 hz
  have hd : 0 < Complex.normSq (x - y) := Complex.normSq_pos.2 (sub_ne_zero.2 h)
  have he : y + (x - y) * chordShift x y / (z + chordShift x y) =
      (y * (z + chordShift x y) + (x - y) * chordShift x y) / (z + chordShift x y) := by
    field_simp
  rw [he, ← sq_lt_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_div,
    div_lt_one hp, ← sub_pos, chord_norm_identity hx hy z]
  constructor
  · intro hh; exact pos_of_mul_pos_right hh (by positivity)
  · intro hh; positivity

/-- The explicit map is a chord chart of the unit disk. -/
theorem discChord_chart {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : x ≠ y) :
    ChordChart (discChord x y) disc (pt x) (pt y) := by
  have hhalf : IsRegion half := by
    refine ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_const Complex.continuous_im), ?_⟩
    exact ((convex_halfSpace_im_gt 0).isConnected ⟨Complex.I, by simp⟩).image _
      OnePoint.continuous_coe.continuousOn
  refine ⟨⟨⟨hhalf, isRegion_disc, ⟨?_, (injective_discChord hx hy h).injOn, ?_⟩,
    (continuous_discChord hx hy h).continuousOn, ?_⟩,
    (continuous_discChord hx hy h).continuousOn⟩, discChord_zero hx hy h, discChord_pole x y⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hz' : 0 < z.im := hz
    have hn := shift_ne hx hy h hz'.le
    change discChord x y (pt z) ∈ disc
    rw [discChord_pt hn, disc_iff]
    exact (discChord_norm hx hy h hn).2 hz'
  · rintro _ ⟨w, hw, rfl⟩
    have hw' : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
    have hwy : w - y ≠ 0 := by
      intro h0; rw [sub_eq_zero.1 h0, hy] at hw'; exact lt_irrefl _ hw'
    have ha := chord_factor_ne hx hy h
    let z := (x - y) * chordShift x y / (w - y) - chordShift x y
    have hs : z + chordShift x y = (x - y) * chordShift x y / (w - y) := by simp [z]
    have hn : z + chordShift x y ≠ 0 := by rw [hs]; exact div_ne_zero ha hwy
    have hv : y + (x - y) * chordShift x y / (z + chordShift x y) = w := by
      rw [hs, div_div_cancel₀ ha]; ring
    refine ⟨pt z, (half_iff z).2 ((discChord_norm hx hy h hn).1 (by rw [hv]; exact hw')), ?_⟩
    rw [discChord_pt hn, hv]
  · intro z hz _
    have hn := shift_ne hx hy h ((half_iff z).1 hz).le
    have hd : DifferentiableAt ℂ
        (fun z => y + (x - y) * chordShift x y / (z + chordShift x y)) z := by
      fun_prop (disch := exact hn)
    apply hd.congr_of_eventuallyEq
    filter_upwards [(isOpen_ne_fun (continuous_id.add continuous_const)
      continuous_const).mem_nhds hn] with t ht
    change value (discChord x y (pt t)) = _
    rw [discChord_pt (show t + chordShift x y ≠ 0 from ht)]; rfl

theorem onSphere_dWin : onSphere dWin = disc := by
  show pt '' (interior D) = pt '' D
  rw [show interior D = D from Metric.isOpen_ball.interior_eq]

theorem extended_id : Extended id disc disc := by
  refine ⟨⟨SphereRiemann.isRegion_disc, SphereRiemann.isRegion_disc, bijOn_id _,
    continuousOn_id, fun z _ _ => ?_⟩, continuousOn_id⟩
  have he : localCoord id = id := rfl
  rw [he]; exact differentiableAt_id

theorem baseChart_spec {U : Window} (h : JordanDisk (onSphere U)) :
    Extended (baseChart U) disc (onSphere U) ∧ InjOn (baseChart U) (closure disc) := by
  unfold baseChart
  split_ifs with hU
  · rw [hU, onSphere_dWin]; exact ⟨extended_id, injOn_id _⟩
  · exact Classical.epsilon_spec
      (p := fun f => Extended f disc (onSphere U) ∧ InjOn f (closure disc)) h

theorem baseChart_surj {U : Window} (h : JordanDisk (onSphere U)) {x : Sph}
    (hx : x ∈ closure (onSphere U)) : ∃ z ∈ closure disc, baseChart U z = x := by
  obtain ⟨h1, _⟩ := baseChart_spec h
  have hc : IsCompact (baseChart U '' closure disc) :=
    isClosed_closure.isCompact.image_of_continuousOn h1.2
  have hs : onSphere U ⊆ baseChart U '' closure disc := by
    rw [← h1.1.2.2.1.image_eq]; exact image_mono subset_closure
  exact hc.isClosed.closure_subset_iff.2 hs hx

/-- The point of the circle which the base chart sends to a boundary point. -/
theorem baseChart_inverse {U : Window} (h : JordanDisk (onSphere U)) {x : Sph}
    (hx : x ∈ frontier (onSphere U)) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ value (InverseOn (baseChart U) (closure disc) x) = z ∧
      baseChart U (pt z) = x := by
  obtain ⟨h1, _⟩ := baseChart_spec h
  have hs := Classical.epsilon_spec (p := fun z => z ∈ closure disc ∧ baseChart U z = x)
    (baseChart_surj h (frontier_subset_closure hx))
  have hz : InverseOn (baseChart U) (closure disc) x ∈ closure disc := hs.1
  have hv : baseChart U (InverseOn (baseChart U) (closure disc) x) = x := hs.2
  obtain ⟨z, hzb, he⟩ := N78Ray.closure_disc.subset hz
  refine ⟨z, le_antisymm (mem_closedBall_zero_iff.1 hzb) (not_lt.1 fun hl => ?_), ?_, ?_⟩
  · have hm : baseChart U (pt z) ∈ onSphere U :=
      h1.1.2.2.1.mapsTo ((disc_iff z).2 hl)
    have hu : IsOpen (onSphere U) := h1.1.2.1.1
    rw [show pt z = _ from he] at hm
    rw [hv, ← hu.interior_eq] at hm
    exact hx.2 hm
  · rw [← he]; rfl
  · rw [show pt z = _ from he]; exact hv

end CriticalFK.S10.Chord

namespace CriticalFK.S10
open Chord

/-- The chord chart of a Jordan window is a chord chart, and injective up to the boundary. -/
theorem chordChart_strip {U : Window} (h : JordanDisk (onSphere U)) {x y : Sph}
    (hx : x ∈ frontier (onSphere U)) (hy : y ∈ frontier (onSphere U)) (hxy : x ≠ y) :
    StripChart (chordChart U x y) (onSphere U) x y := by
  obtain ⟨a, ha, hav, hax⟩ := baseChart_inverse h hx
  obtain ⟨b, hb, hbv, hby⟩ := baseChart_inverse h hy
  have hab : a ≠ b := by rintro rfl; exact hxy (hax.symm.trans hby)
  obtain ⟨h1, h2⟩ := baseChart_spec h
  have hs := N47_2Fin.strip_after
    ⟨discChord_chart ha hb hab, (injective_discChord ha hb hab).injOn⟩
    (by rintro ⟨w, _, hw⟩; exact OnePoint.coe_ne_infty w hw) h1.2 h2 fun z hz => by
      have h3 : baseChart U (pt z) ≠ pole := by
        intro he
        obtain ⟨w, _, hw⟩ := he ▸ h1.1.2.2.1.mapsTo hz
        exact OnePoint.coe_ne_infty w hw
      exact ⟨h3, h1.1.2.2.2.2 z hz h3⟩
  rw [h1.1.2.2.1.image_eq, hax, hby] at hs
  rw [chordChart, ite_eq_left h, hav, hbv]
  exact hs

/-- In the unit disk it is the explicit one. -/
theorem chordChart_disc {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    chordChart dWin (pt x) (pt y) = discChord x y := by
  have hj : JordanDisk (onSphere dWin) := by
    rw [onSphere_dWin]; exact ⟨id, extended_id, injOn_id _⟩
  have hb : baseChart dWin = id := ite_eq_left rfl
  have hi : ∀ z : ℂ, ‖z‖ = 1 → value (InverseOn (baseChart dWin) (closure disc) (pt z)) = z := by
    intro z hz
    have hs := Classical.epsilon_spec
      (p := fun u => u ∈ closure disc ∧ baseChart dWin u = pt z)
      ⟨pt z, by rw [N78Ray.closure_disc]; exact ⟨z, by simp [hz], rfl⟩, by rw [hb]; rfl⟩
    have h2 : InverseOn (baseChart dWin) (closure disc) (pt z) = pt z :=
      (congrFun hb _).symm.trans hs.2
    exact congrArg value h2
  rw [chordChart, ite_eq_left hj, hi x hx, hi y hy, hb]
  rfl

/-- For the unit disk: a chord chart, injective up to the boundary. -/
theorem chordChart_dWin {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : x ≠ y) :
    StripChart (chordChart dWin (pt x) (pt y)) (onSphere dWin) (pt x) (pt y) := by
  rw [chordChart_disc hx hy, Chord.onSphere_dWin]
  exact ⟨discChord_chart hx hy h, (injective_discChord hx hy h).injOn⟩

end CriticalFK.S10
