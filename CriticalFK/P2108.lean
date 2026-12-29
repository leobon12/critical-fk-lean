import CriticalFK.P2063Plan
import CriticalFK.P2108Slot
import CriticalFK.P2108Limit

/-! P2108: `P2063.Gap3`, the rim of a child behind a bridge. The slots of the child are the occurrences of the frontier before the bridge between the
heights `L - j` and `L` (`child_slot`), `P1491.LabelFine` says where these lie, and the limit of the labels is `near_aperture`. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2108
open I01 P579 P1491 P2011 S48 P2063 S03

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {q : ℝ × (Bool → Z)}

/-- The height of the slot `l` of the child, in units of the perimeter `K`. -/
theorem height_near {s : F14.Side} {n j l : ℕ} (hj : j + 2 ≤ n) (hl : l < j) {K η A J : ℝ} (h1 : |(n : ℝ) / K - A| < η) (h2 : |(j : ℝ) / K - J| < η)
    {b : Bool} (hb : b = S07.toBool (S08.continuumSide s)) :
    |(heightOf s n j l : ℝ) / K - (A - J + (if b then (l : ℝ) / j else 1 - (l : ℝ) / j) * J)| < 2 * η := by
  have hj0 : (0:ℝ) < j := by exact_mod_cast (Nat.zero_le _).trans_lt hl
  have hθ0 : 0 ≤ (l : ℝ) / j := by positivity
  have hθ1 : (l : ℝ) / j ≤ 1 := (div_le_one hj0).2 (by exact_mod_cast hl.le)
  have hlK : (l : ℝ) / K = (l : ℝ) / j * ((j : ℝ) / K) := by field_simp
  have a1 := abs_lt.1 h1
  have a2 := abs_lt.1 h2
  subst hb
  cases s
  · have e : ((heightOf .left n j l : ℕ) : ℝ) = n - l := by unfold heightOf; push_cast [show l ≤ n by omega]; ring
    rw [e, sub_div, hlK]
    simp only [S08.continuumSide, S07.toBool, Bool.false_eq_true, ite_false]
    rw [abs_lt]; constructor <;> nlinarith
  · have e : ((heightOf .right n j l : ℕ) : ℝ) = n - j + l := by unfold heightOf; push_cast [show j ≤ n by omega]; ring
    rw [e, add_div, sub_div, hlK]
    simp only [S08.continuumSide, S07.toBool, ite_true]
    rw [abs_lt]; constructor <;> nlinarith

/-- **The rim of a child behind a bridge.** -/
theorem rim_neg (S : Coupled Φ q) (red : Bool) (hN : Nice Φ q) {i : ℕ} {c' : S05.PinchDisk S05.D}
    (hc : (stepOf Φ q red).piece (bySize (stepOf Φ q red).path i) = some c') (hneg : c'.positive = false) {σ : ℕ → ℕ} (hσ : S.StepAt red i c' σ) :
    S.KidRim red i c' := by
  intro ε hε
  have hg := hN.step red []
  have hb : S09.LabelInput (stepOf Φ q red).branch := hg.2.2.1
  obtain ⟨a, -, hJ⟩ := P489.exists_isJ hg hc
  change P489.IsJ (stepOf Φ q red).branch c' a at hJ
  obtain ⟨n1, n2⟩ := hJ.neg hneg
  have hper := hJ.per
  have hJ0 : 0 < c'.perimeter := hJ.jordan.1
  have hlt : (c'.time : ℝ≥0∞) < (stepOf Φ q red).path.1 := hJ.jump.2.1
  have hfin : (stepOf Φ q red).path.1 ≠ ⊤ := hb.1.2.1.ne
  have hlt' : (c'.time : ℝ) < (stepOf Φ q red).path.1.toReal := by
    have := (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top hfin).2 hlt
    simpa using this
  obtain ⟨-, -, v, hv, hT⟩ := S.run.frames
  obtain ⟨δ₁, hδ₁, hE⟩ := P660.uniform (f := S.E red) (half_pos hε)
  obtain ⟨δ, hδ, hA⟩ := near_aperture hb hJ hneg (show 0 < δ₁ / 8 by positivity)
  obtain ⟨η, hη, hlt⟩ := exists_between (show 0 < min (min (ε / 6) (δ₁ / 6)) (min (δ / 4) (min (((stepOf Φ q red).path.1.toReal - c'.time) / 2) (c'.perimeter / 4))) by
    have : 0 < (stepOf Φ q red).path.1.toReal - c'.time := sub_pos.2 hlt'
    positivity)
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨a1, a2⟩, a3, a4, a5⟩ := hlt
  have hlim : Tendsto (fun j => ((codeDisk (v j).1 red).1 : ℝ)) atTop atTop :=
    ((hv red).pos_mul_atTop S.run.pos S.scale).congr fun j => div_mul_cancel₀ _ (S.pos j).ne'
  filter_upwards [hT η hη, hlim.eventually_gt_atTop (max 1 (2 / η)), (P33.tendsto_peelingTime.comp hlim).eventually_gt_atTop (1 / η), hσ η hη,
    (S.run.placed 1 one_pos).2 red []] with j h1 h2 h3 h4 ⟨c, h5, _⟩ d hd l hl p hp
  obtain ⟨h2a, h2b⟩ := max_lt_iff.1 h2
  obtain ⟨⟨ev, d', g1, g2, g3⟩, a', ha', st, y₀, g4, g5, g6, g7, g8, g9, g10, g11⟩ := h4 c h5
  obtain rfl : d = d' := Option.some.inj (hd.symm.trans g2)
  obtain rfl : a = a' := by
    have := ha'.trans hJ.side.symm
    cases a <;> cases a' <;> first | rfl | exact absurd this (by simp [S07.toBool])
  have hvc := P1350.finite_valid _ _ h5
  have hpos : 0 < (codeDisk (v j).1 red).1 := by exact_mod_cast one_pos.trans h2a
  -- the same caller in the frame
  have hroot : ∃ D r, S48.IsReroot D c.disk.filling c.sourceIndex r := by
    rcases hvc.2.2 with h | h
    · obtain ⟨D, r, -, h⟩ := P1291.rerootAt_root c.disk h; exact ⟨D, r, h⟩
    · exact ⟨c.disk.filling, Equiv.refl _, rfl, fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl, fun m hm => by omega⟩
  obtain ⟨D, r, hr⟩ := hroot
  obtain ⟨F, c₂, r', dd, ε', c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, ⟨c11, c12⟩, c13⟩ := P2064.term_dart h1 red hpos h5 hr
  have hK : (codeDisk (v j).1 red).1 = c.disk.filling.1 := c3.trans hr.1
  rw [hK] at h2a h2b
  have h3 : 1 / η < F05.peelingTime (c.disk.filling.1 : ℝ) := by rw [← hK]; exact h3
  have hK0 : (0:ℝ) < c.disk.filling.1 := one_pos.trans h2a
  have hT0 : 0 < F05.peelingTime (c.disk.filling.1 : ℝ) := lt_trans (by positivity) h3
  -- the step is a bridge
  have hst : ev.step = st := by
    have : (callerSteps (S.x j).2.1 c)[σ j]? = some ev.step := by simp [callerSteps, g1]
    exact Option.some.inj (this.symm.trans g4)
  have e1 : S07.sideJump (stepOf Φ q red).path a c'.time = -c'.perimeter := by
    have h := hper
    change c'.perimeter = |S07.sideJump (stepOf Φ q red).path a c'.time| at h
    change S07.sideJump (stepOf Φ q red).path a c'.time < 0 at n2
    rw [h, abs_of_neg n2]; ring
  cases st with
  | face s runs =>
    exfalso
    rw [e1] at g9
    have e2 : ((F14.Step.face s runs).increment : ℝ) = runs.length - 2 := by simp [F14.Step.increment]
    rw [e2] at g9
    have h6 := (abs_lt.1 g9).2
    have h7 : -2 / (c.disk.filling.1 : ℝ) ≤ ((runs.length : ℝ) - 2) / c.disk.filling.1 := by gcongr; linarith [(Nat.cast_nonneg runs.length : (0:ℝ) ≤ _)]
    have h8 : 2 / (c.disk.filling.1 : ℝ) < η := by rw [div_lt_iff₀ hη] at h2b; rw [div_lt_iff₀ hK0]; linarith
    rw [neg_div] at h7
    linarith
  | bridge s m =>
    obtain ⟨y, k1, k2, k3, k4, k5⟩ := child_slot hvc c2 hr c4 c5 c6 g1 hst
    have hlen : y₀ = y.frame.lengths := by
      have h6 : σ j ≤ (callerSteps (S.x j).2.1 c).length := (List.getElem?_eq_some_iff.1 g4).1.le
      rw [P488.before_word _ _ h6, k2] at g5
      exact (Option.some.inj g5).symm
    subst hlen
    have hdm : d.disk.filling.1 = m := by rw [g3]; exact k3
    rw [hdm] at hl ⊢
    rw [g3] at hp
    obtain ⟨b, k6, k7⟩ := k5 l hl p hp
    obtain ⟨p₁, hp₁, p', k8, k9⟩ := c13 b p k6
    rw [e1, abs_neg, abs_of_pos hJ0] at g10
    change |(m : ℝ) / c.disk.filling.1 - c'.perimeter| < η at g10
    have hside : S08.continuumSide s = a := g6
    change |(y.frame.lengths.get s : ℝ) / _ - _| < η at g11
    set o : F14.Occurrence := ⟨s, heightOf s (y.frame.lengths.get s) m l⟩ with ho
    have hoy : o.height ≤ y.frame.lengths.get s := by
      cases s <;> simp only [ho, heightOf] <;> omega
    have hov : o.Valid y.frame.lengths.left y.frame.lengths.right := by cases s <;> exact hoy
    have k10 := height_near k4 hl g11 g10 (b := forward c') (by
      rw [hside, forward, hneg, hJ.side]; cases c'.side <;> rfl)
    set θ : ℝ := if forward c' then (l : ℝ) / m else 1 - (l : ℝ) / m with hθ
    have hm0 : (0:ℝ) < m := by exact_mod_cast (Nat.zero_le _).trans_lt hl
    have hθm : 0 ≤ θ ∧ θ ≤ 1 := by
      have h6 : 0 ≤ (l : ℝ) / m := by positivity
      have h7 : (l : ℝ) / m ≤ 1 := (div_le_one hm0).2 (by exact_mod_cast hl.le)
      rw [hθ]; split_ifs <;> constructor <;> linarith
    -- the label in the frame
    obtain ⟨c₃, f1, f2⟩ := labelFine_mono (d := dd) c9 hpos c12
    obtain rfl : c₃ = c₂ := Option.some.inj (f1.symm.trans c1)
    have k11 := abs_lt.1 g8
    have hu1 : S08.stepTime c.disk.filling.1 (σ j) = (σ j : ℝ) / F05.peelingTime c.disk.filling.1 + 1 / F05.peelingTime c.disk.filling.1 := by
      unfold S08.stepTime; rw [add_div]
    have hu2 : 1 / F05.peelingTime (c.disk.filling.1 : ℝ) < η := by rw [div_lt_iff₀ hη] at h3; rw [div_lt_iff₀ hT0]; linarith
    have hu3 : 0 < 1 / F05.peelingTime (c.disk.filling.1 : ℝ) := by positivity
    rw [hu1] at k11
    obtain ⟨t, post, h, w1, w2, w3, w4, w5, w6, w7, w8⟩ := f2 (σ j) y o k1 (by
      rw [show (codeDisk (v j).1 red).1 = c.disk.filling.1 from hK, ← div_le_iff₀ hT0]
      change _ ≤ (stepOf Φ q red).path.1.toReal - η
      linarith [k11.2]) hov
    dsimp only at w5 w6 w7
    have hKr : ((codeDisk (v j).1 red).1 : ℝ) = c.disk.filling.1 := congrArg _ hK
    simp only [hKr] at w5 w6 w7
    change S08.continuumSide o.side = a at hside
    rw [hside] at w4 w7 w8
    have w9 := w8 _ k7 p₁ hp₁
    change |(y.frame.lengths.get s : ℝ) / _ - _| < η at w7
    have x1 := abs_lt.1 w5
    have x2 := abs_lt.1 w6
    have x3 := abs_lt.1 w7
    have x4 := abs_lt.1 g11
    have x5 := abs_lt.1 k10
    have h6 := hA t post h (θ * c'.perimeter) w1 w2 w3 w4 (by rw [abs_lt]; constructor <;> linarith)
      (by change |S09.stateHeight (stepOf Φ q red).path a t post - S07.sideLeft (stepOf Φ q red).path a c'.time| < δ
          have x3' : -η < (y.frame.lengths.get s : ℝ) / c.disk.filling.1 - S09.stateHeight (stepOf Φ q red).path a t post ∧
            (y.frame.lengths.get s : ℝ) / c.disk.filling.1 - S09.stateHeight (stepOf Φ q red).path a t post < η := x3
          rw [abs_lt]; constructor <;> linarith [x3'.1, x3'.2])
      (mul_nonneg hθm.1 hJ0.le) (mul_le_of_le_one_left hJ0.le hθm.2)
      (by change c'.perimeter = S07.sideLeft (stepOf Φ q red).path a c'.time - S07.sidePath (stepOf Φ q red).path a c'.time at n1
          change |h - (S07.sidePath (stepOf Φ q red).path a c'.time + _)| < δ
          have x2' : -η < (heightOf s (y.frame.lengths.get s) m l : ℝ) / c.disk.filling.1 - h ∧ (heightOf s (y.frame.lengths.get s) m l : ℝ) / c.disk.filling.1 - h < η := x2
          rw [abs_lt]; constructor <;> linarith [x2'.1, x2'.2])
    have h7 := P482.dist_coe_le (S09.Bstate (stepOf Φ q red).branch a t post h) (c'.image (θ * c'.perimeter))
    have h8 : dist p' (OnePoint.some (c'.image (θ * c'.perimeter)) : ST3.Sphere) < δ₁ := by
      have w9' : dist (F.place p₁) (OnePoint.some (S09.Bstate (stepOf Φ q red).branch a t post h)) < η := w9
      have := dist_triangle4 p' (F.place p₁) (OnePoint.some (S09.Bstate (stepOf Φ q red).branch a t post h)) (OnePoint.some (c'.image (θ * c'.perimeter)))
      linarith
    have h9 := hE _ _ h8
    change dist (S.H j p) (S.E red (OnePoint.some (c'.image (θ * c'.perimeter)))) < ε
    linarith [dist_triangle (S.H j p) (S.E red p') (S.E red (OnePoint.some (c'.image (θ * c'.perimeter))))]

/-- **The rim of a child behind a bridge**, for almost every pair of fans. -/
theorem Gap3_of : CriticalFK.P2063.Gap3 := by
  intro Ω Z _ _ _ _ T Φ hΦ _
  filter_upwards [nice_ae hΦ] with q h S red i c' hc hneg σ hσ
  exact rim_neg S red h.1 hc hneg hσ

end CriticalFK.P2108
#print axioms CriticalFK.P2108.Gap3_of
