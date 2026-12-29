import CriticalFK.P91Split
import CriticalFK.P101DiskLaw
import CriticalFK.P114Labels
import CriticalFK.P166Repair
import CriticalFK.S08DefsCountable

/-! Boundary labels from the target and from the source of a marked disk. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P166
open S04 P91

variable {ν : Measure ℂ} {s : ℝ} {x : ℂ}

lemma circleFrom_add (x : ℂ) (u w : ℝ) : circleFrom (circleFrom x u) w = circleFrom x (u + w) := by
  unfold circleFrom
  rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

/-- A label further on the arc, read from an earlier label. -/
theorem label_forward (hs : 0 < s) (H : CircleLength ν s) (hx : x ∈ boundaryCircle) {τ σ : ℝ}
    (h0 : 0 ≤ τ) (h1 : τ < σ) (h2 : σ < 1) :
    boundaryLabel ν (boundaryLabel ν x τ) (σ - τ) = boundaryLabel ν x σ := by
  have := CircleLength.finite H
  set y := boundaryLabel ν x τ
  set p := boundaryLabel ν x σ
  have hy : y ∈ boundaryCircle := label_mem ν hx τ
  have hp : p ∈ boundaryCircle := label_mem ν hx σ
  set u := turn x y
  set v := turn x p
  have hu := turn_mem x y
  have hv := turn_mem x p
  have hcu : cdf ν s x u = τ := turn_label hs H hx ⟨h0, h1.trans h2⟩
  have hcv : cdf ν s x v = σ := turn_label hs H hx ⟨h0.trans h1.le, h2⟩
  have huv : u < v := by
    by_contra h
    have := cdf_mono (x := x) hs H (not_lt.1 h)
    rw [hcu, hcv] at this; linarith
  have hyu : circleFrom x u = y := circleFrom_turn hx hy
  have hpv : circleFrom y (v - u) = p := by
    rw [← hyu, circleFrom_add, add_sub_cancel]; exact circleFrom_turn hx hp
  have harc : initialArc y (v - u) = initialArc x v \ initialArc x u := by
    ext z
    constructor
    · rintro ⟨hz, h⟩
      have hw := turn_mem y z
      have e : circleFrom x (u + turn y z) = z := by
        rw [← circleFrom_add, hyu, circleFrom_turn hy hz]
      have h3 : turn x z = u + turn y z := by
        conv_lhs => rw [← e]
        exact turn_circleFrom hx ⟨by linarith [hw.1, hu.1], by linarith [hv.2]⟩
      exact ⟨⟨hz, by rw [h3]; linarith⟩, fun h4 => by
        have := h4.2; rw [h3] at this; linarith [hw.1]⟩
    · rintro ⟨⟨hz, h⟩, h'⟩
      have h3 : u ≤ turn x z := not_lt.1 fun h4 => h' ⟨hz, h4⟩
      have e : circleFrom y (turn x z - u) = z := by
        rw [← hyu, circleFrom_add, add_sub_cancel, circleFrom_turn hx hz]
      refine ⟨hz, ?_⟩
      have h4 : turn y z = turn x z - u := by
        conv_lhs => rw [← e]
        exact turn_circleFrom hy ⟨by linarith, by linarith [hu.1, hv.2]⟩
      rw [h4]; linarith
  have hc : cdf ν s y (v - u) = σ - τ := by
    rw [P91.cdf, harc, measure_sdiff (arc_mono x huv.le) (measurableSet_arc x u).nullMeasurableSet
      (measure_ne_top _ _), arc_eq hs H, arc_eq hs H, hcu, hcv,
      ← ENNReal.ofReal_sub _ (mul_nonneg h0 hs.le),
      ENNReal.toReal_ofReal (by nlinarith)]
    field_simp
  rw [← hc, label_cdf hs H hy ⟨by linarith, by linarith [hu.1, hv.2]⟩, hpv]

/-- **Change of the reference point.** -/
theorem label_shift (hs : 0 < s) (H : CircleLength ν s) (hx : x ∈ boundaryCircle) {τ σ : ℝ}
    (hτ : τ ∈ Ioo (0 : ℝ) 1) (hσ : σ ∈ Ioo (0 : ℝ) 1) :
    boundaryLabel ν (boundaryLabel ν x τ) (σ - τ) = boundaryLabel ν x σ := by
  have back : ∀ {y : ℂ}, y ∈ boundaryCircle → ∀ {ρ : ℝ}, ρ ∈ Ioo (0 : ℝ) 1 →
      boundaryLabel ν (boundaryLabel ν y ρ) (1 - ρ) = y := fun {y} hy {ρ} hρ => by
    have hcirc : Function.Periodic (boundaryLabel ν y) 1 := fun t => label_add_one ν y t
    -- approach the full turn from below
    have hc1 := label_cont hs H (label_mem ν hy ρ)
    have hc2 := label_cont hs H hy
    have l1 : Tendsto (fun t => boundaryLabel ν (boundaryLabel ν y ρ) (t - ρ)) (𝓝[Ioo ρ 1] 1)
        (𝓝 (boundaryLabel ν (boundaryLabel ν y ρ) (1 - ρ))) :=
      ((hc1.comp (continuous_id.sub continuous_const)).tendsto 1).mono_left nhdsWithin_le_nhds
    have l2 : Tendsto (fun t => boundaryLabel ν y t) (𝓝[Ioo ρ 1] 1) (𝓝 (boundaryLabel ν y 1)) :=
      (hc2.tendsto 1).mono_left nhdsWithin_le_nhds
    have hne : (𝓝[Ioo ρ 1] (1 : ℝ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hρ.2.ne]; exact right_mem_Icc.2 hρ.2.le
    have e := tendsto_nhds_unique (l1.congr' (eventually_mem_nhdsWithin.mono fun t ht =>
      label_forward hs H hy hρ.1.le ht.1 ht.2)) l2
    rw [e, ← zero_add (1 : ℝ), label_add_one]
    exact P114.label_zero ν y
  rcases lt_trichotomy τ σ with h | h | h
  · exact label_forward hs H hx hτ.1.le h hσ.2
  · subst h; rw [sub_self]; exact P114.label_zero ν _
  · have h1 := label_forward hs H hx hσ.1.le h hτ.2
    have h2 := back (label_mem ν hx σ) (ρ := τ - σ) ⟨by linarith, by linarith [hτ.2, hσ.1]⟩
    rw [h1, show 1 - (τ - σ) = (σ - τ) + 1 by ring, label_add_one] at h2
    exact h2

/-! ### The marked disk -/

/-- Position of a request from the source. -/
def position (z : ℝ × ℝ) : S08.RealRequest → ℝ
  | none => z.1 / (z.1 + z.2)
  | some (a, u) => sideLabel z (S08.continuumSide a) u

lemma position_mem {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) {r : S08.RealRequest}
    (hr : ∀ a u, r = some (a, u) → 0 < u ∧ u < S07.coordinate (S08.continuumSide a) z) :
    position z r ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := hz
  have ht : 0 < z.1 + z.2 := add_pos h1 h2
  rcases r with _ | ⟨a, u⟩
  · exact ⟨div_pos h1 ht, (div_lt_one ht).2 (by linarith)⟩
  · obtain ⟨h3, h4⟩ := hr a u rfl
    cases a
    · exact ⟨div_pos (sub_pos.2 h4) ht, (div_lt_one ht).2 (by linarith)⟩
    · exact ⟨div_pos (by linarith) ht, (div_lt_one ht).2 (by
        have : u < z.2 := h4
        linarith)⟩

/-- A marked disk whose target is at the length `z.1` from the source. -/
structure GoodDisk (d : S05.MarkedD) (z : ℝ × ℝ) : Prop where
  length : CircleLength d.1.1.2.2 (z.1 + z.2)
  source : d.1.2 ∈ boundaryCircle
  target : d.2 = boundaryLabel d.1.1.2.2 d.1.2 (z.1 / (z.1 + z.2))

/-- The target of a request, read from the target `y` of the disk. -/
def targetOf (ν : Measure ℂ) (y : ℂ) (l : ℝ) : S08.RealRequest → ℂ
  | none => y
  | some (a, u) => boundaryLabel ν y ((if a = .left then -u else u) / l)

/-- The target of a request, read from the source. -/
theorem target_eq {d : S05.MarkedD} {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (D : GoodDisk d z)
    {r : S08.RealRequest}
    (hr : ∀ a u, r = some (a, u) → 0 < u ∧ u < S07.coordinate (S08.continuumSide a) z) :
    targetOf d.1.1.2.2 d.2 (z.1 + z.2) r = boundaryLabel d.1.1.2.2 d.1.2 (position z r) := by
  have ht : 0 < z.1 + z.2 := add_pos hz.1 hz.2
  have hτ : z.1 / (z.1 + z.2) ∈ Ioo (0 : ℝ) 1 := position_mem hz (r := none) (by simp)
  have hp := position_mem hz hr
  rcases r with _ | ⟨a, u⟩
  · exact D.target
  · have h := label_shift ht D.length D.source hτ hp
    rw [← D.target] at h
    rw [← h]; unfold targetOf
    cases a
    · simp only [ite_true]; congr 1
      simp only [position, sideLabel, S07.sideLabel, S08.continuumSide]; field_simp; ring
    · simp only [reduceCtorEq, ite_false]; congr 1
      simp only [position, sideLabel, S07.sideLabel, S08.continuumSide]; field_simp; ring

/-- The mark at a relative length. -/
def mark (t : ℝ) (p : S05.D) : S05.MarkedD := (p, boundaryLabel p.1.2.2 p.2 t)

lemma signed_eq (z : ℝ × ℝ) (c : ℝ) [IsProbabilityMeasure (S05.K 2 (z.1 + z.2))]
    [IsProbabilityMeasure (gffLaw dWin fun _ => c)] : S07.signedInputLaw z c =
    ((S05.K 2 (z.1 + z.2)).prod (gffLaw dWin fun _ => c)).map
      (Prod.map (mark (z.1 / (z.1 + z.2))) id) := by
  have := Measure.map_prod_map (S05.K 2 (z.1 + z.2)) (gffLaw dWin fun _ => c)
    (measurable_mark (z.1 / (z.1 + z.2))) measurable_id
  rw [Measure.map_id] at this
  exact this

theorem K_prob (hL : L4_4_limit) {s : ℝ} (hs : 0 < s) : IsProbabilityMeasure (S05.K 2 s) := by
  have := P101.disk_prob (γ := 2) (Or.inr rfl) s
  exact sampled_prob hs (((hL _ hs).2.1).mono fun d hd => hd.1)

/-- Almost every marked disk is good. -/
theorem good_disk (hL : L4_4_limit) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) :
    ∀ᵐ p ∂S05.K 2 (z.1 + z.2), GoodDisk (mark (z.1 / (z.1 + z.2)) p) z := by
  have hs : 0 < z.1 + z.2 := add_pos hz.1 hz.2
  exact (sampled_good (γ := 2) hs (((hL _ hs).2.1).mono fun d hd => hd.1)).mono
    fun q hq => ⟨hq.1, hq.2, rfl⟩

end CriticalFK.P166
