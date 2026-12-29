import CriticalFK.P1874Walls

/-! P1874: `H20.SmallWalls` from the interfaces of `P1874Defs`. Order of the constants: p, a set of places with one lower bound, t, then the
constants of `Spread` and `ToSmall`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1874
open I01 P567

/-- Places off the marks: there the prototype can be carried. -/
def openPlaces : Set Place := {y | y.2 ≠ 0 ∧ FreeDisk y.1 y.2 10 5}

theorem spots_ac : (volume : Measure Place) ≪ spots := absolutelyContinuous_toFinite _

theorem spots_ac' : spots ≪ (volume : Measure Place) := toFinite_absolutelyContinuous _

theorem openPlaces_pos : spots openPlaces ≠ 0 := by
  intro h0
  have h1 : (volume : Measure Place) openPlaces = 0 := spots_ac h0
  have hsub : Metric.ball (0:ℂ) (1/10) ×ˢ Metric.ball (1:ℂ) (1/10) ⊆ openPlaces := by
    rintro ⟨z, a⟩ ⟨hz, ha⟩
    rw [mem_ball_zero_iff] at hz
    rw [Metric.mem_ball, dist_eq_norm] at ha
    have key : ∀ w ∈ Metric.closedBall (10:ℂ) 5, ‖z + a * w - 10‖ ≤ 8 := by
      intro w hw
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      have e : z + a * w - 10 = z + (a - 1) * (w - 10) + 10 * (a - 1) + (w - 10) := by ring
      have h2 : ‖(a - 1) * (w - 10)‖ ≤ 1/10 * 5 := by rw [norm_mul]; gcongr
      have h3 : ‖10 * (a - 1)‖ ≤ 1 := by
        rw [norm_mul]; have : ‖(10:ℂ)‖ = 10 := by norm_num
        rw [this]; linarith
      rw [e]
      have := norm_add_le (z + (a - 1) * (w - 10) + 10 * (a - 1)) (w - 10)
      have := norm_add_le (z + (a - 1) * (w - 10)) (10 * (a - 1))
      have := norm_add_le z ((a - 1) * (w - 10))
      linarith
    refine ⟨fun h => ?_, ⟨isCompact_closedBall _ _, fun h => ?_, fun h => ?_⟩,
      ⟨(isCompact_closedBall _ _).image (by fun_prop), ?_, ?_⟩⟩
    · change a = 0 at h; rw [h] at ha; norm_num at ha
    · rw [Metric.mem_closedBall, dist_eq_norm] at h; norm_num at h
    · rw [Metric.mem_closedBall, dist_eq_norm] at h; norm_num at h
    · rintro ⟨w, hw, h⟩
      have := key w hw
      rw [show z + a * w = 0 from h] at this; norm_num at this
    · rintro ⟨w, hw, h⟩
      have := key w hw
      rw [show z + a * w = 1 from h] at this; norm_num at this
  have h2 := measure_mono_null hsub h1
  exact ((Metric.isOpen_ball.prod Metric.isOpen_ball).measure_pos volume
    ⟨((0:ℂ),(1:ℂ)), Metric.mem_ball_self (by norm_num), Metric.mem_ball_self (by norm_num)⟩).ne' h2

theorem nonzero_ae : ∀ᵐ y ∂spots, y.2 ≠ 0 := by
  refine spots_ac'.ae_le ?_
  have h : (volume : Measure Place) = (volume : Measure ℂ).prod volume := rfl
  rw [h]
  exact Measure.quasiMeasurePreserving_snd.ae (p := fun a : ℂ => a ≠ 0) (by simp [ae_iff])

section
variable {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} {ξ : ℝ}

/-- The probability of E at the place y. -/
def hit (x : OrdinaryData Ω) (ξ : ℝ) (i : ℤ) (E : Set NearRead) (y : Place) : ℝ≥0∞ := ordinaryFieldLaw x (placeRead x ξ i y ⁻¹' E)

theorem hit_aemeasurable [IsFiniteMeasure (ordinaryFieldLaw x)] (h : JointRead x ξ) (i : ℤ) {E : Set NearRead} (hE : MeasurableSet E) :
    AEMeasurable (hit x ξ i E) spots := by
  obtain ⟨r, hr, he⟩ := h.1 i
  refine ⟨fun y => ordinaryFieldLaw x {ω | r (y,ω) ∈ E}, measurable_measure_prodMk_left (hr hE), ?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod he] with y hy
  refine measure_congr ?_
  filter_upwards [hy] with ω hω
  exact propext (by change placeRead x ξ i y ω ∈ E ↔ r (y,ω) ∈ E; rw [hω])

theorem small_walls_of (hf : IsFiniteMeasure (ordinaryFieldLaw x)) (h1 : ToPlaces x ξ) (hj : JointRead x ξ) (hw : WallsAtScale x)
    (h2 : Spread x ξ) (h3 : ToSmall x ξ) : H20.SmallWalls x ξ := by
  intro p hp
  have hP : (0 : ℝ≥0∞) < ENNReal.ofReal p := ENNReal.ofReal_pos.2 hp
  have h1' : ∀ y : Place, ∃ q : ℝ≥0∞, y ∈ openPlaces → 0 < q ∧ ∀ (i : ℤ) (E : Set NearRead), MeasurableSet E →
      ENNReal.ofReal p ≤ ordinaryFieldLaw x (nearRead x ξ i ⁻¹' E) → q ≤ hit x ξ i E y := fun y => by
    by_cases hy : y ∈ openPlaces
    · obtain ⟨q, hq⟩ := h1 y hy.1 hy.2 _ hP
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose q hq using h1'
  obtain ⟨n, hn⟩ : ∃ n : ℕ, spots {y | y ∈ openPlaces ∧ ((n : ℝ≥0∞) + 1)⁻¹ ≤ q y} ≠ 0 := by
    by_contra hno
    push Not at hno
    refine openPlaces_pos (measure_mono_null (fun y hy => ?_) (measure_iUnion_null hno))
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (hq y hy).1.ne'
    refine mem_iUnion.2 ⟨n, hy, (ENNReal.inv_le_inv.2 le_self_add).trans hn.le⟩
  set ε : ℝ≥0∞ := ((n : ℝ≥0∞) + 1)⁻¹ with hε
  have e0 : ε ≠ 0 := ENNReal.inv_ne_zero.2 (by finiteness)
  have e1 : ε ≠ ∞ := ENNReal.inv_ne_top.2 (by positivity)
  set c : ℝ≥0∞ := ε * spots {y | y ∈ openPlaces ∧ ε ≤ q y} with hc
  have c0 : c ≠ 0 := mul_ne_zero e0 hn
  have c1 : c ≠ ∞ := ENNReal.mul_ne_top e1 (measure_ne_top _ _)
  have hlow : ∀ (i : ℤ) (E : Set NearRead), MeasurableSet E → ENNReal.ofReal p ≤ ordinaryFieldLaw x (nearRead x ξ i ⁻¹' E) →
      c ≤ ∫⁻ y, hit x ξ i E y ∂spots := fun i E hE hpE =>
    (mul_le_mul_right (measure_mono fun y hy => hy.2.trans ((hq y hy.1).2 i E hE hpE)) ε).trans
      (mul_meas_ge_le_lintegral₀ (hit_aemeasurable hj i hE) ε)
  have hs : spots univ + 1 ≠ ∞ := by finiteness
  obtain ⟨t, t0, t1, ht⟩ := hw (c / 2 / (spots univ + 1)) (ENNReal.div_pos (ENNReal.half_pos c0).ne' hs)
  obtain ⟨c', hc', H2⟩ := h2 t (c / 2) t0 t1 (ENNReal.half_pos c0)
  obtain ⟨p', hp', H3⟩ := h3 t c' t0 t1 hc'
  have hm : min p' 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  refine ⟨t, (min p' 1).toReal, t0, t1, ENNReal.toReal_pos (lt_min hp' one_pos).ne' hm, fun i E hE hpE => ?_⟩
  rw [ENNReal.ofReal_toReal hm]
  refine (min_le_left _ _).trans (H3 i E hE (H2 i E hE ?_))
  have h4 : ∫⁻ y, hit x ξ i E y ∂spots ≤ ∫⁻ y, walledHit x ξ t i E y ∂spots + c / 2 := by
    calc ∫⁻ y, hit x ξ i E y ∂spots ≤ ∫⁻ y, (walledHit x ξ t i E y + c / 2 / (spots univ + 1)) ∂spots := by
          refine lintegral_mono_ae ?_
          filter_upwards [nonzero_ae] with y hy
          refine le_trans ?_ (add_le_add_right (ht y hy) _)
          refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
          by_cases hg : Good t y (ordinaryFields x ω)
          · exact Or.inl ⟨hω, hg⟩
          · exact Or.inr hg
      _ = ∫⁻ y, walledHit x ξ t i E y ∂spots + c / 2 / (spots univ + 1) * spots univ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const]
      _ ≤ _ := by
          gcongr
          calc c / 2 / (spots univ + 1) * spots univ ≤ c / 2 / (spots univ + 1) * (spots univ + 1) := by gcongr; exact le_self_add
            _ = c / 2 := ENNReal.div_mul_cancel (by positivity) hs
  have h5 : c / 2 + c / 2 ≤ ∫⁻ y, walledHit x ξ t i E y ∂spots + c / 2 := by
    rw [ENNReal.add_halves]; exact (hlow i E hE hpE).trans h4
  exact (ENNReal.add_le_add_iff_right (ENNReal.div_ne_top c1 (by norm_num))).1 h5

end
end CriticalFK.P1874
#print axioms CriticalFK.P1874.small_walls_of
