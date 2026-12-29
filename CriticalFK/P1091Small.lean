import CriticalFK.P1091Side
import CriticalFK.P202SideSmall

/-! P1091: the first carpet on each side of almost every wall which avoids infinity is small, for an
arbitrary preliminary witness, from the disk clause of U6.1c. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal

namespace CriticalFK.P1091
open S10 P1013 P202

theorem small_mono {U : Window} {A B : Set ℂ} (h : A ⊆ B) (hB : SmallCarpet U B) : SmallCarpet U A := by
  intro K hK hKU
  obtain ⟨C, d, hC, hd, N, hN⟩ := hB K hK hKU
  refine ⟨C, d, hC, hd, N, fun n hn => (measure_mono ?_).trans (hN n hn)⟩
  rintro z ⟨w, hw, hz⟩
  exact ⟨w, ⟨h hw.1, hw.2⟩, hz⟩

/-- The rate with one integer parameter. -/
def rate (m n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (((m : ℝ) + 1) * Real.rpow 2 (-(n : ℝ) * (1 / ((m : ℝ) + 1))))

theorem le_rate {C d : ℝ} (hd : 0 < d) :
    ∃ m : ℕ, ∀ n : ℕ, ENNReal.ofReal (C * Real.rpow 2 (-(n : ℝ) * d)) ≤ rate m n := by
  obtain ⟨a, ha⟩ := exists_nat_ge C
  obtain ⟨b, hb⟩ := exists_nat_one_div_lt hd
  refine ⟨max a b, fun n => ENNReal.ofReal_le_ofReal ?_⟩
  have h1 : C ≤ ((max a b : ℕ) : ℝ) + 1 :=
    ha.trans ((Nat.cast_le.2 (le_max_left a b)).trans (by linarith))
  have h2 : 1 / (((max a b : ℕ) : ℝ) + 1) ≤ d :=
    (one_div_le_one_div_of_le (by positivity) (by
      have : (b : ℝ) ≤ ((max a b : ℕ) : ℝ) := Nat.cast_le.2 (le_max_right a b)
      linarith)).trans hb.le
  have h3 : Real.rpow 2 (-(n : ℝ) * d) ≤ Real.rpow 2 (-(n : ℝ) * (1 / (((max a b : ℕ) : ℝ) + 1))) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonpos_left h2 (neg_nonpos.2 (Nat.cast_nonneg n)))
  exact mul_le_mul h1 h3 (Real.rpow_nonneg zero_le_two _) (by positivity)

/-- The event of small carpets, through countably many conditions. -/
def Ev (s : Side) (x : Wall × PlaneField) : Prop :=
  ∀ F : Finset (ℕ × ℕ), kb F ⊆ points (sw s x.1) → ∃ m N : ℕ, ∀ n : ℕ, N ≤ n → ar s F n x ≤ rate m n

theorem measurable_lay (h1 : S43.U6_1a) (s : Side) : Measurable (lay s) :=
  (measurable_firstLayer h1.1 ⊤).comp (((measurable_sw s).comp measurable_fst).prodMk
    (((measurable_datum s).comp measurable_fst).prodMk measurable_snd))

theorem measurable_ar (h1 : S43.U6_1a) (s : Side) (F : Finset (ℕ × ℕ)) (n : ℕ) : Measurable (ar s F n) := by
  have h2 := meas_hit_joint (Ω := Wall × PlaneField) (F := fun x => (lay s x).trace)
    (fun O hO => measurable_lay h1 s (measurable_layer_hit hO)) ((2 : ℝ) ^ (-(n : ℤ)))
  exact measurable_measure_prodMk_left ((measurable_snd (isCompact_kb F).isClosed.measurableSet).inter h2)

theorem measurableSet_ev (h1 : S43.U6_1a) (s : Side) : MeasurableSet {x | Ev s x} := by
  have e : {x | Ev s x} = ⋂ F : Finset (ℕ × ℕ), ({x : Wall × PlaneField | kb F ⊆ points (sw s x.1)}ᶜ ∪
      ⋃ m : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), {x | ar s F n x ≤ rate m n}) := by
    ext x
    simp only [mem_iInter, mem_union, mem_iUnion, mem_compl_iff, mem_ofPred_eq, Ev]
    exact forall_congr' fun F => imp_iff_not_or
  rw [e]
  refine MeasurableSet.iInter fun F => MeasurableSet.union ?_ ?_
  · exact (measurable_fst (measurableSet_sub_sw s (isCompact_kb F))).compl
  · exact MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n =>
      MeasurableSet.iInter fun _ => measurableSet_le (measurable_ar h1 s F n) measurable_const

/-- The event gives a small carpet. -/
theorem small_of_ev {s : Side} {W : Wall} (hW : W.Valid) {h : PlaneField} (hE : Ev s (W, h)) :
    SmallCarpet (sideWindow W s) (lay s (W, h)).trace := by
  intro K hK hKV
  obtain ⟨F, hF, hFV⟩ := exists_fb hK (sideWindow W s).isOpen hKV
  obtain ⟨m, N, hN⟩ := hE F (by rw [sw_eq hW]; exact hFV)
  obtain ⟨R, hR, hsub⟩ := hK.exists_cthickening_subset_open (fb F).isOpen hF
  obtain ⟨N', hN'⟩ := exists_small_scale hR
  refine ⟨(m : ℝ) + 1, 1 / ((m : ℝ) + 1), by positivity, by positivity, max N N', fun n hn => ?_⟩
  refine (measure_mono ?_).trans (hN n ((le_max_left _ _).trans hn))
  rintro z ⟨w, ⟨hw, hwK⟩, hz⟩
  refine ⟨fb_sub_kb F (hsub ?_), w, hw, by rw [mem_ball, dist_comm]; exact hz⟩
  exact mem_cthickening_of_dist_le z w R K hwK (hz.le.trans (hN' n ((le_max_right _ _).trans hn)))

/-- A small carpet gives the event. -/
theorem ev_of_small {s : Side} {W : Wall} (hW : W.Valid) {h : PlaneField}
    (hS : SmallCarpet (sideWindow W s) (lay s (W, h)).trace) : Ev s (W, h) := by
  intro F hF
  have hF' : kb F ⊆ points (sideWindow W s) := by rw [← sw_eq hW]; exact hF
  obtain ⟨R, hR, hsub⟩ := (isCompact_kb F).exists_cthickening_subset_open (sideWindow W s).isOpen hF'
  obtain ⟨N', hN'⟩ := exists_small_scale hR
  obtain ⟨C, d, -, hd, N, hN⟩ := hS _ (isCompact_kb F).cthickening hsub
  obtain ⟨m, hm⟩ := le_rate (C := C) hd
  refine ⟨m, max N N', fun n hn => (measure_mono ?_).trans
    ((hN n ((le_max_left _ _).trans hn)).trans (hm n))⟩
  rintro z ⟨hz, w, hw, hwz⟩
  rw [mem_ball] at hwz
  exact ⟨w, ⟨hw, mem_cthickening_of_dist_le w z R _ hz (hwz.le.trans (hN' n ((le_max_right _ _).trans hn)))⟩,
    by rw [dist_comm]; exact hwz⟩

/-- **The side carpets are small**, for almost every wall which avoids infinity. -/
theorem ae_side_small (h1 : S43.U6_1a) (hD : U6_1c_disk) {p : Bool} {Q : Measure WallSample}
    (hQ : PreliminaryCoupling p Q) {L : PalmSample → PlaneField} (hm : Measurable L)
    (he : ∀ᵐ x ∂wallCampbell Q, L x = liftAtWall x.1.1 x.2) (s : Side) :
    ∀ᵐ x ∂wallCampbell Q, pole ∉ x.2.loop.trace →
      SmallCarpet (sideWindow x.2 s) (sideLayer x s).trace := by
  have h2 := side_transfer hQ hm he s (measurableSet_ev h1 s) fun W hW hp μ _ hμ => by
    have h3 := hD _ (side_dirichlet hW hp s) (W.datum s)
    rw [← hμ] at h3
    filter_upwards [ae_of_ae_map (Lib.N2_3R.measurable_restrictField le_top).aemeasurable h3] with k hk
    refine ev_of_small hW ?_
    rw [lay_eq hW]
    refine small_mono ?_ (hk.2 1)
    rw [fullCarpet_succ]
    exact subset_union_left.trans subset_closure
  filter_upwards [h2, ae_counted_valid hQ] with x hx hv hp
  have h3 := small_of_ev hv (hx hp)
  rwa [lay_eq hv] at h3

end CriticalFK.P1091
