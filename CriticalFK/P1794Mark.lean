import CriticalFK.P1794Law

/-! P1794: a neutral mark with a nonzero coefficient, at ONE size: on a sample with thin levels the relation holds for a small part of the marks only. -/
noncomputable section
open Set MeasureTheory Filter Topology CriticalFK.F07
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1794
open I01 P1335

variable {h : ℕ} {n : Fin (mosaicSchema (mosaicRequests h)).chunks → ℕ × MosaicRequest}
  {γ : IntVec (mosaicSchema (mosaicRequests h)).chunks}

/-- One coordinate (as `P1335.mark_section`, at one size). -/
theorem mark_section_le (hn : Chunks h n) {k : ℕ} (hk : coef n γ k ≠ 0) (κ : ℤ) {a₀} {lo hi : ℚ}
    (hat : MosaicTime.mark lo hi k = (cuts (n a₀).2).1 ∨ MosaicTime.mark lo hi k = (cuts (n a₀).2).2)
    (hmem : MosaicTime.mark lo hi k ∈ (n a₀).2.times) (hlo : 0 ≤ (lo:ℝ)) (hlt : (lo:ℝ) < hi) {x : PalmSample} {P ε η : ℝ} (hP : 0 < P) (hη : 0 < η)
    (hsize : ∀ k', Rings x P (n a₀).2 k' → η * P ≤ ringSize x P (n a₀).2 k') (ht : Thin (ε * P) x) (u : Seeds) (l : List ℕ) :
    volume {s : ℝ | s ∈ Ico (0:ℝ) 1 ∧ Holds n γ κ x P (Function.update u (4, [], k) s, l)} ≤ ENNReal.ofReal (ε / (η * (hi - lo))) := by
  rcases Set.eq_empty_or_nonempty {s : ℝ | s ∈ Ico (0:ℝ) 1 ∧ Holds n γ κ x P (Function.update u (4, [], k) s, l)} with h1 | ⟨s₀, -, hs₀⟩
  · rw [h1, measure_empty]; exact zero_le
  set r₀ := (n a₀).2 with hr₀
  set k₀ := l[(n a₀).1]?.getD 0 with hk₀
  have hslice : ∀ {s}, Holds n γ κ x P (Function.update u (4, [], k) s, l) →
      Slice x P (mosaicRequests h) (Function.update u (4, [], k) s, l) (n a₀).1 r₀ := fun H =>
    slice_of (hn.chunk a₀) ((P865.fine_of H.1).valid _ _ (hn.get a₀))
  have hrings : Rings x P r₀ k₀ := rings_of (hn.chunk a₀) ((P865.fine_of hs₀.1).valid _ _ (hn.get a₀))
  have hs1 := hsize k₀ hrings
  have hpos : (0:ℝ) < ringSize x P r₀ k₀ := lt_of_lt_of_le (by positivity) hs1
  have hw := sub_pos.2 hlt
  let rest : ℤ := ∑ a, γ a * ((if markOf (cuts (n a).2).2 = some k then 0 else reading x P (u, l) (n a).1 (n a).2 (cuts (n a).2).2) -
      (if markOf (cuts (n a).2).1 = some k then 0 else reading x P (u, l) (n a).1 (n a).2 (cuts (n a).2).1))
  refine (measure_mono ?_).trans ((level_small (n := ringSize x P r₀ k₀) (D := disc x P r₀ k₀) (c := (-κ - rest) / coef n γ k)
    hlo hlt (by exact_mod_cast hpos)).trans (ENNReal.ofReal_le_ofReal ?_))
  · rintro s ⟨hs, H⟩
    refine ⟨hs, ?_⟩
    set m : MosaicMarks := (Function.update u (4, [], k) s, l) with hm
    have hsep : MarksSeparate (mosaicRequests h) m := H.1.1.2.2
    have ecut : cutAt x P m r₀ k₀ (.mark lo hi k) = ⌊(ringSize x P r₀ k₀ : ℝ) * ((lo:ℝ) + ((hi:ℝ) - lo) * s)⌋₊ := by
      simp [cutAt, mosaicTime, hm]
    have hle : cutAt x P m r₀ k₀ (.mark lo hi k) ≤ ringSize x P r₀ k₀ := by
      have S := hslice H
      rcases hat with e | e <;> rw [e]
      · exact S.lt.le.trans S.le
      · exact S.le
    have hread : ∀ a t, (t = (cuts (n a).2).1 ∨ t = (cuts (n a).2).2) → markOf t = some k →
        reading x P m (n a).1 (n a).2 t = reading x P m (n a₀).1 r₀ (.mark lo hi k) := by
      intro a t h1 h2
      obtain ⟨lo', hi', rfl, h3⟩ := mem_times h1 h2
      exact mark_reading hsep (hn.get a) (hn.get a₀) (hn.chunk a) (hn.chunk a₀) h3 hmem _ _
    have hsum := H.2
    unfold comb at hsum
    rw [sum_one (T := fun a => (cuts (n a).2).1) (U := fun a => (cuts (n a).2).2)
      (W := fun a t => reading x P m (n a).1 (n a).2 t) k _
      (fun a h1 => hread a _ (.inl rfl) h1) (fun a h1 => hread a _ (.inr rfl) h1)] at hsum
    have hrest : (∑ a, γ a * ((if markOf (cuts (n a).2).2 = some k then 0 else reading x P m (n a).1 (n a).2 (cuts (n a).2).2) -
        (if markOf (cuts (n a).2).1 = some k then 0 else reading x P m (n a).1 (n a).2 (cuts (n a).2).1))) = rest := by
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 2
      · split_ifs with h1
        · rfl
        · exact reading_unread _ _ _ _ _ _ _ _ _ h1
      · split_ifs with h1
        · rfl
        · exact reading_unread _ _ _ _ _ _ _ _ _ h1
    rw [hrest] at hsum
    rw [ecut] at hle
    refine ⟨hle, ?_⟩
    have e1 : reading x P m (n a₀).1 r₀ (.mark lo hi k) =
        disc x P r₀ k₀ ⌊(ringSize x P r₀ k₀ : ℝ) * ((lo:ℝ) + ((hi:ℝ) - lo) * s)⌋₊ := by
      rw [← ecut]; rfl
    rw [e1] at hsum
    refine Int.eq_ediv_of_mul_eq_right hk ?_
    change coef n γ k * _ + rest + κ = 0 at hsum
    linarith
  · have h2 := (hrings.thin ht ((-κ - rest) / coef n γ k)).le
    have h0 : (0:ℝ) ≤ (((Finset.range (ringSize x P r₀ k₀ + 1)).filter fun o => disc x P r₀ k₀ o = (-κ - rest) / coef n γ k).card : ℝ) := Nat.cast_nonneg _
    set C : ℝ := (((Finset.range (ringSize x P r₀ k₀ + 1)).filter fun o => disc x P r₀ k₀ o = (-κ - rest) / coef n γ k).card : ℝ)
    have hε : 0 ≤ ε := nonneg_of_mul_nonneg_left (h0.trans h2) hP
    rw [mul_one_div, div_le_div_iff₀ (mul_pos hpos hw) (mul_pos hη hw)]
    calc C * (η * (hi - lo)) ≤ ε * P * (η * (hi - lo)) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = ε * (η * P) * (hi - lo) := by ring
      _ ≤ ε * (ringSize x P r₀ k₀ : ℝ) * (hi - lo) := by gcongr
      _ = _ := by ring

theorem holds_measurable (κ : ℤ) (P : ℝ) : Measurable fun z : PalmSample × MosaicMarks => Holds n γ κ z.1 P z.2 :=
  (P1115.admissible_measurable P h).and
    (measurableSet_setOfPred.1 (((comb_measurable (n := n) (γ := γ) P).add_const κ) (measurableSet_singleton 0)))

/-- All marks with ranks in a finite set. -/
theorem marks_le {κ : ℤ} {x : PalmSample} {P : ℝ} {k : ℕ} {F : Set (List ℕ)} {δ : ℝ≥0∞}
    (H : ∀ (u : Seeds) (l : List ℕ), volume {s : ℝ | s ∈ Ico (0:ℝ) 1 ∧ Holds n γ κ x P (Function.update u (4, [], k) s, l)} ≤ δ) :
    mosaicMarkLaw {m | m.2 ∈ F ∧ Holds n γ κ x P m} ≤ δ * Measure.count F := by
  have := P551.seeds_probability
  have mS : MeasurableSet {m : MosaicMarks | Holds n γ κ x P m} :=
    measurableSet_setOfPred.2 ((holds_measurable κ P).comp measurable_prodMk_left)
  have mF : MeasurableSet F := .of_discrete
  have mA : MeasurableSet {m : MosaicMarks | m.2 ∈ F ∧ Holds n γ κ x P m} := (measurable_snd mF).inter mS
  unfold mosaicMarkLaw
  rw [Measure.prod_apply_symm mA]
  calc ∫⁻ l, seedsLaw ((fun u => (u,l)) ⁻¹' {m : MosaicMarks | m.2 ∈ F ∧ Holds n γ κ x P m}) ∂Measure.count
      ≤ ∫⁻ l, F.indicator (fun _ => δ) l ∂Measure.count := by
        refine lintegral_mono fun l => ?_
        by_cases hl : l ∈ F
        · rw [indicator_of_mem hl]
          refine (measure_mono fun u hu => hu.2).trans (section_le (4, [], k) (A := {u | Holds n γ κ x P (u,l)}) ?_ fun u => H u l)
          exact measurable_prodMk_right mS
        · rw [indicator_of_notMem hl]
          exact (measure_mono_null (t := ∅) (fun u hu => (hl hu.1).elim) measure_empty).le
    _ = δ * Measure.count F := lintegral_indicator_const mF δ

end CriticalFK.P1794
#print axioms CriticalFK.P1794.mark_section_le
#print axioms CriticalFK.P1794.marks_le
