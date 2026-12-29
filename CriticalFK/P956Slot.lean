import CriticalFK.P842Construction

/-! P956: a uniform number whose slot is drawn again inside a fixed set of slots stays uniform. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P956
open I01 P842

theorem map_cell {p : ℕ} (hp : 0 < p) (i : ℕ) :
    seedLaw.map (fun x : ℝ => ((i : ℝ) + x) / p) =
      (p : ℝ≥0∞) • volume.restrict (Ico ((i : ℝ) / p) (((i : ℝ) + 1) / p)) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hf : Measurable (fun x : ℝ => ((i : ℝ) + x) / p) := by fun_prop
  have hs : (fun x : ℝ => ((i : ℝ) + x) / p) ⁻¹' Ico ((i : ℝ) / p) (((i : ℝ) + 1) / p) = Ico 0 1 := by
    ext x
    simp only [mem_preimage, mem_Ico, div_le_div_iff_of_pos_right hp', div_lt_div_iff_of_pos_right hp']
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hv : (volume : Measure ℝ).map (fun x : ℝ => ((i : ℝ) + x) / p) = (p : ℝ≥0∞) • volume := by
    have h1 : (fun x : ℝ => ((i : ℝ) + x) / p) = (fun y => (p : ℝ)⁻¹ * y) ∘ (fun x => (i : ℝ) + x) := by
      funext x; simp only [Function.comp]; field_simp
    rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), map_add_left_eq_self,
      Real.map_volume_mul_left (inv_ne_zero hp'.ne')]
    simp
  rw [seedLaw, ← hs, ← Measure.restrict_map hf measurableSet_Ico, hv, Measure.restrict_smul]

theorem cells_union {p : ℕ} (hp : 0 < p) :
    (⋃ i ∈ Finset.range p, Ico ((i : ℝ) / p) (((i : ℝ) + 1) / p)) = Ico (0 : ℝ) 1 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  ext x
  simp only [mem_iUnion, Finset.mem_range, mem_Ico, exists_prop, div_le_iff₀ hp', lt_div_iff₀ hp']
  constructor
  · rintro ⟨i, hi, h1, h2⟩
    have h3 : (i : ℝ) + 1 ≤ p := by exact_mod_cast hi
    have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    constructor <;> nlinarith
  · rintro ⟨h0, h1⟩
    have hx : 0 ≤ x * p := by positivity
    refine ⟨⌊x * p⌋₊, ?_, Nat.floor_le hx, Nat.lt_floor_add_one _⟩
    rw [Nat.floor_lt hx]
    nlinarith

theorem seed_cells {p : ℕ} (hp : 0 < p) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ r, g r ∂seedLaw =
      ∑ i ∈ Finset.range p, (p : ℝ≥0∞)⁻¹ * ∫⁻ x, g (((i : ℝ) + x) / p) ∂seedLaw := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hd : Set.PairwiseDisjoint (Finset.range p : Set ℕ)
      (fun i : ℕ => Ico ((i : ℝ) / p) (((i : ℝ) + 1) / p)) := by
    intro i _ j _ hij
    refine Set.disjoint_left.2 fun x hx hy => hij ?_
    simp only [mem_Ico, div_le_iff₀ hp', lt_div_iff₀ hp'] at hx hy
    have h1 : (i : ℝ) < j + 1 := by linarith
    have h2 : (j : ℝ) < i + 1 := by linarith
    norm_cast at h1 h2
    omega
  conv_lhs => rw [seedLaw, ← cells_union hp]
  rw [lintegral_biUnion_finset hd (fun _ _ => measurableSet_Ico)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← lintegral_map (f := g) hg (by fun_prop : Measurable fun x : ℝ => ((i : ℝ) + x) / p),
    map_cell hp, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast hp.ne') (by simp), one_mul]

theorem slot_eq {p : ℕ} (hp : 0 < p) (r : ℝ) : slot p r = ⌊r * p⌋₊ % p := by
  simp [slot, cyclicSlot, hp]

theorem slot_lt {p : ℕ} (hp : 0 < p) (r : ℝ) : slot p r < p := by
  rw [slot_eq hp]; exact Nat.mod_lt _ hp

theorem slot_measurable (p : ℕ) : Measurable (slot p) := by
  by_cases hp : 0 < p
  · have : slot p = fun r : ℝ => ⌊r * p⌋₊ % p := funext (slot_eq hp)
    rw [this]
    exact (measurable_of_countable (fun n : ℕ => n % p)).comp
      (Nat.measurable_floor.comp (by fun_prop))
  · have : slot p = fun _ => 0 := by funext r; simp [slot, cyclicSlot, hp]
    rw [this]; exact measurable_const

theorem slot_cell {p : ℕ} {i : ℕ} (hi : i < p) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    slot p (((i : ℝ) + x) / p) = i := by
  have hp : 0 < p := by omega
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [slot_eq hp, div_mul_cancel₀ _ hp', add_comm, Nat.floor_add_natCast hx.1,
    Nat.floor_eq_zero.2 hx.2, zero_add, Nat.mod_eq_of_lt hi]

theorem fract_cell {p : ℕ} {i : ℕ} (hi : i < p) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    Int.fract (((i : ℝ) + x) / p * p) = x := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  rw [div_mul_cancel₀ _ hp', add_comm, Int.fract_add_natCast, Int.fract_eq_self.2 hx]

theorem ae_seed : ∀ᵐ x ∂seedLaw, x ∈ Ico (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ico

/-- The uniform law on a finite set of slots. -/
def uniformOn (E : Finset ℕ) : Measure ℕ :=
  ∑ e ∈ E, (E.card : ℝ≥0∞)⁻¹ • Measure.dirac e

theorem uniformOn_prob {E : Finset ℕ} (hE : E.Nonempty) : IsProbabilityMeasure (uniformOn E) := by
  constructor
  simp only [uniformOn, Measure.finsetSum_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
    mul_one, Finset.sum_const, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast hE.card_pos.ne') (by simp)

theorem uniformOn_lintegral (E : Finset ℕ) (f : ℕ → ℝ≥0∞) :
    ∫⁻ e, f e ∂uniformOn E = ∑ e ∈ E, (E.card : ℝ≥0∞)⁻¹ * f e := by
  simp [uniformOn, lintegral_finsetSum_measure]

def redraw (p : ℕ) (E : Finset ℕ) (q : ℕ × ℝ) : ℝ :=
  if slot p q.2 ∈ E then ((q.1 : ℝ) + Int.fract (q.2 * p)) / p else q.2

theorem redraw_measurable (p : ℕ) (E : Finset ℕ) : Measurable (redraw p E) := by
  unfold redraw
  refine Measurable.ite ?_ ?_ measurable_snd
  · exact ((slot_measurable p).comp measurable_snd) (.of_discrete (s := {n | n ∈ E}))
  · exact (((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp measurable_fst).add
      (measurable_fract.comp (measurable_snd.mul_const _))).div_const _

theorem redraw_law {p : ℕ} (hp : 0 < p) {E : Finset ℕ} (hE : E.Nonempty)
    (hEp : ∀ e ∈ E, e < p) :
    ((uniformOn E).prod seedLaw).map (redraw p E) = seedLaw := by
  have := uniformOn_prob hE
  have : IsProbabilityMeasure seedLaw := P657.seed_probability
  have hcard : (E.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hE.card_pos.ne'
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_map hg (redraw_measurable p E),
    lintegral_prod_symm (fun q => g (redraw p E q)) (hg.comp (redraw_measurable p E)).aemeasurable]
  have hm : Measurable fun r => ∫⁻ e, g (redraw p E (e, r)) ∂uniformOn E := by
    simp_rw [uniformOn_lintegral]
    exact Finset.measurable_sum _ fun e _ =>
      ((hg.comp (redraw_measurable p E)).comp (measurable_const.prodMk measurable_id)).const_mul _
  let G : ℕ → ℝ≥0∞ := fun i => ∫⁻ x, g (((i : ℝ) + x) / p) ∂seedLaw
  have hgm : ∀ i : ℕ, Measurable fun x : ℝ => g (((i : ℝ) + x) / p) := fun i =>
    hg.comp (by fun_prop)
  have hi : ∀ i ∈ Finset.range p,
      ∫⁻ x, ∫⁻ e, g (redraw p E (e, ((i : ℝ) + x) / p)) ∂uniformOn E ∂seedLaw =
        if i ∈ E then ∑ e ∈ E, (E.card : ℝ≥0∞)⁻¹ * G e else G i := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    by_cases hiE : i ∈ E
    · rw [ite_eq_left hiE]
      calc _ = ∫⁻ x, ∑ e ∈ E, (E.card : ℝ≥0∞)⁻¹ * g (((e : ℝ) + x) / p) ∂seedLaw := by
            refine lintegral_congr_ae (ae_seed.mono fun x hx => ?_)
            simp only [uniformOn_lintegral, redraw, slot_cell hi' hx, fract_cell hi' hx,
              ite_eq_left hiE]
        _ = _ := by
            rw [lintegral_finsetSum _ fun e _ => (hgm e).const_mul _]
            exact Finset.sum_congr rfl fun e _ => lintegral_const_mul _ (hgm e)
    · rw [ite_eq_right hiE]
      refine lintegral_congr_ae (ae_seed.mono fun x hx => ?_)
      simp only [redraw, slot_cell hi' hx, ite_eq_right hiE, lintegral_const, measure_univ, mul_one]
  have hsub : (Finset.range p).filter (· ∈ E) = E := by
    ext e; simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨fun h => h.2, fun h => ⟨hEp e h, h⟩⟩
  have he : ∑ i ∈ Finset.range p, (if i ∈ E then ∑ e ∈ E, (E.card : ℝ≥0∞)⁻¹ * G e else G i) =
      ∑ i ∈ Finset.range p, G i := by
    rw [Finset.sum_ite, hsub, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← mul_assoc,
      ENNReal.mul_inv_cancel hcard (by simp), one_mul]
    conv_rhs => rw [← Finset.sum_filter_add_sum_filter_not _ (· ∈ E), hsub]
  rw [seed_cells hp _ hm, seed_cells hp _ hg, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_congr rfl hi, he]

end CriticalFK.P956

#print axioms CriticalFK.P956.redraw_law
