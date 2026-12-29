import CriticalFK.P456GoodB

/-! # P456. The excursions of a piece from those of the parts at one excursion -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped ENNReal NNReal Classical

namespace CriticalFK.P456
open P143 (shift back shift_val leftNeBot)

variable {s g t d u : ℝ≥0} {w x : SP} {e : E}

abbrev Z := ℝ × (ℝ × E)

/-- The bead of the excursion which ends at `d`: start, jump below the infimum, path. -/
def bd (x : SP) (d : ℝ≥0) : Z := ((gm d x : ℝ), exc d x)

lemma sh_ag (d : ℝ≥0) (x : SP) (u : ℝ≥0) : Ag u (x.val d) (sh d x) (shift d x) := fun r _ => by rw [shift_val, sh_val]; ring

lemma sh_mn (hd : d ∈ D x) (hu : 0 < u) : mn (d + u) x = mn u (sh d x) := by
  refine le_antisymm ((le_mn_iff hu).2 fun r hr => ?_) ((le_mn_iff (hu.trans_le le_add_self)).2 fun r hr => ?_)
  · rw [sh_val]; exact mn_le (add_lt_add_right hr d) x
  · rcases lt_or_ge r d with h | h
    · have h1 := mn_le hu (sh d x)
      rw [sh_val, add_zero] at h1
      exact h1.trans (hd.2.le.trans (mn_le h x))
    · have h1 := mn_le (tsub_lt_iff_left h |>.2 hr) (sh d x)
      rwa [sh_val, add_tsub_cancel_of_le h] at h1

lemma sh_D (hd : d ∈ D x) (hu : 0 < u) : d + u ∈ D x ↔ u ∈ D (sh d x) := by
  unfold D
  rw [mem_ofPred_eq, mem_ofPred_eq, sh_mn hd hu, sh_val]
  exact and_congr_left fun _ => ⟨fun _ => hu, fun _ => hu.trans_le le_add_self⟩

lemma sh_at (hd : d ∈ D x) (hu : d + u ∈ D x) (h0 : 0 < u) (h : At (d + u) x g) : d < g ∧ At u (shift d x) (g - d) := by
  have h1 : d < g := by
    refine lt_of_le_of_ne (D_start hd hu (lt_add_of_pos_right d h0) h) fun e => ?_
    have h2 := h.left
    rw [← h.val, ← e] at h2
    have h3 := mn_le_left hd.1 le_rfl x
    linarith [hd.2]
  have h2 := h.shift h1
  rw [add_tsub_cancel_left] at h2
  exact ⟨h1, h2⟩

lemma sh_bd (hd : d ∈ D x) (hu : d + u ∈ D x) (h0 : 0 < u) (h : At (d + u) x g) :
    bd x (d + u) = ((d : ℝ) + (bd (sh d x) u).1, (bd (sh d x) u).2) := by
  obtain ⟨h1, h2⟩ := sh_at hd hu h0 h
  have h3 := (sh_ag d x u).at h2
  have e1 : (gm (d + u) x : ℝ) = d + gm u (sh d x) := by
    rw [h.gm_eq, h3.gm_eq, NNReal.coe_sub h1.le]; ring
  have e2 : exc (d + u) x = exc u (sh d x) := by
    unfold exc
    rw [sh_mn hd h0, sh_val, h.pre_back h.back_at h1, add_tsub_cancel_left, ((sh_ag d x u).back).pre h2.back_at]
  exact Prod.ext e1 e2

/-- The times of the excursions. -/
lemma GE.D_split (h : GE e) (hd : d ∈ D e.2) : D e.2 = D (bef d e).2 ∪ ({d} ∪ (fun u => d + u) '' D (aft d e).2) := by
  have hA := h.at hd
  ext d'
  simp only [mem_union, mem_singleton_iff, mem_image]
  constructor
  · intro h'
    rcases lt_trichotomy d' d with hl | hl | hl
    · exact Or.inl (hA.D_pre.2 ⟨h', hl⟩)
    · exact Or.inr (Or.inl hl)
    · refine Or.inr (Or.inr ⟨d' - d, ?_, add_tsub_cancel_of_le hl.le⟩)
      exact (sh_D hd (tsub_pos_of_lt hl)).1 (by rwa [add_tsub_cancel_of_le hl.le])
  · rintro (h' | rfl | ⟨u, hu, rfl⟩)
    · exact (hA.D_pre.1 h').1
    · exact hd
    · exact (sh_D hd hu.1).2 hu

lemma GE.bd_bef (h : GE e) (hd : d ∈ D e.2) {d' : ℝ≥0} (h' : d' ∈ D (bef d e).2) : bd (bef d e).2 d' = bd e.2 d' := by
  have hA := h.at hd
  obtain ⟨h1, h2⟩ := hA.D_pre.1 h'
  have h3 := (hA.D_lt h1).1 h2
  have h4 := h.at h1
  refine Prod.ext ?_ (hA.parts h3 h4 h4.back_at).2.1
  change ((gm d' (pre d e.2).2 : ℝ≥0) : ℝ) = gm d' e.2
  rw [hA.pre_eq, (((cut_ag _ _ _).mono h3.le).at h4).gm_eq]

lemma GE.bd_aft (h : GE e) (hd : d ∈ D e.2) (hu : u ∈ D (aft d e).2) :
    bd e.2 (d + u) = ((d : ℝ) + (bd (aft d e).2 u).1, (bd (aft d e).2 u).2) := by
  have h1 := (sh_D hd hu.1).2 hu
  exact sh_bd hd h1 hu.1 (h.at h1)

/-- The end of an excursion from its start and its duration. -/
lemma GE.end_eq (h : GE e) (hd : d ∈ D e.2) : (bef d e).1.2 + (exc d e.2).2.1.2 = d := by
  have hA := h.at hd
  have e1 : (bef d e).1.2 = gm d e.2 := rfl
  have e2 : (exc d e.2).2.1.2 = d - gm d e.2 := by
    change ((gm d (back d e.2) : ℝ≥0) : ℝ) = _
    rw [hA.back_at.gm_eq, NNReal.coe_sub hA.lt.le]
  rw [e1, e2]; ring

lemma GE.exc_T (h : GE e) (hd : d ∈ D e.2) : (exc d e.2).2.1.2 = d - gm d e.2 := by
  have := h.end_eq hd
  have e1 : (bef d e).1.2 = gm d e.2 := rfl
  linarith

/-- Sums over all excursions. -/
theorem GE.sum_split (h : GE e) (hd : d ∈ D e.2) (F : Z → ℝ≥0∞) : ∑' d' : D e.2, F (bd e.2 d') =
    ∑' d' : D (bef d e).2, F (bd (bef d e).2 d') + (F (bd e.2 d) + ∑' u : D (aft d e).2, F ((d : ℝ) + (bd (aft d e).2 u).1, (bd (aft d e).2 u).2)) := by
  have hA := h.at hd
  have d1 : Disjoint (D (bef d e).2) ({d} ∪ (fun u => d + u) '' D (aft d e).2) := by
    refine Set.disjoint_left.2 fun d' h1 h2 => ?_
    have h3 := (hA.D_pre.1 h1).2
    rcases h2 with h2 | ⟨u, -, rfl⟩
    · exact h3.ne h2
    · exact absurd h3 (not_lt.2 le_self_add)
  have d2 : Disjoint {d} ((fun u => d + u) '' D (aft d e).2) := by
    refine disjoint_singleton_left.2 ?_
    rintro ⟨u, hu, h2⟩
    exact hu.1.ne' (by simpa using h2)
  have hi : InjOn (fun u => d + u) (D (aft d e).2) := fun a _ b _ hab => add_left_cancel hab
  rw [tsum_subtype (D e.2) fun d' => F (bd e.2 d'), h.D_split hd, indicator_union_of_disjoint d1, ENNReal.tsum_add,
    indicator_union_of_disjoint d2, ENNReal.tsum_add, ← tsum_subtype (D (bef d e).2) fun d' => F (bd e.2 d'),
    ← tsum_subtype ({d} : Set ℝ≥0) fun d' => F (bd e.2 d'), ← tsum_subtype ((fun u => d + u) '' D (aft d e).2) fun d' => F (bd e.2 d'),
    tsum_image (fun d' => F (bd e.2 d')) hi]
  congr 1
  · exact tsum_congr fun d' => by rw [h.bd_bef hd d'.2]
  · congr 1
    · exact tsum_singleton d fun d' => F (bd e.2 d')
    · exact tsum_congr fun u => by rw [h.bd_aft hd u.2]

/-- The set of the beads. -/
theorem GE.mem_split (h : GE e) (hd : d ∈ D e.2) (z : Z) : (∃ d' ∈ D e.2, z = bd e.2 d') ↔
    (∃ d' ∈ D (bef d e).2, z = bd (bef d e).2 d') ∨ z = bd e.2 d ∨ ∃ u ∈ D (aft d e).2, z = ((d : ℝ) + (bd (aft d e).2 u).1, (bd (aft d e).2 u).2) := by
  constructor
  · rintro ⟨d', h', rfl⟩
    rw [h.D_split hd] at h'
    rcases h' with h' | rfl | ⟨u, hu, rfl⟩
    · exact Or.inl ⟨d', h', (h.bd_bef hd h').symm⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨u, hu, h.bd_aft hd hu⟩)
  · rintro (⟨d', h', rfl⟩ | rfl | ⟨u, hu, rfl⟩)
    · exact ⟨d', by rw [h.D_split hd]; exact Or.inl h', h.bd_bef hd h'⟩
    · exact ⟨d, hd, rfl⟩
    · exact ⟨d + u, by rw [h.D_split hd]; exact Or.inr (Or.inr ⟨u, hu, rfl⟩), (h.bd_aft hd hu).symm⟩

/-! ## Exponential functions of the heights -/

/-- `∑_d e^{-α x(d)} (1 - e^{-α l_d}) = 1 - e^{-α a}`. -/
theorem GE.telescope (h : GE e) {α : ℝ} (hα : 0 < α) :
    ∑' d : D e.2, ENNReal.ofReal (Real.exp (-α * e.2.val d) - Real.exp (-α * mn d e.2)) = ENNReal.ofReal (1 - Real.exp (-α * e.1.1)) := by
  have hc := D_countable h.ad
  have : Countable (D e.2) := hc
  set U := ⋃ d : D e.2, Ioo (e.2.val d) (mn d e.2) with hU
  have hdis : Pairwise (Function.onFun Disjoint fun d : D e.2 => Ioo (e.2.val d) (mn d e.2)) := by
    intro d d' hne
    refine Set.disjoint_left.2 fun h h1 h2 => ?_
    rcases lt_or_gt_of_ne (Subtype.coe_injective.ne hne) with hl | hl
    · linarith [h1.1, h2.2, D_order d.2 d'.2 hl]
    · linarith [h2.1, h1.2, D_order d'.2 d.2 hl]
  have hsub : U ⊆ Ioo 0 e.1.1 := iUnion_subset fun d => Ioo_subset_Ioo (h.nonneg d) ((mn_le d.2.1 _).trans_eq h.a0)
  have hvol : volume U = volume (Ioo 0 e.1.1) := by
    rw [measure_iUnion hdis fun _ => measurableSet_Ioo, Real.volume_Ioo, sub_zero, ← h.sum_l]
    exact tsum_congr fun d => Real.volume_Ioo
  have hae : U =ᵐ[volume] Ioo 0 e.1.1 := ae_eq_of_subset_of_measure_ge hsub hvol.ge
    (MeasurableSet.iUnion fun _ => measurableSet_Ioo).nullMeasurableSet (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hint : ∀ {p q : ℝ}, p ≤ q → ∫⁻ h in Ioo p q, ENNReal.ofReal (α * Real.exp (-α * h)) =
      ENNReal.ofReal (Real.exp (-α * p) - Real.exp (-α * q)) := by
    intro p q hpq
    have hd : ∀ y ∈ uIcc p q, HasDerivAt (fun y => -Real.exp (-α * y)) (α * Real.exp (-α * y)) y := fun y _ => by
      have := ((hasDerivAt_id y).const_mul (-α)).exp.neg
      simp only [id, mul_one] at this
      convert! this using 1; ring
    have hi : IntervalIntegrable (fun y => α * Real.exp (-α * y)) volume p q := (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpq).1 hi)
      (.of_forall fun y => by positivity), ← intervalIntegral.integral_of_le hpq, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    congr 1; ring
  calc _ = ∑' d : D e.2, ∫⁻ h in Ioo (e.2.val d) (mn d e.2), ENNReal.ofReal (α * Real.exp (-α * h)) := tsum_congr fun d => (hint d.2.2.le).symm
    _ = ∫⁻ h in U, ENNReal.ofReal (α * Real.exp (-α * h)) := (lintegral_iUnion (fun _ => measurableSet_Ioo) hdis _).symm
    _ = ∫⁻ h in Ioo 0 e.1.1, ENNReal.ofReal (α * Real.exp (-α * h)) := setLIntegral_congr hae
    _ = _ := by rw [hint h.pa.le]; simp

end CriticalFK.P456
