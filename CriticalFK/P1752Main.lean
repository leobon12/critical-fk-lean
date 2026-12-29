import CriticalFK.P1752Near

/-! P1752: the mark cells of the usual keys near a point where no form vanishes. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1752
open I01 P1299 P1402

variable {c : FiniteChartCode}

/-- Number of the proper realized pairs of the usual keys, near almost every scale. -/
def CountStable : Prop := OnScales fun c bound P =>
  ∃ (ok : ℕ → RawChartKey c → Prop) (N : ChartScales → ℕ) (U : Set ChartScales), Usual c P ok ∧
    Full c P U ∧ ContinuousOn N U ∧
    ∀ s ∈ U, ∀ K > 0, ∃ V, IsOpen V ∧ s ∈ V ∧ ∀ᶠ j in atTop, ∀ k, KeyFine c (P j) k ∧ ok j k →
      (keyPair c (P j) k).1 ∈ V → keyPair c (P j) k ∈ tube (chunkScale c) K →
      (proper c bound (P j) k).ncard = N s

/-- Scaled length of the axis which a mark cuts. -/
def axisLen (κ : Mark c) (s : ChartScales) : ℝ :=
  if isCut (endA κ) = true then ∑ j ∈ ring κ, oS c s j else 1

def density (c : FiniteChartCode) (s : ChartScales) : ℝ :=
  ∏ κ : Mark c, 1 / (axisLen κ s * ((high κ:ℝ) - low κ))

theorem type_bound {bound : ℕ} {P : ℝ} (hP : 1 < P) {k : RawChartKey c} {z : List ℕ × (Mark c → Spot)}
    (hz : z ∈ types c bound P k) (κ : Mark c) :
    spotLen P (z.2 κ) * low κ < (z.2 κ).1 + 1 ∧ (0 < spotLen P (z.2 κ) → ((z.2 κ).1:ℝ) < spotLen P (z.2 κ) * high κ) := by
  obtain ⟨x, u, hx, -, -, h⟩ := type_map hz
  have h0 : u (4,[],κ.1) ∈ side P (low κ) (high κ) (z.2 κ) := h ▸ self_box hP hx κ
  obtain ⟨-, ⟨a1, a2⟩, -⟩ := h0
  obtain ⟨hI, -, -⟩ := spot_floor hx (use_spec κ).1 (use_spec κ).2
  have h1 : (low κ:ℝ) < low κ + ((high κ:ℝ)-low κ) * u (4,[],κ.1) := hI.2.2.1
  have h2 : low κ + ((high κ:ℝ)-low κ) * u (4,[],κ.1) < high κ := hI.2.2.2
  exact ⟨(mul_le_mul_of_nonneg_left h1.le (spotLen_nonneg hP _)).trans_lt a2,
    fun h => a1.trans_lt (mul_lt_mul_of_pos_left h2 h)⟩

/-- One edge of a window: a form of size above 1 keeps the cut away from the edge. -/
theorem off_edge {n L lo hi : ℝ} (h1 : L * lo < n + 1) (h2 : n < L * hi) (h3 : 1 ≤ |n - L * lo|)
    (h4 : 1 ≤ |n - L * hi|) : L * lo ≤ n ∧ n + 1 ≤ L * hi := by
  constructor
  · rcases le_abs'.1 h3 with h | h <;> linarith
  · rcases le_abs'.1 h4 with h | h <;> linarith

/-- EXACT VALUE for one key whose forms are large. -/
theorem key_value {bound : ℕ} {P : ℝ} (hP : 1 < P) {k : RawChartKey c}
    (hf : ∀ i : Form c, form i (keyScales c P k) ≠ 0 ∧ 1 ≤ |form i (keyScales c P k)| * P ∧
      1 + ((reqs c).length:ℝ) ≤ |form i (keyScales c P k)| * F05.peelingTime P) :
    mosaicMarkLaw.real (P1300.markCell P1300.At.now c bound P k) * P1300.markUnit c P =
      |((proper c bound P k).ncard:ℝ) * density c (keyScales c P k)| := by
  have hP0 : 0 < P := by linarith
  have hT := P1302.peelingTime_pos hP
  rcases (proper c bound P k).eq_empty_or_nonempty with h0 | ⟨z₀, hz₀⟩
  · rw [measureReal_def, cell_proper hP, h0]; simp
  have hread := fun z (hz : z ∈ proper c bound P k) κ => spot_read hz.1 κ
  obtain ⟨x₀, u₀, hx₀, hB₀, hk, -⟩ := type_map hz₀.1
  have ho : ∀ κ : Mark c, ∀ j ∈ ring κ, oS c (keyScales c P k) j * P = outerOf c k j := fun κ j hj => by
    obtain ⟨b, hb, hb'⟩ := ring_cut hj
    rw [← hk, oS_key hb hb']; field_simp
  have hd : ∀ j ∈ sweepSet c, dS c (keyScales c P k) j * F05.peelingTime P = durOf c k j := fun j hj => by
    rw [dS_key hj]; field_simp
  have hcast : ∀ κ (J : Finset ℕ), J ⊆ ring κ →
      ((∑ j ∈ J, outerOf c k j : ℕ) : ℝ) = (∑ j ∈ J, oS c (keyScales c P k) j) * P := fun κ J hJ => by
    push_cast; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j hj => (ho κ j (hJ hj)).symm
  have hw : ∀ κ : Mark c, P1302.cutWeight P (endA κ) = if isCut (endA κ) = true then P else F05.peelingTime P := by
    intro κ
    have h := (end_time hx₀ hB₀.2.1 κ).1
    generalize endA κ = a at h ⊢
    cases a with
    | sweep n t u =>
      simp only [timeAt, ite_true, Option.some.injEq] at h; subst h; rfl
    | chunk n ε t u =>
      simp only [timeAt, ite_true, Option.some.injEq] at h; subst h; rfl
    | central t u =>
      simp only [timeAt, ite_true, Option.some.injEq] at h; subst h; rfl
    | _ => simp [timeAt] at h
  have hlen : ∀ κ : Mark c, 0 < axisLen κ (keyScales c P k) ∧
      spotLen P (0, axisOf c k κ) = P1302.cutWeight P (endA κ) * axisLen κ (keyScales c P k) := by
    intro κ
    by_cases hc : isCut (endA κ) = true
    · have hne : (ring κ).Nonempty := by
        rcases (hread z₀ hz₀ κ).2 with ⟨-, J, hJ, h, -⟩ | ⟨h, -⟩
        · exact h.mono hJ
        · rw [hc] at h; cases h
      have h1 := (hf (κ, ⟨∅, by simp⟩, .whole)).1
      simp only [form, ite_eq_left hne] at h1
      have h2 := hcast κ (ring κ) subset_rfl
      have h3 : 0 ≤ ∑ j ∈ ring κ, oS c (keyScales c P k) j := by
        have h4 : (0:ℝ) ≤ ((∑ j ∈ ring κ, outerOf c k j : ℕ) : ℝ) := Nat.cast_nonneg _
        rw [h2] at h4
        exact nonneg_of_mul_nonneg_left h4 hP0
      simp only [axisLen, axisOf, hw, ite_eq_left hc]
      refine ⟨lt_of_le_of_ne h3 h1.symm, ?_⟩
      change ((∑ j ∈ ring κ, outerOf c k j : ℕ) : ℝ) = _
      rw [h2, mul_comm]
    · simp only [axisLen, axisOf, hw, ite_eq_right hc]
      exact ⟨one_pos, (mul_one _).symm⟩
  have hedge : ∀ z ∈ proper c bound P k, ∀ κ, 0 < spotLen P (z.2 κ) ∧ spotLen P (z.2 κ) * low κ ≤ (z.2 κ).1 ∧
      ((z.2 κ).1:ℝ) + 1 ≤ spotLen P (z.2 κ) * high κ := by
    intro z hz κ
    obtain ⟨hax, hpl⟩ := hread z hz κ
    have hL : spotLen P (z.2 κ) = spotLen P (0, axisOf c k κ) := by unfold spotLen; rw [hax]
    have hpos : 0 < spotLen P (z.2 κ) := by
      rw [hL, (hlen κ).2]
      exact mul_pos (P1302.cutWeight_pos hP _) (hlen κ).1
    obtain ⟨b1, b2⟩ := type_bound hP hz.1 κ
    refine ⟨hpos, ?_⟩
    rcases hpl with ⟨hc, J, hJ, hJ0, hn⟩ | ⟨hc, J, hJ, hJ0, g, hg, hn⟩
    · have hJr : J ≠ ring κ := by
        rintro rfl
        have h := hz.2 κ _ (hax.trans (ite_eq_left hc))
        rw [hn] at h
        exact lt_irrefl _ h
      have hR : InRing κ J := ⟨hJ, hJ0, hJr⟩
      have hmem : J ∈ (Finset.range (reqs c).length).powerset :=
        Finset.mem_powerset.2 (hJ.trans (Finset.filter_subset _ _))
      have hLr : spotLen P (z.2 κ) = (∑ j ∈ ring κ, oS c (keyScales c P k) j) * P := by
        rw [hL, ← hcast κ _ subset_rfl]; unfold spotLen; rw [axisOf, ite_eq_left hc]
      have hform : ∀ q : ℝ, ((z.2 κ).1:ℝ) - spotLen P (z.2 κ) * q = cutForm κ J q (keyScales c P k) * P := by
        intro q
        have e : cutForm κ J q (keyScales c P k) =
            ∑ j ∈ J, oS c (keyScales c P k) j - q * ∑ j ∈ ring κ, oS c (keyScales c P k) j := by
          simp only [cutForm, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, ite_mul, one_mul, zero_mul]
          rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hJ]
        rw [hn, hcast κ J hJ, hLr, e]; ring
      refine off_edge b1 (b2 hpos) ?_ ?_
      · have h := (hf (κ, ⟨J, hmem⟩, .cutLow)).2.1
        simp only [form, ite_eq_left hR] at h
        rwa [hform, abs_mul, abs_of_pos hP0]
      · have h := (hf (κ, ⟨J, hmem⟩, .cutHigh)).2.1
        simp only [form, ite_eq_left hR] at h
        rwa [hform, abs_mul, abs_of_pos hP0]
    · have hR : InClock c J := ⟨hJ, hJ0⟩
      have hmem : J ∈ (Finset.range (reqs c).length).powerset :=
        Finset.mem_powerset.2 (hJ.trans (Finset.filter_subset _ _))
      have hc' : ¬ isCut (endA κ) = true := by rw [hc]; simp
      have hLT : spotLen P (z.2 κ) = F05.peelingTime P := by
        rw [hL]; unfold spotLen; rw [axisOf, ite_eq_right hc']
      have hg' : (g:ℝ) ≤ (reqs c).length := by exact_mod_cast hg
      have hform : ∀ q : ℝ, ((z.2 κ).1:ℝ) - spotLen P (z.2 κ) * q =
          (∑ j ∈ J, dS c (keyScales c P k) j - q) * F05.peelingTime P + g := by
        intro q
        rw [hn, hLT, sub_mul, Finset.sum_mul, Finset.sum_congr rfl fun j hj => hd j (hJ hj)]
        push_cast; ring
      have hbig : ∀ q : ℝ, 1 + ((reqs c).length:ℝ) ≤
          |∑ j ∈ J, dS c (keyScales c P k) j - q| * F05.peelingTime P →
          1 ≤ |((z.2 κ).1:ℝ) - spotLen P (z.2 κ) * q| := by
        intro q h
        rw [hform]
        have h1 := abs_sub_abs_le_abs_sub ((∑ j ∈ J, dS c (keyScales c P k) j - q) * F05.peelingTime P) (-(g:ℝ))
        rw [sub_neg_eq_add, abs_neg, Nat.abs_cast, abs_mul, abs_of_pos hT] at h1
        linarith
      refine off_edge b1 (b2 hpos) (hbig _ ?_) (hbig _ ?_)
      · have h := (hf (κ, ⟨J, hmem⟩, .clockLow)).2.2
        simpa only [form, ite_eq_left hR] using h
      · have h := (hf (κ, ⟨J, hmem⟩, .clockHigh)).2.2
        simpa only [form, ite_eq_left hR] using h
  have hden : 0 < density c (keyScales c P k) := Finset.prod_pos fun κ _ => by
    have h2 : (0:ℝ) < (high κ:ℝ) - low κ := sub_pos.2 (by exact_mod_cast (type_side hz₀.1 κ).1)
    have := (hlen κ).1
    positivity
  rw [cell_mass hP (axisOf c k) (fun z hz κ => (hread z hz κ).1) hedge, unit_eq hx₀ hB₀.2.1, mul_assoc,
    ← Finset.prod_mul_distrib, abs_of_nonneg (by positivity)]
  congr 1
  refine Finset.prod_congr rfl fun κ _ => ?_
  have h1 := P1302.cutWeight_pos hP (endA κ)
  rw [(hlen κ).2, one_div, one_div, mul_assoc, mul_inv, mul_right_comm, inv_mul_cancel₀ h1.ne', one_mul]

end CriticalFK.P1752
