import CriticalFK.P122Union

/-! `S06.U4_10_visits` from `S06.U4_10_grid`. Of the grid statement only the event, its
probability, the barrier inclusion and the oscillation clause at the mesh centres are used. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P122
open CriticalFK.P95 CriticalFK.S04 CriticalFK.S06

/-- The part of the grid event which the visit bound needs. -/
def GridCore : Prop :=
  ∃ C > (0 : ℝ), ∃ b : ℕ, ∀ y ≥ (1 : ℝ), ∃ G : Set PlaneField,
    MeasurableSet G ∧ pinnedLaw Gᶜ ≤ ENNReal.ofReal (C * (1 + y) ^ b * Real.exp (-y)) ∧
    G ⊆ barrier y ∧ ∀ h ∈ G, ∀ n : ℕ, ∀ x ∈ meshCenters n,
      oscillation 10 (n + 4) x h ≤ C + (X h n x + y) / 3

theorem visits_of_core (H : GridCore) : CriticalFK.S06.U4_10_visits := by
  obtain ⟨C, hC, b, H⟩ := H
  obtain ⟨Q, hQ, m, hU⟩ := union_bound (K := 3 * C + 2) (by linarith)
  obtain ⟨Z, hZ, hZm, hZc⟩ := ae_cont.exists_measurable_mem
  refine ⟨1, one_pos, C + Q, by positivity, max b m, Nat.zero_le _, fun y hy => ?_⟩
  obtain ⟨G, hGm, hGp, hGb, hGo⟩ := H y hy
  let U : Set PlaneField := ⋃ n, ⋃ J, BadAt (3 * C + 2) y n J
  have hUm : MeasurableSet U :=
    .iUnion fun n => .iUnion fun J => measurableSet_badAt _ _ _ _
  refine ⟨G ∩ Z ∩ Uᶜ, (hGm.inter hZm).inter hUm.compl, ?_, fun h hh => hGb hh.1.1, ?_⟩
  · rw [compl_inter, compl_inter, compl_compl]
    refine (measure_union_le _ _).trans ((add_le_add_left (measure_union_le _ _) _).trans ?_)
    rw [show pinnedLaw Zᶜ = 0 from mem_ae_iff.1 hZ, add_zero]
    refine (add_le_add hGp (hU y (by linarith))).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (1 + y) ^ b ≤ (1 + y) ^ max b m := pow_le_pow_right₀ (by linarith) (le_max_left _ _)
    have h2 : (1 + y) ^ m ≤ (1 + y) ^ max b m := pow_le_pow_right₀ (by linarith) (le_max_right _ _)
    rw [add_mul, add_mul]
    gcongr
  · rintro h ⟨⟨hG, hz⟩, hbad⟩ x hx J hJ
    by_contra hcon
    rw [not_le] at hcon
    have hgood : Good y C h := ⟨hGb hG, hZc h hz, hGo h hG⟩
    have e : ENNReal.ofReal (1 * ((J : ℝ) + 1) ^ 4) = (((J + 1) ^ 4 : ℕ) : ℝ≥0∞) := by
      rw [one_mul, ← ENNReal.ofReal_natCast]; push_cast; rfl
    rw [e] at hcon
    have ha : 2 * (J : ℝ) + 3 * C ≤ (3 * C + 2) * (J + 1) := by
      have : (0 : ℝ) ≤ J := Nat.cast_nonneg J
      nlinarith [mul_nonneg hC.le this]
    obtain ⟨n, p, hp, h1, h2, h3⟩ := first_excess hgood ha hx _ hcon
    exact hbad (mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨J, mem_iUnion₂.2
      ⟨p, Finset.mem_filter.2 ⟨mem_centers hp, center_enlarged hp⟩, ⟨h1, h2⟩, h3⟩⟩⟩)

theorem gridCore_of_grid (h : CriticalFK.S06.U4_10_grid) : GridCore := by
  obtain ⟨γ₀, hγ, C, hC, b, -, H⟩ := h (1 / 2) (by norm_num)
  refine ⟨C, hC, b, fun y hy => ?_⟩
  obtain ⟨G, h1, h2, h3, h4⟩ := H 2 ⟨hγ.2, le_rfl⟩ y hy
  refine ⟨G, h1, h2, h3, fun g hg n x hx => ?_⟩
  have h0 : 0 ≤ X g n x + y := by
    have := h3 hg (n + 4) (by omega) x (center_enlarged hx)
    unfold X; push_cast at this; linarith
  have f1 := Nat.floor_le h0
  have f2 := Nat.lt_floor_add_one (X g n x + y)
  have := ((h4 g hg).1 n x hx ⌊X g n x + y⌋₊ ⟨by linarith, by linarith⟩).2
  linarith

/-- **U4.10-visits.** -/
theorem U4_10_visits_of (h : CriticalFK.S06.U4_10_grid) : CriticalFK.S06.U4_10_visits :=
  visits_of_core (gridCore_of_grid h)

end CriticalFK.P122
#print axioms CriticalFK.P122.U4_10_visits_of
