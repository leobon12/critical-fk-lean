import CriticalFK.P1895Defs
import CriticalFK.P209Markov
import IGBlueprint.Lib.N21_2FinDecode
import IGBlueprint.Lib.N34_5FinMesDom
import IGBlueprint.Lib.N44_2FinCut

/-! P1895: a countable family of tests of mass 0 or 4. If the characters of a field on a finite union of rational disks are 1 on the family, the field is a
constant in (π/2)ℤ there. Compact parts of a connected window lie in connected finite unions of rational disks. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical ContDiff
namespace CriticalFK.P1895
open IGBlueprint.Lib.N2_3 (oSet kSet oWin sn isOpen_oSet oSet_subset_kSet)
open IGBlueprint.Lib.N21_2Fin (mass_eq CodeIx)

/-- A test of mass one in the window. -/
def one (E : Window) : Test E := Classical.epsilon fun φ => mass φ = 1

theorem mass_one {E : Window} (hE : (points E).Nonempty) : mass (one E) = 1 :=
  Classical.epsilon_spec (IGBlueprint.Lib.N21_2Fin.exists_mass_one hE)

/-- The family: `none` is a test of mass 4, the others have mass 0. -/
def fam (E : Window) : Option CodeIx → Test E
  | none => (4 : ℝ) • one E
  | some i => ((i.2 : ℝ) + 1)⁻¹ • (LQGMetric.comb E i.1 - mass (LQGMetric.comb E i.1) • one E)

theorem mass_smul {E : Window} (a : ℝ) (φ : Test E) : mass (a • φ) = a * mass φ := by
  rw [mass_eq, map_smul, ← mass_eq]; rfl

theorem mass_sub {E : Window} (φ ψ : Test E) : mass (φ - ψ) = mass φ - mass ψ := by
  rw [mass_eq, map_sub, ← mass_eq, ← mass_eq]

theorem fam_mass {E : Window} (hE : (points E).Nonempty) (i : Option CodeIx) : ∃ k : ℤ, mass (fam E i) = 4 * k := by
  cases i with
  | none => exact ⟨1, by rw [fam, mass_smul, mass_one hE]; norm_num⟩
  | some i => exact ⟨0, by rw [fam, mass_smul, mass_sub, mass_smul, mass_one hE]; simp⟩

theorem cis_one_iff {x : ℝ} (h : cis x = 1) : ∃ n : ℤ, x = n * (2 * Real.pi) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨n, ?_⟩
  have h2 : ((x : ℝ) : ℂ) * Complex.I = ((n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by rw [hn]; push_cast; ring
  exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h2)

/-- **The family determines the field up to a constant in (π/2)ℤ.** -/
theorem fam_flat {E : Window} (T : Fld E) (h : ∀ i, cis (T (fam E i)) = 1) :
    ∃ j : ℤ, ∀ φ : Test E, T φ = j * (Real.pi / 2) * mass φ := by
  obtain ⟨n, hn⟩ := cis_one_iff (h none)
  have h1 : T (one E) = n * (Real.pi / 2) := by
    rw [fam, map_smul, smul_eq_mul] at hn
    linarith
  refine ⟨n, fun φ => ?_⟩
  have h2 : ∀ c, T (LQGMetric.comb E c) = mass (LQGMetric.comb E c) * (n * (Real.pi / 2)) := fun c => by
    have h3 : T (LQGMetric.comb E c) - mass (LQGMetric.comb E c) * T (one E) = 0 := by
      refine IGBlueprint.Lib.N21_2Fin.cis_ratio fun N => ?_
      have h4 := h (some (c, N))
      rw [fam, map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul] at h4
      rw [h4, mul_zero, P201.cis_zero]
    rw [← h1]; linarith
  have h5 : T = regular E fun _ => n * (Real.pi / 2) := by
    refine LQGMetric.injective_pairJ E (funext fun c => ?_)
    change T (LQGMetric.comb E c) = regular E (fun _ => (n:ℝ) * (Real.pi / 2)) (LQGMetric.comb E c)
    rw [h2, IGBlueprint.Lib.N25_2.regular_apply (locallyIntegrableOn_const _), integral_const_mul, mul_comm]; rfl
  rw [h5, IGBlueprint.Lib.N25_2.regular_apply (locallyIntegrableOn_const _), integral_const_mul]; rfl

/-- The same for a function. -/
theorem fam_function {E : Window} {g : ℂ → ℝ} (hg : LocallyIntegrableOn g (points E))
    (h : ∀ i, cis (∫ z, g z * fam E i z) = 1) : ∃ j : ℤ, ∀ᵐ z, z ∈ points E → g z = j * (Real.pi / 2) := by
  obtain ⟨j, hj⟩ := fam_flat (regular E g) fun i => by rw [IGBlueprint.Lib.N25_2.regular_apply hg]; exact h i
  refine ⟨j, ?_⟩
  have h1 : ∀ᵐ z, z ∈ points E → g z - j * (Real.pi / 2) = 0 := by
    refine E.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hg.sub (locallyIntegrableOn_const _)) fun f hf hc hs => ?_
    let φ : Test E := ⟨f, hf, hc, hs⟩
    have h2 := hj φ
    rw [IGBlueprint.Lib.N25_2.regular_apply hg] at h2
    have hi : Integrable fun z => g z * f z := by
      have := (hg.integrableOn_compact_subset hs hc.isCompact)
      have h3 : IntegrableOn (fun z => g z * f z) (tsupport f) := this.mul_continuousOn hf.continuous.continuousOn hc.isCompact
      refine (integrableOn_iff_integrable_of_support_subset ?_).1 h3
      exact (Function.support_mul_subset_right _ _).trans (subset_tsupport _)
    have hi2 : Integrable f := hf.continuous.integrable_of_hasCompactSupport hc
    calc ∫ z, f z • (g z - j * (Real.pi / 2)) = ∫ z, (g z * f z - j * (Real.pi / 2) * f z) := integral_congr_ae (ae_of_all _ fun z => by simp only [smul_eq_mul]; ring)
      _ = 0 := by
        rw [integral_sub hi (hi2.const_mul _), integral_const_mul]
        exact sub_eq_zero.2 h2
  filter_upwards [h1] with z hz hz2
  linarith [hz hz2]

/-- A compact part of a connected window lies in a connected finite union of rational disks in the window. -/
theorem exists_code {U : Window} (hU : IsPreconnected (U : Set ℂ)) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points U) :
    ∃ s : Finset ℕ, IsPreconnected (oSet s) ∧ K ⊆ oSet s ∧ kSet s ⊆ points U := by
  rcases (points U).eq_empty_or_nonempty with h0 | ⟨p, hp⟩
  · refine ⟨∅, ?_, by rw [h0] at hKU; exact hKU.trans (empty_subset _), by simp [kSet]⟩
    simp [oSet, isPreconnected_empty]
  obtain ⟨C, hCU, hC, hCc, hKC, hpC⟩ := IGBlueprint.Lib.N44_2Fin.exists_hold U.isOpen hU hK hKU hp
  obtain ⟨n, hn⟩ := IGBlueprint.Lib.N2_3.exists_sn hC hCU
  let s := (sn U n).filter fun k => (IGBlueprint.Lib.N2_3.dBall (IGBlueprint.Lib.N2_3.eD k) ∩ C).Nonempty
  have hs : C ⊆ oSet s := fun z hz => by
    obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.1 (hn hz)
    exact mem_iUnion₂.2 ⟨k, Finset.mem_filter.2 ⟨hk, z, hzk, hz⟩, hzk⟩
  refine ⟨s, ?_, hKC.trans hs, ?_⟩
  · have e : oSet s = ⋃₀ (insert C ((fun k => IGBlueprint.Lib.N2_3.dBall (IGBlueprint.Lib.N2_3.eD k) ∪ C) '' (s : Set ℕ))) := by
      refine Subset.antisymm ?_ ?_
      · refine iUnion₂_subset fun k hk => ?_
        exact subset_union_left.trans (subset_sUnion_of_mem (Or.inr ⟨k, hk, rfl⟩))
      · rintro z ⟨t, rfl | ⟨k, hk, rfl⟩, hz⟩
        · exact hs hz
        · exact hz.elim (fun h => mem_iUnion₂.2 ⟨k, hk, h⟩) fun h => hs h
    rw [e]
    refine isPreconnected_sUnion p _ ?_ ?_
    · rintro t (rfl | ⟨k, -, rfl⟩)
      · exact hpC
      · exact Or.inr hpC
    · rintro t (rfl | ⟨k, hk, rfl⟩)
      · exact hCc
      · obtain ⟨z, h1, h2⟩ := (Finset.mem_filter.1 hk).2
        exact IsPreconnected.union z h1 h2 (convex_ball _ _).isPreconnected hCc
  · exact iUnion₂_subset fun k hk => (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).2

/-- Small rational disks. -/
theorem exists_small {V : Set ℂ} (hV : IsOpen V) {z : ℂ} (hz : z ∈ V) :
    ∃ s : Finset ℕ, IsPreconnected (oSet s) ∧ z ∈ oSet s ∧ kSet s ⊆ V := by
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 hV z hz
  obtain ⟨s, h1, h2, h3⟩ := exists_code (U := ⟨Metric.ball z r, Metric.isOpen_ball⟩) (convex_ball _ _).isPreconnected (isCompact_singleton (x := z))
    (singleton_subset_iff.2 (Metric.mem_ball_self hr))
  exact ⟨s, h1, h2 rfl, h3.trans h⟩

end CriticalFK.P1895
