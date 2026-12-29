import CriticalFK.P202Measurable
import CriticalFK.P202Dirichlet
import CriticalFK.P202Fibre
import CriticalFK.S10StatementsFans
import IGBlueprint.Lib.N30_1CollarRestriction
import IGBlueprint.Lib.N27_3MeanChart
import IGBlueprint.Lib.N77_4Narrow
import IGBlueprint.Lib.N49_5FinPrM

/-! P212: a Jordan window has an ordinary source with an ordinary dense list. The text is the one of
`P214Null` (P214), kept here so that E6.1 does not depend on the rest of that file. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P212
open S10

theorem mem_cdisc {z : ℂ} (h : ‖z‖ ≤ 1) : pt z ∈ closure disc := by
  rw [Lib.N77_4Narrow.pt_closedBall_eq]; exact ⟨z, mem_closedBall_zero_iff.2 h, rfl⟩

theorem norm_cis (u : ℝ) : ‖cis u‖ = 1 := Complex.norm_exp_ofReal_mul_I u

theorem rim_eq {f : SphereMap} {V : Region} (hf : Extended f disc V) (hi : InjOn f (closure disc)) :
    f '' unitCircle = frontier V := by
  refine Subset.antisymm ?_ (Lib.N30_1CollarRestriction.frontier_subset_image_unitCircle_sphere hf)
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
  have hzc := mem_cdisc hz1.le
  rw [hf.1.2.1.1.frontier_eq]
  refine ⟨?_, fun h => ?_⟩
  · have h1 : f '' closure disc ⊆ closure (f '' disc) := hf.2.image_closure
    rw [hf.1.2.2.1.image_eq] at h1
    exact h1 (mem_image_of_mem _ hzc)
  · obtain ⟨w, hw, he⟩ := hf.1.2.2.1.surjOn h
    have h2 := hi (subset_closure hw) hzc he
    subst h2
    obtain ⟨w', hw', h3⟩ := hw
    rw [P202.pt_inj h3] at hw'
    have := mem_ball_zero_iff.1 hw'
    linarith

/-- The rim of a Jordan window as a parametrized curve. -/
theorem rim_param {U : Window} (hU : IsJordanWindow U) : ∃ g : ℝ → Sph, Continuous g ∧
    g '' Icc 0 1 = frontier (onSphere U) ∧ InjOn g (Ico 0 1) := by
  obtain ⟨⟨f, hf, hi⟩, -⟩ := hU
  have hcis : Continuous fun u : ℝ => pt (cis (2 * Real.pi * u)) := by
    refine OnePoint.continuous_coe.comp ?_
    unfold cis; fun_prop
  have hmem : ∀ u : ℝ, pt (cis (2 * Real.pi * u)) ∈ closure disc := fun u => mem_cdisc (norm_cis _).le
  refine ⟨fun u => f (pt (cis (2 * Real.pi * u))), hf.2.comp_continuous hcis hmem, ?_, ?_⟩
  · rw [← rim_eq hf hi]
    ext y
    constructor
    · rintro ⟨u, -, rfl⟩
      exact ⟨_, ⟨_, mem_sphere_zero_iff_norm.2 (norm_cis _), rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
      have hp : 0 < 2 * Real.pi := by positivity
      let t := toIcoMod hp 0 z.arg
      have ht : t ∈ Ico 0 (2 * Real.pi) := by simpa using toIcoMod_mem_Ico hp 0 z.arg
      have hzt : cis t = z := by
        have h1 : t = z.arg - toIcoDiv hp 0 z.arg • (2 * Real.pi) := rfl
        have h2 : cis z.arg = z := by
          have := Complex.norm_mul_exp_arg_mul_I z
          rw [hz1, Complex.ofReal_one, one_mul] at this
          exact this
        rw [← h2]
        unfold cis
        rw [Complex.exp_eq_exp_iff_exists_int]
        refine ⟨-toIcoDiv hp 0 z.arg, ?_⟩
        rw [h1]; push_cast [zsmul_eq_mul]; ring
      refine ⟨t / (2 * Real.pi), ⟨by have := ht.1; positivity, ?_⟩, ?_⟩
      · rw [div_le_one hp]; exact ht.2.le
      · show f (pt (cis (2 * Real.pi * (t / (2 * Real.pi))))) = _
        rw [mul_div_cancel₀ _ hp.ne', hzt]
  · intro u hu v hv h
    have h1 := P202.pt_inj (hi (hmem u) (hmem v) h)
    have h2 := Lib.N27_3.cis_inj_of_mem h1 (by nlinarith [Real.pi_pos, hu.1, hu.2, hv.1, hv.2])
      (by nlinarith [Real.pi_pos, hu.1, hu.2, hv.1, hv.2])
    have hp : 2 * Real.pi ≠ 0 := by positivity
    exact mul_left_cancel₀ hp h2

/-- An ordinary source with an ordinary dense list of targets. -/
theorem exists_ordinary {U : Window} (hU : IsJordanWindow U) : ∃ x y, OrdinaryTargets U x y := by
  obtain ⟨g, hg, hr, hi⟩ := rim_param hU
  let R := {q : ℚ // (q : ℝ) ∈ Ioo (0 : ℝ) 1}
  have hinf : Infinite R := by
    refine Infinite.of_injective (fun n : ℕ => (⟨1 / (n + 2 : ℚ), by
      push_cast
      have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      constructor
      · positivity
      · rw [div_lt_one (by positivity)]; linarith⟩ : R)) fun m n h => ?_
    have h1 : 1 / (m + 2 : ℚ) = 1 / (n + 2 : ℚ) := congrArg Subtype.val h
    have hm : (m + 2 : ℚ) ≠ 0 := by positivity
    have hn : (n + 2 : ℚ) ≠ 0 := by positivity
    rw [div_eq_div_iff hm hn] at h1
    have h2 : (m : ℚ) = n := by linarith
    exact_mod_cast h2
  obtain ⟨e⟩ : Nonempty (ℕ ≃ R) := nonempty_equiv_of_countable
  have hR : ∀ q : R, ((q.1 : ℚ) : ℝ) ∈ Ico (0 : ℝ) 1 := fun q => ⟨q.2.1.le, q.2.2⟩
  have h01 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have hfr : ∀ t ∈ Ico (0 : ℝ) 1, g t ∈ frontier (onSphere U) := fun t ht => hr ▸ ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩
  refine ⟨g 0, fun n => g ((e n).1 : ℝ), hfr 0 h01, fun m n h => ?_, fun n => ⟨hfr _ (hR _), fun h => ?_⟩, ?_⟩
  · have h1 := hi (hR _) (hR _) h
    exact e.injective (Subtype.ext (by exact_mod_cast h1))
  · exact ((e n).2.1).ne' (hi (hR _) h01 h)
  · refine Subset.antisymm (closure_minimal ?_ isClosed_frontier) ?_
    · rintro _ ⟨n, rfl⟩; exact hfr _ (hR _)
    · rw [← hr]
      have hd : Icc (0 : ℝ) 1 ⊆ closure (range fun n => (((e n).1 : ℚ) : ℝ)) := by
        rw [← closure_Ioo zero_ne_one]
        refine closure_minimal (fun t ht => ?_) isClosed_closure
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show max 0 (t - ε) < t from max_lt ht.1 (by linarith))
        have hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨(le_max_left _ _).trans_lt h1, h2.trans ht.2⟩
        refine ⟨q, ⟨e.symm ⟨q, hq⟩, by simp⟩, ?_⟩
        rw [Real.dist_eq, abs_lt]
        have := (le_max_right (0 : ℝ) (t - ε)).trans_lt h1
        constructor <;> linarith
      calc g '' Icc 0 1 ⊆ g '' closure (range fun n => (((e n).1 : ℚ) : ℝ)) := image_mono hd
        _ ⊆ closure (g '' range fun n => (((e n).1 : ℚ) : ℝ)) := image_closure_subset_closure_image hg
        _ = _ := by rw [← range_comp]; rfl

end CriticalFK.P212
