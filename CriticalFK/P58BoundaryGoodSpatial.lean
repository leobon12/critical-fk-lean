import CriticalFK.P58BoundaryKernels
import CriticalFK.P58Fubini

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P58.Boundary
open S32

lemma good_density_version {z : ℝ} {r : ℝ} {K : Set ℝ} {a n T : ℝ}
    (ha : Admissible z r K a) (hn : a ≤ n) (hT : n ≤ T)
    (b : ℝ) (k : Option ℝ) :
    ∃ N : Fld (S01.diskWindow z r) × ℝ → ℝ, Measurable N ∧
      (∀ᵐ h ∂S01.diskLaw z r, ∀ x ∈ K, N (h, x) = density b n k T h x) ∧
      (∀ h x, N (h, x) = raw b n k T
        (circle h x n, (Classical.choose (circlePath_measurable_version ha hn)) (h, x))) := by
  let W := Classical.choose (circlePath_measurable_version ha hn)
  have hw := Classical.choose_spec (circlePath_measurable_version ha hn)
  refine ⟨fun p => raw b n k T (circle p.1 p.2 n, W p),
    (measurable_raw b n k T).comp ((measurable_circle_fixed_time _ _).prodMk hw.1), ?_,
    fun _ _ => rfl⟩
  filter_upwards [hw.2, circlePath_simultaneous ha hn] with h hh hp
  intro x hx
  dsimp only [W]
  rw [hh x hx]
  exact (density_raw hT k h x (hp x hx)).symm

lemma good_weighted_version {z : ℝ} {r : ℝ} {K : Set ℝ} {a : ℝ}
    (ha : Admissible z r K a) {b n T : ℝ} (hb : 0 ≤ b) (hn : a ≤ n) (hT : n ≤ T)
    {k : Option ℝ} (hk : KindOK k) {f : C(ℝ, ℝ)} (hf : NonnegTest K f)
    {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ x, |f x| ≤ M) :
    BoundedKernel (S01.diskLaw z r) (fun h x => f x * density b n k T h x) := by
  obtain ⟨N, mN, eN, bN⟩ := good_density_version ha hn hT b k
  refine ⟨fun p => f p.2 * N p, (f.continuous.measurable.comp measurable_snd).mul mN, ?_,
    M * ((2 + Real.sqrt T) * startBound b T), ?_⟩
  · filter_upwards [eN] with h hh
    intro x
    by_cases hx : x ∈ K
    · rw [hh x hx]
    · simp [test_eq_zero hf hx]
  · rintro ⟨h,x⟩
    rw [norm_mul, Real.norm_eq_abs (f x), bN]
    apply mul_le_mul (hfM x) _ (norm_nonneg _) hM
    rw [Real.norm_eq_abs, abs_of_nonneg (raw_nonneg
      (show 0 ≤ T by linarith [ha.2.2.2.1]) hT hk _)]
    exact raw_bound hb (by linarith [ha.2.2.2.1]) hT hk _

lemma mass_restrict {U : Window} {K : Set ℝ} {f : C(ℝ, ℝ)} (hf : NonnegTest K f)
    (N : Fld U → ℝ → ℝ) (h : Fld U) :
    S32.mass f N h = ∫ x in K, f x * N h x := by
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    simp [test_eq_zero hf hx])).symm

lemma good_spatial_integrable {z r a : ℝ} {K : Set ℝ}
    (ha : Admissible z r K a) {b n T : ℝ} (hb : 0 ≤ b) (hn : a ≤ n) (hT : n ≤ T)
    {k : Option ℝ} (hk : KindOK k) {f : C(ℝ, ℝ)} (hf : NonnegTest K f) :
    Integrable (fun p : Fld (S01.diskWindow z r) × ℝ => f p.2 * density b n k T p.1 p.2)
      ((S01.diskLaw z r).prod volume) := by
  obtain ⟨N, mN, hN, bN⟩ := good_density_version ha hn hT b k
  have hT0 : 0 ≤ T := by linarith [ha.2.2.2.1]
  have hm : AEMeasurable (fun p : Fld (S01.diskWindow z r) × ℝ => f p.2 * density b n k T p.1 p.2)
      ((S01.diskLaw z r).prod volume) := by
    apply ((f.continuous.measurable.comp measurable_snd).mul mN).aemeasurable.congr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hN] with p hp
    dsimp only [Pi.mul_apply, Function.comp_def]
    by_cases hx : p.2 ∈ K
    · rw [hp p.2 hx]
    · simp [test_eq_zero hf hx]
  let C := (2 + Real.sqrt T) * startBound b T
  have hi : Integrable (fun p : Fld (S01.diskWindow z r) × ℝ => f p.2 * N p)
      ((S01.diskLaw z r).prod volume) := by
    apply spatial_integrable_of_bound (z := z) (r := r) (N := fun h x => N (h,x)) ha.2.1 hf
      ((f.continuous.measurable.comp measurable_snd).mul mN).aestronglyMeasurable
      (show 0 ≤ C by dsimp [C]; exact mul_nonneg (by positivity) (startBound_pos _ _).le)
    intro h x _
    rw [bN]
    exact ⟨raw_nonneg hT0 hT hk _, raw_bound hb hT0 hT hk _⟩
  apply hi.congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hN] with p hp
  by_cases hx : p.2 ∈ K
  · rw [hp p.2 hx]
  · simp [test_eq_zero hf hx]

end CriticalFK.P58.Boundary
