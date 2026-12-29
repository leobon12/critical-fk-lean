import CriticalFK.P211Fresh

/-! P211: the law of a field in finitely many disjoint windows, from countably many characters. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open scoped ENNReal Classical
namespace CriticalFK.P211
open S10
open InteractingSLE.GFF (testIncl coe_testIncl)

variable {U V : Window} {m : ℕ}

/-- The countable family of tests. -/
def tst (W : ℕ → Window) (U : Window) (n : ℕ) (c : CoordJ) : Test U := testIncl (W n) U (comb (W n) c)

/-- The windows of `N80_5FinGrf.exists_windows`. -/
def Exhausting (W : ℕ → Window) : Prop := ∀ C O : Set ℂ, IsCompact C → IsOpen O → C ⊆ O →
  ∃ n, C ⊆ points (W n) ∧ points (W n) ⊆ O

theorem cut_tsupport {C V : Window} (hsp : IsOpen (points V \ points C)) (φ : Test V) :
    tsupport ((points C).indicator φ) ⊆ tsupport φ ∩ points C := by
  have hK : IsClosed (tsupport φ \ (points V \ points C)) := (isClosed_tsupport φ).sdiff hsp
  have hsub : tsupport φ \ (points V \ points C) ⊆ tsupport φ ∩ points C := fun z hz =>
    ⟨hz.1, by_contra fun h => hz.2 ⟨φ.tsupport_subset hz.1, h⟩⟩
  refine (closure_minimal (fun z hz => ?_) hK).trans hsub
  have h1 : z ∈ points C := by_contra fun h => hz (indicator_of_notMem h _)
  have h2 : φ z ≠ 0 := by rwa [Function.mem_support, indicator_of_mem h1] at hz
  exact ⟨subset_tsupport _ h2, fun h => h.2 h1⟩

/-- A test cut to an open and closed part of its window. -/
def cutTest {C V : Window} (hsp : IsOpen (points V \ points C)) (φ : Test V) : Test C :=
  ⟨(points C).indicator φ, by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hc : z ∈ points C
    · refine φ.contDiff.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [C.isOpen.mem_nhds hc] with w hw using indicator_of_mem hw _
    · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      have h0 : z ∉ tsupport ((points C).indicator φ) := fun h => hc (cut_tsupport hsp φ h).2
      exact notMem_tsupport_iff_eventuallyEq.1 h0,
    φ.hasCompactSupport.isCompact.of_isClosed_subset (isClosed_tsupport _)
      ((cut_tsupport hsp φ).trans inter_subset_left),
    (cut_tsupport hsp φ).trans inter_subset_right⟩

theorem cutTest_apply {C V : Window} (hsp : IsOpen (points V \ points C)) (φ : Test V) :
    (cutTest hsp φ : ℂ → ℝ) = (points C).indicator φ := rfl

/-- Characters of sums of tests pass to the limit. -/
theorem lim_char {κ : Measure (Fld U)} [IsFiniteMeasure κ] {W : Fin m → Window} (hW : ∀ i, W i ≤ U)
    {c : Fin m → ℕ → CoordJ} {ψ : (i : Fin m) → Test (W i)}
    (hc : ∀ i, Tendsto (fun k => comb (W i) (c i k)) atTop (𝓝 (ψ i))) :
    Tendsto (fun k => ∫ T, cis (∑ i, T (testIncl (W i) U (comb (W i) (c i k)))) ∂κ) atTop
      (𝓝 (∫ T, cis (∑ i, T (testIncl (W i) U (ψ i))) ∂κ)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun k => ?_) (integrable_const _)
    (fun k => ae_of_all _ fun T => (Lib.N22_1Fin.norm_cis _).le) (ae_of_all _ fun T => ?_)
  · exact (meas_cis.comp (Finset.measurable_sum _ fun i _ =>
      measurable_distOn_apply _)).aestronglyMeasurable
  · refine (Lib.N22_1Fin.continuous_cis.tendsto _).comp (tendsto_finsetSum _ fun i _ => ?_)
    have h := ((restrictField (W i) T).continuous.tendsto (ψ i)).comp (hc i)
    have e : ∀ φ : Test (W i), restrictField (W i) T φ = T (testIncl (W i) U φ) := fun φ =>
      Lib.N37_4Fin.part_apply (hW i) T φ
    refine (tendsto_congr fun k => ?_).1 (h.trans (le_of_eq (congrArg 𝓝 (e _))))
    exact e _

theorem incl_incl {A B C : Window} (hAB : A ≤ B) (hBC : B ≤ C) (φ : Test A) :
    testIncl B C (testIncl A B φ) = testIncl A C φ := by
  apply DFunLike.coe_injective
  rw [coe_testIncl hBC, coe_testIncl hAB, coe_testIncl (hAB.trans hBC)]

theorem sum_apply (D : Fin m → Window) (hV : ∀ i, D i ≤ U) (φ : (i : Fin m) → Test (D i)) (z : ℂ) :
    (∑ i, testIncl (D i) U (φ i) : Test U) z = ∑ i, φ i z := by
  have h : ∀ s : Finset (Fin m), (∑ i ∈ s, testIncl (D i) U (φ i) : Test U) z = ∑ i ∈ s, φ i z := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, ← coe_testIncl (hV a) (φ a)]; rfl
  exact h _

/-- A test on a disjoint union is the sum of its parts. -/
theorem sum_cut {D : Fin m → Window} (hd : Disj D) (φ : Test (un D)) :
    ∑ i, testIncl (D i) (un D) (cutTest (split_open hd i) φ) = φ := by
  ext z
  rw [sum_apply D (le_un D)]
  simp only [cutTest_apply]
  by_cases hz : ∃ i, z ∈ points (D i)
  · obtain ⟨i, hi⟩ := hz
    rw [Finset.sum_eq_single i, indicator_of_mem hi]
    · exact fun j _ hj => indicator_of_notMem (fun h => disjoint_left.1 (hd j i hj) h hi) _
    · simp
  · rw [Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun h => hz ⟨i, h⟩) _]
    exact (image_eq_zero_of_notMem_tsupport fun h => hz (mem_un.1 (φ.tsupport_subset h))).symm

/-- **The law from countably many characters.** -/
theorem law_of_countable {D : Fin m → Window} (hd : Disj D) (hU : ZBAdmissible U) (hD : un D ≤ U)
    (μ : Fin m → ℝ) {κ : Measure (Fld U)} [IsProbabilityMeasure κ] {W : ℕ → Window}
    (hW : Exhausting W)
    (h : ∀ (n : Fin m → ℕ) (c : Fin m → CoordJ), (∀ i, points (W (n i)) ⊆ points (D i)) →
      ∫ T, cis (∑ i, T (tst W U (n i) (c i))) ∂κ =
        charGaussian (∑ i, μ i * mass (tst W U (n i) (c i)))
          (∑ i, greenCov (points (D i)) (tst W U (n i) (c i)) (tst W U (n i) (c i)))) :
    κ.map (restrictField (un D)) = gffLaw (un D) (pw D μ) := by
  have hV : ZBAdmissible (un D) := InteractingSLE.GFF.zbAdmissible_mono hD hU
  have hr := Lib.N2_3R.measurable_restrictField hD
  have := (Lib.N79_1Rul.Rdg.gau hV (pw_harmonic hd μ)).1
  have hDU : ∀ i, D i ≤ U := fun i => (le_un D i).trans hD
  refine Lib.N22_1.fld_measure_eq_of_char fun φ => ?_
  have hcm : Measurable fun T : Fld (un D) => cis (T φ) := meas_cis.comp (measurable_distOn_apply φ)
  rw [integral_map hr.aemeasurable hcm.aestronglyMeasurable]
  set φ' : (i : Fin m) → Test (D i) := fun i => cutTest (split_open hd i) φ
  have hn : ∀ i, ∃ n, tsupport (φ' i) ⊆ points (W n) ∧ points (W n) ⊆ points (D i) := fun i =>
    hW _ _ (φ' i).hasCompactSupport.isCompact (D i).isOpen (φ' i).tsupport_subset
  choose n hn1 hn2 using hn
  let ψ : (i : Fin m) → Test (W (n i)) := fun i =>
    ⟨φ' i, (φ' i).contDiff, (φ' i).hasCompactSupport, hn1 i⟩
  have hψ : ∀ i, testIncl (W (n i)) (D i) (ψ i) = φ' i := fun i => by
    apply DFunLike.coe_injective; rw [coe_testIncl (hn2 i)]; rfl
  choose c hc using fun i => Lib.N22_1.exists_comb_tendsto (ψ i)
  have l1 := lim_char (κ := κ) (fun i => (hn2 i).trans (hDU i)) hc
  have l2 := lim_char (κ := gffLaw (un D) (pw D μ)) (fun i => (hn2 i).trans (le_un D i)) hc
  have e : ∀ k, ∫ T, cis (∑ i, T (testIncl (W (n i)) U (comb (W (n i)) (c i k)))) ∂κ =
      ∫ T, cis (∑ i, T (testIncl (W (n i)) (un D) (comb (W (n i)) (c i k))))
        ∂gffLaw (un D) (pw D μ) := fun k => by
    have h1 := h n (fun i => c i k) hn2
    have h2 := char_sum hd hV le_rfl μ (J := gffLaw (un D) (pw D μ))
      (by rw [show (restrictField (un D) : Fld (un D) → Fld (un D)) = id from
        funext Lib.N21_2.restrictField_self, Measure.map_id])
      fun i => testIncl (W (n i)) (D i) (comb (W (n i)) (c i k))
    simp only [incl_incl (hn2 _) (le_un D _)] at h2
    rw [h2]
    refine h1.trans ?_
    simp only [tst, mass, coe_testIncl ((hn2 _).trans (hDU _)), coe_testIncl (hn2 _)]
  have l3 := tendsto_nhds_unique (l1.congr e) l2
  have s1 : ∀ T : Fld U, ∑ i, T (testIncl (W (n i)) U (ψ i)) = restrictField (un D) T φ := fun T => by
    rw [Lib.N37_4Fin.part_apply hD, ← sum_cut hd φ, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [incl_incl (le_un D i) hD, ← incl_incl (hn2 i) (hDU i), hψ]
  have s2 : ∀ T : Fld (un D), ∑ i, T (testIncl (W (n i)) (un D) (ψ i)) = T φ := fun T => by
    conv_rhs => rw [← sum_cut hd φ, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← incl_incl (hn2 i) (le_un D i), hψ]
  simpa only [s1, s2] using l3

end CriticalFK.P211
