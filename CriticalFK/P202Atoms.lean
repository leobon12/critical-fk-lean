import CriticalFK.P202SideLaw
import IGBlueprint.Lib.N80_3FinRst
import IGBlueprint.Lib.N80_5FinJnExc2

/-! P202: almost every system with a loop has a second one. The field is a function of the system, so on the event
that `W` is the only loop it would be a function of `W`; but given `W` it is Gaussian on the left side. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal NNReal

namespace CriticalFK.P202
open S10

theorem countable_cis (c : ℂ) : {t : ℝ | cis t = c}.Countable := by
  by_cases h : ∃ t, cis t = c
  · obtain ⟨t, rfl⟩ := h
    refine (countable_range fun n : ℤ => t + n * (2 * Real.pi)).mono fun u hu => ?_
    obtain ⟨n, hn⟩ := P205.cis_eq_iff.1 hu
    exact ⟨n, hn.symm⟩
  · convert countable_empty
    exact eq_empty_of_forall_notMem fun t ht => h ⟨t, ht⟩

/-- The field on the window has no atoms. -/
theorem no_atom {V : Window} (hVa : ZBAdmissible V) {d : ℝ} {Q : Measure PlaneField} [IsProbabilityMeasure Q]
    (hQ : Q.map (restrictField V) = gffLaw V fun _ => d) {φ : PlaneTest} (hφ : tsupport (φ : ℂ → ℝ) ⊆ points V)
    (hm : mass φ = 1) (c : ℂ) : ∀ᵐ h ∂Q, cis (h φ) ≠ c := by
  let φ' : Test V := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
  have hφ0 : ∃ z, φ' z ≠ 0 := by
    by_contra h
    push Not at h
    have : mass φ = 0 := by
      unfold mass
      rw [show (φ : ℂ → ℝ) = fun _ => 0 from funext h, integral_zero]
    rw [this] at hm; exact zero_ne_one hm
  obtain ⟨z0, hz0⟩ := hφ0
  have hne : (points V).Nonempty := ⟨z0, hφ (subset_tsupport _ hz0)⟩
  have hv := IGBlueprint.Root80_5.variance_pos hVa hne ⟨z0, hz0⟩
  set v := greenCov (points V) φ' φ' with hvdef
  have hev : Measurable fun h : PlaneField => h φ := measurable_distOn_apply φ
  have hr : ∀ h : PlaneField, restrictField V h φ' = h φ := fun h => by
    rw [Lib.N2_3R.restrictField_apply le_top]
    exact congrArg h (Lib.N2_3.asTest_self (U := ⊤) φ)
  have hG := Lib.N25_2.gff_gffLaw hVa (locInt_const d (points V))
  have hN : NormalAt (Q.map fun h => h φ) d v := by
    refine ⟨(Measure.isProbabilityMeasure_map_iff hev.aemeasurable).2 inferInstance, hv.le, fun t => ?_⟩
    have hcm : Measurable fun x : ℝ => cis (t * x) :=
      Lib.N27_1Fin.cis_cont.measurable.comp (measurable_id.const_mul t)
    rw [integral_map hev.aemeasurable hcm.aestronglyMeasurable]
    have h1 := Lib.N26_1Fin.gff_char hVa hG (t • φ')
    have h2 : ∫ T : Fld V, cis (id T (t • φ')) ∂gffLaw V (fun _ => d) = ∫ h, cis (t * h φ) ∂Q := by
      have hc2 : Measurable fun T : Fld V => cis (T (t • φ')) :=
        Lib.N27_1Fin.cis_cont.measurable.comp (measurable_distOn_apply _)
      show ∫ T : Fld V, cis (T (t • φ')) ∂gffLaw V (fun _ => d) = _
      rw [← hQ, integral_map (Lib.N2_3R.measurable_restrictField le_top).aemeasurable hc2.aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun h => ?_)
      show cis (restrictField V h (t • φ')) = _
      rw [map_smul, hr, smul_eq_mul]
    rw [← h2, h1]
    have h3 : ∫ z, d * (t • φ' : Test V) z = t * d := by
      have h4 : ∀ z, d * (t • φ' : Test V) z = t * d * φ z := fun z => by
        show d * (t * φ z) = _; ring
      simp only [h4]
      rw [integral_const_mul]
      have : ∫ z, φ z = 1 := hm
      rw [this, mul_one]
    have h5 : greenCov (points V) (t • φ' : Test V) (t • φ' : Test V) = t ^ 2 * v :=
      Lib.N29_7.Limit.zeroGFFTestCov_smul_any (points V) φ' t
    rw [h3, h5]
  have hg := Lib.N80_3Fin.normal_eq hN
  have hna : NullSingletonClass (Q.map fun h => h φ) := by
    rw [hg]
    exact nullSingletonClass_gaussianReal (Real.toNNReal_pos.2 hv).ne'
  refine ae_of_ae_map (p := fun t : ℝ => cis t ≠ c) hev.aemeasurable ?_
  rw [ae_iff]
  simp only [ne_eq, not_not]
  exact (countable_cis c).measure_zero _

theorem measurable_someWall : Measurable (some : Wall → Option Wall) := by
  refine measurable_generateFrom fun B hB => ?_
  rcases hB with rfl | ⟨A, hA, rfl⟩
  · convert MeasurableSet.empty
    exact eq_empty_of_forall_notMem fun W hW => Option.some_ne_none W hW
  · rwa [preimage_image_eq _ (Option.some_injective _)]

/-- The system with one wall. -/
def single (n : ℕ) (W : Wall) : WallSystem := fun m => if m = n then some W else none

theorem measurable_single (n : ℕ) : Measurable (single n) :=
  measurable_pi_iff.2 fun m => by
    by_cases h : m = n
    · simp only [single, h, ite_true]; exact measurable_someWall
    · simp only [single, h, ite_false]; exact measurable_const

/-- **The event of one loop is null.** -/
theorem ae_not_single (hb : U6_1b) (p : Bool) : ∀ᵐ x ∂cam p, ∀ n, x.1.2 ≠ single n x.2 := by
  obtain ⟨rec, hrec, hre⟩ := (hb p).2.2.2.2.2
  have hr : ∀ᵐ x ∂cam p, rec x.1.2 = x.1.1 :=
    (P208.ae_wallCampbell_iff _ fun x => rec x.1.2 = x.1.1).2 (hre.mono fun x hx _ _ => hx)
  refine ae_all_iff.2 fun n => ae_cam_of hb p fun E hE hfin => ?_
  have := jl_finite hfin
  -- one test of mass one for each rational ball
  have hφ : ∀ i : (ℚ × ℚ) × ℚ, ∃ φ : PlaneTest, mass φ = 1 ∧ (0 < i.2 → tsupport (φ : ℂ → ℝ) ⊆
      closedBall (⟨i.1.1, i.1.2⟩ : ℂ) i.2) := fun i => by
    by_cases hi : 0 < i.2
    · obtain ⟨φ, h1, h2⟩ := P205.exists_mass_one (⟨i.1.1, i.1.2⟩ : ℂ) (r := (i.2 : ℝ)) (by exact_mod_cast hi)
      exact ⟨φ, h1, fun _ => h2⟩
    · obtain ⟨φ, h1, -⟩ := P205.exists_mass_one 0 one_pos
      exact ⟨φ, h1, fun h => absurd h hi⟩
  choose φ hφ1 hφ2 using hφ
  have h2 : ∀ᵐ x ∂jl p E, ∀ i, tsupport (φ i : ℂ → ℝ) ⊆ points (sw .left x.1) →
      cis (x.2 (φ i)) ≠ (rec (single n x.1)).character (φ i) := by
    refine ae_all_iff.2 fun i => ?_
    have hc : Measurable fun W : Wall => (rec (single n W)).character (φ i) :=
      (Lib.N21_2.measurable_character commonPeriod_pos (P209.resonant_one (hφ1 i))).comp (hrec.comp (measurable_single n))
    have hcm : Measurable fun x : Wall × PlaneField => cis (x.2 (φ i)) :=
      Lib.N27_1Fin.cis_cont.measurable.comp ((measurable_distOn_apply _).comp measurable_snd)
    have hms : MeasurableSet {x : Wall × PlaneField | tsupport (φ i : ℂ → ℝ) ⊆ points (sw .left x.1) →
        cis (x.2 (φ i)) ≠ (rec (single n x.1)).character (φ i)} := by
      have e : {x : Wall × PlaneField | tsupport (φ i : ℂ → ℝ) ⊆ points (sw .left x.1) →
          cis (x.2 (φ i)) ≠ (rec (single n x.1)).character (φ i)} =
          {x : Wall × PlaneField | tsupport (φ i : ℂ → ℝ) ⊆ points (sw .left x.1)}ᶜ ∪
            {x : Wall × PlaneField | cis (x.2 (φ i)) = (rec (single n x.1)).character (φ i)}ᶜ := by
        ext x; exact imp_iff_not_or
      rw [e]
      exact (measurable_fst (measurableSet_sub_sw .left (φ i).hasCompactSupport.isCompact)).compl.union
        (measurableSet_eq_fun hcm (hc.comp measurable_fst)).compl
    rw [← lk_joint p E]
    refine Measure.ae_compProd_of_ae_ae hms ?_
    filter_upwards [side_law hb p hE hfin .left] with W hW
    by_cases hs : tsupport (φ i : ℂ → ℝ) ⊆ points (sw .left W)
    · have hs' := hs
      rw [sw_eq hW.1] at hs'
      exact (no_atom (P209.sideWindow_adm hW.1 .left) hW.2 hs' (hφ1 i) _).mono fun h hh _ => hh
    · exact ae_of_all _ fun h h' => absurd h' hs
  filter_upwards [ae_of_ae_map (aem_pair hb p).restrict h2, ae_restrict_of_ae (P209.ae_valid hb p),
    ae_restrict_of_ae hr] with x hx hv hrx hS
  obtain ⟨c, r, hr0, hcr⟩ := P205.exists_ball_left hv.1
  refine hx (c, r) ?_ ?_
  · show tsupport _ ⊆ points (sw .left x.2)
    rw [sw_eq hv.1]
    exact (hφ2 (c, r) hr0).trans hcr
  · show cis (liftAtWall x.1.1 x.2 _) = (rec (single n x.2)).character _
    rw [← hS, hrx]
    exact (P209.character_lift hv.2.1 (hφ1 _)).symm

/-- **A second loop occurs.** -/
theorem ae_second (hb : U6_1b) (p : Bool) :
    ∀ᵐ x ∂cam p, Occurs x.1.2 x.2 ∧ ∃ V, Occurs x.1.2 V ∧ V.loop ≠ x.2.loop := by
  have h1 : ∀ᵐ x ∂cam p, Occurs x.1.2 x.2 :=
    (P208.ae_wallCampbell_iff _ fun x => Occurs x.1.2 x.2).2 (ae_of_all _ fun _ _ h => h)
  have h2 : ∀ᵐ x ∂cam p, ValidSystem p x.1.2 :=
    (P208.ae_wallCampbell_iff _ fun x => ValidSystem p x.1.2).2 ((hb p).1.2.2.1.mono fun _ h _ _ => h.1)
  filter_upwards [h1, h2, ae_not_single hb p] with x hx hv hs
  refine ⟨hx, ?_⟩
  obtain ⟨n, hn⟩ := hx
  obtain ⟨m, hm⟩ := Function.ne_iff.1 (hs n)
  have hmn : m ≠ n := by
    rintro rfl
    exact hm (by simp [single, hn])
  have hm' : x.1.2 m ≠ none := by simpa [single, hmn] using hm
  obtain ⟨V, hV⟩ := Option.ne_none_iff_exists'.1 hm'
  exact ⟨V, ⟨m, hV⟩, fun he => hmn (hv.2.1 m n V x.2 hV hn he)⟩

end CriticalFK.P202
