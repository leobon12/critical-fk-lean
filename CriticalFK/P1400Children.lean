import CriticalFK.P574Levels

/-! P1400: integration over the offspring disks, one after the other. The factor of a disk may
read the complete fillings of other disks; a disk is integrated when no other factor reads it. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace CriticalFK.P1400
open I01 S08 P574

lemma lintegral_helper (d p : ℕ) (f : HelperSample → ℝ≥0∞) :
    ∫⁻ x, f x ∂helperLaw d p = ∫⁻ z, ∫⁻ ω, f (withTapes d z ω) ∂tapeLaw ∂finiteBalancedLaw p := by
  unfold helperLaw
  rw [Measure.lintegral_bind (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aemeasurable]
  refine lintegral_congr fun z => ?_
  rw [helperTapes_eq, lintegral_map (measurable_of_countable _) (measurable_withTapes d z)]

lemma setLIntegral_helper (d p : ℕ) (f : HelperSample → ℝ≥0∞) (E : Set FiniteBalancedSample) :
    ∫⁻ x in {x : HelperSample | x.main ∈ E}, f x ∂helperLaw d p =
      ∫⁻ z in E, ∫⁻ ω, f (withTapes d z ω) ∂tapeLaw ∂finiteBalancedLaw p := by
  rw [← lintegral_indicator .of_discrete, ← lintegral_indicator .of_discrete, lintegral_helper]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ E
  · rw [indicator_of_mem hz]
    refine lintegral_congr fun ω => ?_
    exact indicator_of_mem (show withTapes d z ω ∈ {x : HelperSample | x.main ∈ E} from hz) _
  · rw [indicator_of_notMem hz]
    rw [← lintegral_zero (μ := tapeLaw)]
    refine lintegral_congr fun ω => ?_
    exact indicator_of_notMem (show withTapes d z ω ∉ {x : HelperSample | x.main ∈ E} from hz) _

/-- A function which reads finitely many sites. -/
lemma reads_factor {I : Finset Site} {A : Tapes → ℝ≥0∞}
    (hA : ∀ x y : Tapes, (∀ s ∈ I, x s = y s) → A x = A y) :
    ∃ B : (I → Bool × RawMove) → ℝ≥0∞, Measurable B ∧ A = B ∘ fun ω (s : I) => ω s := by
  have x0 : Bool × RawMove := (false,(.left,0))
  let e : (I → Bool × RawMove) → Tapes := fun w s => if h : s ∈ I then w ⟨s,h⟩ else x0
  refine ⟨A ∘ e, measurable_of_countable _, ?_⟩
  funext ω
  exact hA _ _ fun s hs => by simp [e, hs]

lemma tape_mul {I J : Finset Site} (hIJ : Disjoint I J) {A B : Tapes → ℝ≥0∞}
    (hA : ∀ x y : Tapes, (∀ s ∈ I, x s = y s) → A x = A y)
    (hB : ∀ x y : Tapes, (∀ s ∈ J, x s = y s) → B x = B y) :
    ∫⁻ ω, A ω * B ω ∂tapeLaw = (∫⁻ ω, A ω ∂tapeLaw) * ∫⁻ ω, B ω ∂tapeLaw := by
  obtain ⟨A',hA',rfl⟩ := reads_factor hA
  obtain ⟨B',hB',rfl⟩ := reads_factor hB
  have hi : iIndepFun (fun (i : Site) (x : Tapes) => x i) tapeLaw :=
    iIndepFun_infinitePi (P := fun _ : Site => I01.coinLaw.prod rho) (X := fun _ x => x)
      (fun _ => measurable_id)
  have h := hi.indepFun_finset I J hIJ fun i => measurable_pi_apply i
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hA'.comp (by fun_prop))
    (hB'.comp (by fun_prop)) (h.comp hA' hB')

variable {d p : ℕ}

theorem children [IsProbabilityMeasure (finiteBalancedLaw p)] {k : ℕ} (hk : k < 2*d) (w : F14.Word)
    (Φ : ℕ → HelperSample → ℝ≥0∞) (κ : ℕ → ℝ≥0∞) (U : Finset ℕ)
    (h1 : ∀ v ∈ U, ∀ z : FiniteBalancedSample, z.1 = p → z.word = w → ∀ ω ω' : Tapes,
      (∀ j ≤ k, ∀ c < S03.diskLoops z.disk.1, ω (v*(2*d)+j,false,c) = ω' (v*(2*d)+j,false,c)) →
      Φ v (withTapes d z ω) = Φ v (withTapes d z ω'))
    (h2 : ∀ U' ⊆ U, U'.Nonempty → ∃ v₀ ∈ U', ∀ v ∈ U', v ≠ v₀ → ∀ z z' : FiniteBalancedSample,
      z.1 = p → z'.1 = p → z.word = w → others v₀ z = others v₀ z' → ∀ ω,
      Φ v (withTapes d z ω) = Φ v (withTapes d z' ω))
    (h3 : ∀ v ∈ U, ∀ o : Others, o.1 = w →
      ∫⁻ x in {x : HelperSample | others v x.main = o}, Φ v x ∂helperLaw d p ≤
        κ v * helperLaw d p {x | others v x.main = o}) :
    ∫⁻ x in {x : HelperSample | x.main.word = w}, ∏ v ∈ U, Φ v x ∂helperLaw d p ≤
      (∏ v ∈ U, κ v) * helperLaw d p {x | x.main.word = w} := by
  induction hn : U.card generalizing U with
  | zero => rw [Finset.card_eq_zero.1 hn]; simp
  | succ n ih =>
    obtain ⟨v₀,hv₀,hfar⟩ := h2 U subset_rfl (Finset.card_pos.1 (by omega))
    set U₁ := U.erase v₀ with hU₁
    have hsub : U₁ ⊆ U := Finset.erase_subset _ _
    have ih' := ih U₁ (fun v hv => h1 v (hsub hv)) (fun U' hU' => h2 U' (hU'.trans hsub))
      (fun v hv => h3 v (hsub hv)) (by rw [hU₁, Finset.card_erase_of_mem hv₀, hn]; rfl)
    set B : HelperSample → ℝ≥0∞ := fun x => ∏ v ∈ U₁, Φ v x with hB
    have hsplit : ∀ x, ∏ v ∈ U, Φ v x = Φ v₀ x * B x := fun x =>
      (Finset.mul_prod_erase U (fun v => Φ v x) hv₀).symm
    simp only [hsplit]
    let S : List (F14.Step × S08.Filling) → Set HelperSample := fun l =>
      {x | others v₀ x.main = (w,l)}
    have hS : {x : HelperSample | x.main.word = w} = ⋃ l, S l := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion, S, others, Prod.mk.injEq]
      exact ⟨fun h => ⟨_,h,rfl⟩, fun ⟨_,h,_⟩ => h⟩
    have hdis : Pairwise (Function.onFun Disjoint S) := by
      intro l l' h
      rw [Function.onFun, Set.disjoint_left]
      intro z h1 h2
      exact h (Prod.mk.inj (h1.symm.trans h2)).2
    have hSm : ∀ l, MeasurableSet (S l) := fun _ => .of_discrete
    have hone : ∀ l, ∫⁻ x in S l, Φ v₀ x * B x ∂helperLaw d p ≤
        κ v₀ * ∫⁻ x in S l, B x ∂helperLaw d p := by
      intro l
      have hdep : ∀ z : FiniteBalancedSample, others v₀ z = (w,l) → z.1 = p →
          ∫⁻ ω, Φ v₀ (withTapes d z ω) * B (withTapes d z ω) ∂tapeLaw =
            (∫⁻ ω, Φ v₀ (withTapes d z ω) ∂tapeLaw) * ∫⁻ ω, B (withTapes d z ω) ∂tapeLaw := by
        intro z hz hzp
        have hzw : z.word = w := congrArg Prod.fst hz
        have hr : ∀ v ∈ U, ∀ x y : Tapes,
            (∀ s ∈ blockSites d v k (S03.diskLoops z.disk.1) 0, x s = y s) →
            Φ v (withTapes d z x) = Φ v (withTapes d z y) := fun v hv x y hxy =>
          h1 v hv z hzp hzw x y fun j hj c hc =>
            hxy _ (Finset.mem_union_left _ (mem_startSites hj hc))
        refine tape_mul (I := blockSites d v₀ k (S03.diskLoops z.disk.1) 0)
          (J := U₁.biUnion fun v => blockSites d v k (S03.diskLoops z.disk.1) 0) ?_
          (hr v₀ hv₀) ?_
        · rw [Finset.disjoint_biUnion_right]
          exact fun v hv => blocks_disjoint hk (Finset.ne_of_mem_erase hv).symm
        · intro x y hxy
          refine Finset.prod_congr rfl fun v hv => hr v (hsub hv) x y fun s hs => ?_
          exact hxy s (Finset.mem_biUnion.2 ⟨v,hv,hs⟩)
      have hset : ∀ f : HelperSample → ℝ≥0∞, ∫⁻ x in S l, f x ∂helperLaw d p =
          ∫⁻ z in {z | others v₀ z = (w,l)}, ∫⁻ ω, f (withTapes d z ω) ∂tapeLaw
            ∂finiteBalancedLaw p := fun f =>
        setLIntegral_helper d p f {z | others v₀ z = (w,l)}
      by_cases hne : ∃ z₀ : FiniteBalancedSample, others v₀ z₀ = (w,l) ∧ z₀.1 = p
      · obtain ⟨z₀,h0,hp0⟩ := hne
        set b := ∫⁻ ω, B (withTapes d z₀ ω) ∂tapeLaw with hb
        have hZ : MeasurableSet {z : FiniteBalancedSample | others v₀ z = (w,l)} := .of_discrete
        have hbz : ∀ z : FiniteBalancedSample, others v₀ z = (w,l) → z.1 = p →
            ∫⁻ ω, B (withTapes d z ω) ∂tapeLaw = b := by
          intro z hz hzp
          refine lintegral_congr fun ω => Finset.prod_congr rfl fun v hv => ?_
          exact hfar v (hsub hv) (Finset.ne_of_mem_erase hv) z z₀ hzp hp0 (congrArg Prod.fst hz)
            (hz.trans h0.symm) ω
        have e1 : ∫⁻ x in S l, Φ v₀ x * B x ∂helperLaw d p =
            (∫⁻ x in S l, Φ v₀ x ∂helperLaw d p) * b := by
          rw [hset, hset, ← lintegral_mul_const _ (measurable_of_countable _)]
          refine lintegral_congr_ae ?_
          rw [Filter.EventuallyEq, ae_restrict_iff' hZ]
          filter_upwards [finite_perimeter p] with z hz hzS
          rw [hdep z hzS hz, hbz z hzS hz]
        have e2 : ∫⁻ x in S l, B x ∂helperLaw d p = helperLaw d p (S l) * b := by
          have : ∫⁻ x in S l, B x ∂helperLaw d p =
              ∫⁻ x in S l, (fun _ => b) x ∂helperLaw d p := by
            rw [hset, hset]
            refine lintegral_congr_ae ?_
            rw [Filter.EventuallyEq, ae_restrict_iff' hZ]
            filter_upwards [finite_perimeter p] with z hz hzS
            rw [hbz z hzS hz]; simp
          rw [this]; simp [mul_comm]
        rw [e1, e2, ← mul_assoc]
        exact mul_le_mul_left (h3 v₀ hv₀ (w,l) rfl) _
      · have h0 : helperLaw d p (S l) = 0 := by
          have := hset 1
          simp only [Pi.one_apply, lintegral_const, measure_univ, mul_one,
            Measure.restrict_apply_univ, one_mul] at this
          rw [this]
          refine measure_mono_null (fun z hz => ?_) (ae_iff.mp (finite_perimeter p))
          exact fun h => hne ⟨z,hz,h⟩
        rw [setLIntegral_measure_zero _ _ h0]
        exact zero_le
    calc _ = ∑' l, ∫⁻ x in S l, Φ v₀ x * B x ∂helperLaw d p := by
          rw [hS, lintegral_iUnion hSm hdis]
      _ ≤ ∑' l, κ v₀ * ∫⁻ x in S l, B x ∂helperLaw d p := ENNReal.tsum_le_tsum hone
      _ = κ v₀ * ∫⁻ x in {x : HelperSample | x.main.word = w}, B x ∂helperLaw d p := by
          rw [ENNReal.tsum_mul_left, hS, lintegral_iUnion hSm hdis]
      _ ≤ κ v₀ * ((∏ v ∈ U₁, κ v) * helperLaw d p {x | x.main.word = w}) := by gcongr
      _ = _ := by rw [← mul_assoc, hU₁, Finset.mul_prod_erase U κ hv₀]

/-! ### One offspring disk -/

lemma others_history (x : HelperSample) (t : Fin d → ℤ) (u k : ℕ) :
    othersOf (helperHistory x t u k) = others u x.main := by
  have h1 : (helperHistory x t u k).mainWord = x.main.word := main_word x.main
  unfold othersOf others
  rw [h1]
  simp [helperHistory, HelperSample.trace, Function.comp_def]

theorem one_disk {C : ℝ≥0∞} {p₀ : ℕ} (hF : Fresh C p₀) [IsProbabilityMeasure (finiteBalancedLaw p)]
    (hp : 0 < p) (t : Fin d → ℤ) (u : ℕ) (k : Fin (2*d)) (Φ : HelperSample → ℝ≥0∞)
    (F : S20.HelperHistory → List RawMove → ℝ≥0∞) {κ : ℝ≥0∞} (hκ : 1 ≤ κ)
    (hdom : ∀ x : HelperSample, x.main.1 = p →
      Φ x ≤ F (helperHistory x t u k) (helperAugmentedWord x t u k))
    (hsmall : ∀ η, ¬ (η.available = true ∧ p₀ ≤ η.startingPerimeter) → ∀ l, F η l ≤ 1)
    (hraw : ∀ η, ∫⁻ b, F η (List.ofFn b)
      ∂rawWordLaw S03.cStar S03.f S03.gTilde (F14.segmentBudget η.startingPerimeter) ≤ κ)
    (o : Others) :
    ∫⁻ x in {x : HelperSample | others u x.main = o}, Φ x ∂helperLaw d p ≤
      ((C+1) * κ) * helperLaw d p {x | others u x.main = o} := by
  set H : S20.HelperHistory → Set HelperSample := fun η => {x | helperHistory x t u k = η}
  set E : Set HelperSample := {x | others u x.main = o} with hE
  have hcov : E = ⋃ η, E ∩ H η := by ext x; simp [H]
  have hdis : Pairwise (Function.onFun Disjoint fun η => E ∩ H η) := by
    intro η η' h
    rw [Function.onFun, Set.disjoint_left]
    exact fun x h1 h2 => h (h1.2.symm.trans h2.2)
  have hm : ∀ η, MeasurableSet (E ∩ H η) := fun _ => .of_discrete
  have hone : ∀ η, ∫⁻ x in H η, Φ x ∂helperLaw d p ≤ ((C+1) * κ) * helperLaw d p (H η) := by
    intro η
    have hdom' : ∫⁻ x in H η, Φ x ∂helperLaw d p ≤
        ∫⁻ x in H η, F η (helperAugmentedWord x t u k) ∂helperLaw d p := by
      refine lintegral_mono_ae ?_
      rw [ae_restrict_iff' .of_discrete]
      have : ∀ᵐ x ∂helperLaw d p, x.main.1 = p := by
        rw [ae_iff, helperLaw_apply]
        rw [lintegral_eq_zero_iff (measurable_of_countable _)]
        filter_upwards [finite_perimeter p] with z hz
        have : withTapes d z ⁻¹' {x : HelperSample | ¬ x.main.1 = p} = ∅ :=
          eq_empty_of_forall_notMem fun ω hω => hω hz
        simp [this]
      filter_upwards [this] with x hx hxη
      have hxη' : helperHistory x t u k = η := hxη
      exact hxη' ▸ hdom x hx
    refine hdom'.trans ?_
    by_cases hη : η.available = true ∧ p₀ ≤ η.startingPerimeter
    · let _ : MeasurableSpace (List RawMove) := ⊤
      have : DiscreteMeasurableSpace (List RawMove) := ⟨fun _ => trivial⟩
      set L := F14.segmentBudget η.startingPerimeter
      set ρ := rawWordLaw S03.cStar S03.f S03.gTilde L with hρ
      have hle : ((helperLaw d p).restrict (H η)).map (fun x => helperAugmentedWord x t u k) ≤
          (C * helperLaw d p (H η)) • ρ.map List.ofFn := by
        refine Measure.le_iff.2 fun s hs => ?_
        rw [Measure.map_apply (measurable_of_countable _) hs, Measure.restrict_apply .of_discrete,
          Measure.smul_apply, Measure.map_apply (measurable_of_countable _) hs, smul_eq_mul]
        have h := aug_bound hF hp t u k hη.1 hη.2 s
        refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
        · congr 1; ext x; simp only [mem_inter_iff, mem_preimage, H, mem_ofPred_eq, and_comm]
        · change C * (ρ _ * helperLaw d p (H η)) = _
          rw [mul_assoc, mul_comm (ρ _)]; rfl
      calc _ = ∫⁻ l, F η l ∂((helperLaw d p).restrict (H η)).map
              (fun x => helperAugmentedWord x t u k) :=
            (lintegral_map (measurable_of_countable _) (measurable_of_countable _)).symm
        _ ≤ ∫⁻ l, F η l ∂((C * helperLaw d p (H η)) • ρ.map List.ofFn) := lintegral_mono' hle le_rfl
        _ = (C * helperLaw d p (H η)) * ∫⁻ b, F η (List.ofFn b) ∂ρ := by
            rw [lintegral_smul_measure, lintegral_map (measurable_of_countable _)
              (measurable_of_countable _), smul_eq_mul]
        _ ≤ (C * helperLaw d p (H η)) * κ := by gcongr; exact hraw η
        _ = (C * κ) * helperLaw d p (H η) := by ring
        _ ≤ _ := by gcongr; exact le_self_add
    · calc _ ≤ ∫⁻ x in H η, 1 ∂helperLaw d p := lintegral_mono fun x => hsmall η hη _
        _ = 1 * 1 * helperLaw d p (H η) := by simp
        _ ≤ _ := by gcongr; exact le_add_self
  calc _ = ∑' η, ∫⁻ x in E ∩ H η, Φ x ∂helperLaw d p := by
        conv_lhs => rw [hcov]
        exact lintegral_iUnion hm hdis _
    _ ≤ ∑' η, ((C+1) * κ) * helperLaw d p (E ∩ H η) := by
        refine ENNReal.tsum_le_tsum fun η => ?_
        by_cases ho : othersOf η = o
        · have : E ∩ H η = H η := inter_eq_right.2 fun x hx => by
            have hx' : helperHistory x t u k = η := hx
            change others u x.main = o
            rw [← others_history x t u k, hx', ho]
          rw [this]; exact hone η
        · have : E ∩ H η = ∅ := eq_empty_of_forall_notMem fun x hx => ho (by
            have hx' : helperHistory x t u k = η := hx.2
            have hx1 : others u x.main = o := hx.1
            rw [← hx1, ← others_history x t u k, hx'])
          simp [this]
    _ = _ := by rw [ENNReal.tsum_mul_left, ← measure_iUnion hdis hm, ← hcov]

end CriticalFK.P1400
