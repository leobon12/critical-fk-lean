import CriticalFK.P1601Ref
import CriticalFK.P557Plan

/-! P1601: P8.1 for bad events which only have the product bound given the fields. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1601
open MoT.S03S2 S10 S15 P348 P348.Fix P557

/-- Union bound over the families of a random finite set which is a function of the fields. -/
theorem union_bound {Φ Z ι : Type} [Countable ι] [MeasurableSpace Φ] [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P]
    {F : Z → Φ} (hF : AEMeasurable F P) {bad : ι → Set Z} {A : Set Φ} {T : Φ → Finset ι} (hT : ∀ S₀, MeasurableSet {f | f ∈ A ∧ T f = S₀})
    {fam : Finset ι → Finset (Finset ι)} {D : ℕ} {η : ℝ≥0∞} (hD : ∀ f ∈ A, (fam (T f)).card ≤ D)
    (h : ∀ f₀ ∈ A, ∀ s ∈ fam (T f₀), P {z | F z ∈ {f | f ∈ A ∧ T f = T f₀} ∧ ∀ c ∈ s, z ∈ bad c} ≤ η * P (F ⁻¹' {f | f ∈ A ∧ T f = T f₀})) :
    P {z | F z ∈ A ∧ ∃ s ∈ fam (T (F z)), ∀ c ∈ s, z ∈ bad c} ≤ D * η := by
  have : Countable (Finset ι) := Finset.countable
  let X : Finset ι → Set Φ := fun S₀ => {f | f ∈ A ∧ T f = S₀}
  have h1 : {z | F z ∈ A ∧ ∃ s ∈ fam (T (F z)), ∀ c ∈ s, z ∈ bad c} ⊆ ⋃ S₀, {z | F z ∈ X S₀ ∧ ∃ s ∈ fam S₀, ∀ c ∈ s, z ∈ bad c} := fun z hz =>
    mem_iUnion.2 ⟨T (F z), ⟨hz.1, rfl⟩, hz.2⟩
  have h2 : ∀ S₀, P {z | F z ∈ X S₀ ∧ ∃ s ∈ fam S₀, ∀ c ∈ s, z ∈ bad c} ≤ D * η * P (F ⁻¹' X S₀) := fun S₀ => by
    rcases (X S₀).eq_empty_or_nonempty with h0 | ⟨f₀, hf₀, rfl⟩
    · rw [h0]; simp
    have e : {z | F z ∈ X (T f₀) ∧ ∃ s ∈ fam (T f₀), ∀ c ∈ s, z ∈ bad c} = ⋃ s ∈ fam (T f₀), {z | F z ∈ X (T f₀) ∧ ∀ c ∈ s, z ∈ bad c} := by
      ext z; simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
      exact ⟨fun ⟨a, s, b, c⟩ => ⟨s, b, a, c⟩, fun ⟨s, b, a, c⟩ => ⟨a, s, b, c⟩⟩
    rw [e]
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun s hs => h f₀ hf₀ s hs).trans ?_)
    rw [nsmul_eq_mul, ← mul_assoc]
    gcongr
    exact hD f₀ hf₀
  refine (measure_mono h1).trans ((measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum h2).trans ?_))
  rw [ENNReal.tsum_mul_left]
  have h3 : ∑' S₀, P (F ⁻¹' X S₀) ≤ 1 := by
    have h4 : ∀ S₀, P (F ⁻¹' X S₀) = P.map F (X S₀) := fun S₀ => (Measure.map_apply_of_aemeasurable hF (hT S₀)).symm
    simp only [h4]
    rw [← measure_iUnion (fun S₀ S₁ hne => Set.disjoint_left.2 fun f a b => hne (a.2.symm.trans b.2)) hT]
    have := (Measure.isProbabilityMeasure_map_iff hF).2 inferInstance
    exact prob_le_one
  calc _ ≤ D * η * 1 := mul_le_mul_right h3 _
    _ = _ := mul_one _

/-- The numbers. -/
theorem num {M p N ζ : ℕ} (h : (25 + M) * N ≤ p * ζ) :
    ((2 ^ (24 * N + (N + 1) * M) : ℕ) : ℝ≥0∞) * ((1 / 2) ^ p) ^ ζ ≤ 2 ^ M * (1 / 2) ^ N := by
  have h1 : ((1 : ℝ≥0∞) / 2) ^ (p * ζ) ≤ (1 / 2) ^ ((25 + M) * N) := pow_le_pow_of_le_one zero_le (by rw [one_div]; exact ENNReal.inv_le_one.2 one_le_two) h
  have h2 : ∀ k : ℕ, (2 : ℝ≥0∞) ^ k * (1 / 2) ^ k = 1 := fun k => by
    rw [← mul_pow, one_div, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
  rw [← pow_mul]
  push_cast
  calc _ ≤ (2 : ℝ≥0∞) ^ (24 * N + (N + 1) * M) * (1 / 2) ^ ((25 + M) * N) := mul_le_mul_right h1 _
    _ = 2 ^ M * (1 / 2) ^ N * (2 ^ (24 * N + N * M) * (1 / 2) ^ (24 * N + N * M)) := by
        rw [show 24 * N + (N + 1) * M = M + (24 * N + N * M) by ring, show (25 + M) * N = N + (24 * N + N * M) by ring, pow_add, pow_add (1 / 2 : ℝ≥0∞) N]
        ring
    _ = _ := by rw [h2, mul_one]

variable {Rl : ℝ} (F : Fx Rl)

/-- **The all-point conclusion** for given constants. -/
theorem rings_ae {p : ℕ} (hp : (25 + M0 F.L : ℝ) ≤ p * (bb F.q / (2 * mm0 F.q))) {K : Set ℂ} (hK : I01.MarkFree K) (hKl : ∀ x ∈ K, ‖x‖ ≤ Rl) (hRl : 0 ≤ Rl)
    {Z : Type} [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P] {f : Z → PlaneField × S10.AuxiliaryField} {bad : GridCode → Set Z}
    {B : ℤ → LocalPair ringWindow → ℝ≥0∞} (hf : AEMeasurable f P)
    (hac : ∀ (W : Window) (R : ℝ), I01.MarkFree (closure (points W)) → closure (points W) ⊆ Metric.ball 0 R →
      P.map (fun e => S16.localFields W (f e)) ≪ prototypePairLaw W R)
    (hB : ∀ i, Measurable (B i))
    (hm : ∀ i : ℕ, ∫⁻ f, B i f ∂prototypePairLaw ringWindow 4 ≤ ENNReal.ofReal (F.q₀ / 2 ^ p))
    (hprod : ∀ s : Finset GridCode, Separated s → (∀ c ∈ s, Free c ∧ 0 ≤ (ringAt c).label) →
      ∀ A : Set (PlaneField × S10.AuxiliaryField), MeasurableSet A →
        P {e | f e ∈ A ∧ ∀ c ∈ s, e ∈ bad c} ≤ ∫⁻ e in f ⁻¹' A, ∏ c ∈ s, B (ringAt c).label (shellPair c (f e)) ∂P) :
    ∀ᵐ e ∂P, ∀ᶠ N : ℕ in atTop, ∃ S : Finset GridCode, OverlapAtMost ringGeometry (M0 F.L) (S.image ringAt) ∧
      ShellCoverage ringGeometry K (bb F.q / 2) (Real.log 2 / 9) N (Finset.Icc (N : ℤ) (2 * N))
        (fun t => ∃ c, ringAt c = t ∧ e ∉ bad c) (S.image ringAt) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ae_of_all _ fun e => Eventually.of_forall fun N => ⟨∅, fun i z => by simp, by simp, fun x hx => hx.elim⟩
  obtain ⟨hKc, h0, h1⟩ := hK
  -- the window
  obtain ⟨δ₀, hδ₀, hsub⟩ := hKc.exists_cthickening_subset_open (t := {0, 1}ᶜ) (Set.toFinite _).isClosed.isOpen_compl
    (fun x hx h => by rcases h with rfl | h; exacts [h0 hx, h1 (by rw [← mem_singleton_iff.1 h]; exact hx)])
  set δ := min δ₀ 1 with hδdef
  have hδ : 0 < δ := lt_min hδ₀ one_pos
  let W : Window := ⟨Metric.thickening δ K, Metric.isOpen_thickening⟩
  have hcl : closure (points W) ⊆ Metric.cthickening δ K := Metric.closure_thickening_subset_cthickening δ K
  have hcl' : closure (points W) ⊆ {0, 1}ᶜ := hcl.trans ((Metric.cthickening_mono (min_le_left _ _) K).trans hsub)
  have hWc : IsCompact (closure (points W)) := hKc.cthickening.of_isClosed_subset isClosed_closure hcl
  have hnorm : ∀ y ∈ closure (points W), ‖y‖ ≤ Rl + 1 := fun y hy => by
    have h2 := hcl hy
    rw [hKc.cthickening_eq_biUnion_closedBall hδ.le] at h2
    obtain ⟨x, hx, h3⟩ := mem_iUnion₂.1 h2
    have h4 : ‖y - x‖ ≤ δ := by rw [← dist_eq_norm]; exact h3
    have h5 : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa using norm_add_le (y - x) x
    linarith [hKl x hx, min_le_right δ₀ 1]
  have hWfree : I01.MarkFree (closure (points W)) := ⟨hWc, fun h => hcl' h (Or.inl rfl), fun h => hcl' h (Or.inr rfl)⟩
  have hWR : closure (points W) ⊆ points (Dk F.Rb) := fun y hy => mem_Dk.2 (by
    have := hnorm y hy; have := F.hRb; have := F.mesh.1; have := F.e.hϱ; linarith)
  have hWB : closure (points W) ⊆ Metric.ball 0 (Rl + 2) := fun y hy => mem_ball_zero_iff.2 (by linarith [hnorm y hy])
  have hWne : (points W).Nonempty := hKne.mono (Metric.self_subset_thickening hδ K)
  -- the tests
  let θ : ℝ≥0∞ := (1 / 2) ^ p
  have hθt : θ ≠ ⊤ := ENNReal.pow_ne_top (by rw [one_div]; exact ENNReal.inv_ne_top.2 two_ne_zero)
  have hθ0 : θ ≠ 0 := pow_ne_zero _ (by rw [one_div]; exact ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)
  have hθ : θ = ENNReal.ofReal ((1 / 2) ^ p) := by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos two_pos]; simp [θ]
  let E : ℤ → Set Pr := fun i => {f | B i f ≤ θ}
  have hE : ∀ i, MeasurableSet (E i) := fun i => measurableSet_le (hB i) measurable_const
  have hEp : ∀ i : ℕ, prototypePairLaw ringWindow 4 (E i)ᶜ ≤ ENNReal.ofReal F.q₀ := fun i => by
    have h2 : prototypePairLaw ringWindow 4 (E i)ᶜ ≤ prototypePairLaw ringWindow 4 {f | θ ≤ B i f} :=
      measure_mono fun f hf => (not_le.1 (show ¬ B i f ≤ θ from hf)).le
    have h3 := (mul_meas_ge_le_lintegral (μ := prototypePairLaw ringWindow 4) (hB i) θ).trans (hm i)
    refine h2.trans ((ENNReal.mul_le_mul_iff_right hθ0 hθt).1 (h3.trans (le_of_eq ?_)))
    rw [hθ, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [one_div, inv_pow]; ring
  -- good fields
  have hloc := localFields_measurable W
  have hgood : ∀ᵐ e ∂P, ∀ᶠ N : ℕ in atTop, GoodSet K (bb F.q) N (SK F K E N (S16.localFields W (f e))) :=
    ae_of_ae_map (hloc.comp_aemeasurable hf) (good_ae F hδ (W := W) Subset.rfl hWR hWc hWne hWB hKl hE hEp (hac W (Rl + 2) hWfree hWB))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (eventually_small hδ)
  let ζ : ℕ → ℕ := fun N => ⌈bb F.q * N / (2 * mm0 F.q)⌉₊
  let T : ℕ → PlaneField × S10.AuxiliaryField → Finset GridCode := fun N h => SK F K E N (S16.localFields W h)
  let A : ℕ → Set (PlaneField × S10.AuxiliaryField) := fun N => {h | GoodSet K (bb F.q) N (T N h)}
  let X : ℕ → Set Z := fun N => {e | N₂ ≤ N ∧ f e ∈ A N ∧ ∃ s ∈ fam (T N (f e)) (ζ N), ∀ c ∈ s, e ∈ bad c}
  have hX : ∀ N, P (X N) ≤ 2 ^ (M0 F.L) * (1 / 2) ^ N := fun N => by
    by_cases hN : N₂ ≤ N
    swap
    · have : X N = ∅ := by ext e; simp only [X, mem_ofPred_eq, mem_empty_iff_false, iff_false]; exact fun h => hN h.1
      rw [this, measure_empty]; exact zero_le
    have hsm := hN₂ N hN
    have h2 : P (X N) ≤ ((2 ^ (24 * N + (N + 1) * M0 F.L) : ℕ) : ℝ≥0∞) * θ ^ ζ N := by
      refine (measure_mono fun e he => he.2).trans (union_bound (T := T N) (fam := fun S => fam S (ζ N)) hf (fun S₀ => ?_) (fun h hh => ?_)
        fun h₀ hh₀ s hs => ?_)
      · exact hloc (GoodSet_measurable F (W := W) Subset.rfl hsm hE {S | GoodSet K (bb F.q) N S ∧ S = S₀})
      · exact (SK_isSel F _ hh.1 hh.2).fam_card _
      · obtain ⟨g1, g2, g3, -⟩ := Finset.mem_filter.1 hs
        have g4 := Finset.mem_powerset.1 g1
        have hmA : MeasurableSet {h | h ∈ A N ∧ T N h = T N h₀} :=
          hloc (GoodSet_measurable F (W := W) Subset.rfl hsm hE {S | GoodSet K (bb F.q) N S ∧ S = T N h₀})
        refine (hprod s g2 (fun c hc => ?_) _ hmA).trans ?_
        · obtain ⟨k1, -, -⟩ := SK_inside F (W := W) Subset.rfl hsm (g4 hc)
          have k2 := ((SK_isSel F _ hh₀.1 hh₀.2).lab c (g4 hc)).1
          have k3 : Metric.closedBall (ringAt c).center (4 * (ringAt c).radius) ⊆ closure (points W) :=
            (Metric.closedBall_subset_closedBall (by linarith [radius_pos c])).trans (k1.trans subset_closure)
          exact ⟨⟨isCompact_closedBall _ _, fun h => hWfree.2.1 (k3 h), fun h => hWfree.2.2 (k3 h)⟩,
            le_trans (Int.natCast_nonneg N) (Finset.mem_Icc.1 k2).1⟩
        · rw [← setLIntegral_const]
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem₀ (hf.nullMeasurable hmA)] with e he
          have k4 : ∀ c ∈ s, B (ringAt c).label (shellPair c (f e)) ≤ θ := fun c hc => by
            have k5 : c ∈ SK F K E N (S16.localFields W (f e)) := by
              change c ∈ T N (f e); rw [he.2]; exact g4 hc
            obtain ⟨k1, -, k6⟩ := SK_inside F (W := W) Subset.rfl hsm k5
            rw [suc_iff, locW_fields k1] at k6
            exact k6
          refine (Finset.prod_le_prod k4).trans ?_
          rw [Finset.prod_const]
          exact pow_le_pow_of_le_one zero_le (pow_le_one₀ zero_le (by rw [one_div]; exact ENNReal.inv_le_one.2 one_le_two)) g3
    refine h2.trans (num ?_)
    have h3 : bb F.q * N / (2 * mm0 F.q) ≤ (ζ N : ℝ) := Nat.le_ceil _
    have h4 : ((25 + M0 F.L : ℕ) : ℝ) * N ≤ p * ζ N := by
      calc _ ≤ p * (bb F.q / (2 * mm0 F.q)) * N := mul_le_mul_of_nonneg_right (by push_cast at hp ⊢; exact hp) (Nat.cast_nonneg N)
        _ = p * (bb F.q * N / (2 * mm0 F.q)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg p)
    exact_mod_cast h4
  have hsum : ∑' N, P (X N) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hX)
    rw [ENNReal.tsum_mul_left, one_div, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) ENNReal.ofNat_ne_top
  filter_upwards [hgood, ae_eventually_notMem hsum] with e he1 he2
  filter_upwards [he1, he2, eventually_ge_atTop N₂] with N g1 g2 g3
  have hS := SK_isSel F _ g1.1 g1.2
  let S := SK F K E N (S16.localFields W (f e))
  refine ⟨S.filter fun c => e ∉ bad c, fun i z => ?_, fun t ht => ?_, fun x hx => ?_⟩
  · exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.image_subset_image (Finset.filter_subset _ _)))).trans (hS.ovl i z)
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hc
    obtain ⟨h4, h5, h6⟩ := hS.lab c h2
    exact ⟨h4, h5, h6, c, rfl, h3⟩
  · refine (hS.cover (Nat.mul_pos (by norm_num) (Nat.succ_pos _)) (fun c => e ∈ bad c) (fun s hs hb => g2 ⟨g3, g1, s, hs, hb⟩) hx).trans (le_of_eq ?_)
    rw [Finset.filter_image, Finset.card_image_of_injective _ ringAt_injective, Finset.filter_filter]

/-- **P557, Gap3.** -/
theorem Gap3_of : CriticalFK.P557.Gap3 := by
  have hcl : closure (points ringWindow) ⊆ Metric.closedBall 0 3 := closure_minimal (fun y hy => by
    have : 1 / 2 < ‖y‖ ∧ ‖y‖ < 3 := hy
    exact mem_closedBall_zero_iff.2 this.2.le) Metric.isClosed_closedBall
  obtain ⟨q₀, q, L, hq₀, hq, H⟩ := exists_fix_uniform (g := ringGeometry) (U := ringWindow) (cat := cat0) (draw := draw0) (R := 4) (α := 1)
    ringGeometry_valid (hcl.trans (Metric.closedBall_subset_ball (by norm_num))) rfl
    ((isCompact_closedBall (0 : ℂ) 3).of_isClosed_subset isClosed_closure hcl) one_pos cat0_measurable (fun _ _ => measurable_fst)
    (ae_of_all _ fun f => ⟨Nat.one_pos, fun j hj => by
        have : j = 0 := Nat.lt_one_iff.1 hj
        subst this; exact one_pos, fun j hj => ite_eq_right (Nat.one_le_iff_ne_zero.1 hj), by
        change ∑ j ∈ Finset.range 1, (if j = 0 then (1 : ℝ≥0∞) else 0) = 1
        simp, fun a ha b hb _ => (Nat.lt_one_iff.1 ha).trans (Nat.lt_one_iff.1 hb).symm⟩)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hlog := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hx : 0 < bb q / (2 * mm0 q) := by
    have : (0 : ℝ) < mm0 q := by exact_mod_cast (Nat.mul_pos (by norm_num) (Nat.succ_pos q) : 0 < mm0 q)
    positivity
  obtain ⟨p, hp⟩ := exists_nat_ge ((25 + M0 L : ℝ) / (bb q / (2 * mm0 q)))
  rw [div_le_iff₀ hx] at hp
  refine ⟨q₀ / 2 ^ p, bb q / 2, Real.log 2 / 9, M0 L, by positivity, by positivity, by positivity, ?_⟩
  intro K hK Z _ P _ f bad B hf hac hB hm _ hprod
  obtain ⟨r, hr⟩ := hK.1.isBounded.exists_norm_le
  obtain ⟨F, h1, h2, h3⟩ := H (max r 0) (le_max_right _ _)
  have := rings_ae F (p := p) (by rw [h2, h3]; exact hp) hK (fun x hx => (hr x hx).trans (le_max_left _ _)) (le_max_right _ _) hf hac
    (fun i => (hB i).1) (by rw [h1]; exact hm) hprod
  rw [h2, h3] at this
  exact this

end CriticalFK.P1601

#print axioms CriticalFK.P1601.Gap3_of
