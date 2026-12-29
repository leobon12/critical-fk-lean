import CriticalFK.P348Pair

/-! P1876: one compartment. Given the fields outside a small disk a local test of the pair succeeds at one of the heights of the
grid with a probability which is bounded below by a function of its mean in the reference place. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1876
open MoT.S03S2 LQGMetric S10 S15 P348

theorem reg_cancel {W : Window} {g : ℂ → ℝ} (hg : ContinuousOn g (points W)) (k : Fld W) :
    k + regular W (fun z => -g z) + regular W g = k := by
  have h : regular W (fun z => -g z) + regular W g = regular W fun z => -g z + g z := reg_add' (f := fun z => -g z) hg.neg hg
  rw [add_assoc, h]
  simp only [neg_add_cancel]
  rw [Lib.N25_2.regular_zero, add_zero]

theorem sq_le_one {x : ℝ≥0∞} (h : x ≤ 1) : x ^ 2 ≤ x := by
  rw [sq]; exact mul_le_of_le_one_right' h

/-- **Lower bound for the pair**: the mean of a local test after a shift by harmonic functions. -/
theorem pair_low {r : ℝ} (hr : 0 < r) {V : Window} (hV : IsCompact (closure (points V)))
    (hVr : closure (points V) ⊆ points (Dk r)) : ∃ κ : ℝ, 0 < κ ∧ κ < r ∧ ∀ C : ℝ, ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ g g' : ℂ → ℝ,
      InnerProductSpace.HarmonicOnNhd g (points (Dk r)) → InnerProductSpace.HarmonicOnNhd g' (points (Dk r)) →
      (∀ z : ℂ, ‖z‖ ≤ κ → |g z| ≤ C) → (∀ z : ℂ, ‖z‖ ≤ κ → |g' z - g' 0| ≤ C) →
      ∀ χ : LocalPair V → ℝ≥0∞, Measurable χ → (∀ x, χ x ≤ 1) →
      (∫⁻ p, χ (readPair V p) ∂(S01.diskLaw 0 r).prod (S01.diskLaw 0 r)) ^ 2 ≤
        B * ∫⁻ p, χ (restrictField V p.1 + regular V g, reduceField commonPeriod (restrictField V p.2 + regular V g'))
          ∂(S01.diskLaw 0 r).prod (S01.diskLaw 0 r) := by
  obtain ⟨κ, hκ0, hκr, H0⟩ := shift_bound hr hV hVr
  refine ⟨κ, hκ0, hκr, fun C => ?_⟩
  obtain ⟨B, hB, H⟩ := H0 (C + commonPeriod)
  refine ⟨B * B, ENNReal.mul_ne_top hB hB, fun g g' hg hg' hgC hgC' χ mχ hχ => ?_⟩
  have hP := P53.disk_probability 0 hr
  have h0 := commonPeriod_pos
  have hVs : V ≤ Dk r := subset_closure.trans hVr
  have mR : Measurable (restrictField (U := Dk r) V) := Lib.N2_3R.measurable_restrictField hVs
  have mr : Measurable (reduceField (U := V) commonPeriod) := Lib.N21_2Fin.measurable_reduce _
  -- the second shift is made bounded by whole periods
  set n : ℤ := ⌊g' 0 / commonPeriod⌋
  set g₁ : ℂ → ℝ := fun z => g' z + -(n * commonPeriod) with hg₁
  have hg₁h : InnerProductSpace.HarmonicOnNhd g₁ (points (Dk r)) := fun z hz =>
    (hg' z hz).add (InnerProductSpace.harmonicAt_const _)
  have hg₁C : ∀ z : ℂ, ‖z‖ ≤ κ → |g₁ z| ≤ C + commonPeriod := fun z hz => by
    have h1 := hgC' z hz
    have h2 := Int.floor_le (g' 0 / commonPeriod)
    have h3 := Int.lt_floor_add_one (g' 0 / commonPeriod)
    rw [le_div_iff₀ h0] at h2
    rw [div_lt_iff₀ h0] at h3
    rw [abs_le] at h1 ⊢
    simp only [hg₁]
    constructor <;> nlinarith
  have c0 : ContinuousOn g (points V) := (harm_cont hg).mono hVs
  have c1 : ContinuousOn g₁ (points V) := (harm_cont hg₁h).mono hVs
  have e1 : ∀ k : Fld V, reduceField commonPeriod (k + regular V g') = reduceField commonPeriod (k + regular V g₁) := fun k => by
    rw [← reduce_per (k + regular V g₁) n]
    congr 1
    unfold shift
    rw [add_assoc, reg_add' c1 continuousOn_const]
    congr 2
    funext z; simp only [hg₁]; ring
  simp only [e1]
  -- one shift, removed
  have one : ∀ {u : ℂ → ℝ}, InnerProductSpace.HarmonicOnNhd u (points (Dk r)) → (∀ z : ℂ, ‖z‖ ≤ κ → |u z| ≤ C + commonPeriod) →
      ∀ f : Fld V → ℝ≥0∞, Measurable f → (∀ k, f k ≤ 1) → (∫⁻ h, f (restrictField V h) ∂S01.diskLaw 0 r) ^ 2 ≤
        B * ∫⁻ h, f (restrictField V h + regular V u) ∂S01.diskLaw 0 r := fun {u} hu huC f mf hf => by
    have hn : InnerProductSpace.HarmonicOnNhd (fun z => -u z) (points (Dk r)) := hu.neg
    have h1 := H (fun z => -u z) hn (fun z hz => by rw [abs_neg]; exact huC z hz) (fun k => f (k + regular V u))
      (mf.comp (Lib.N25_2.measurable_add_fld _))
    simp only [reg_cancel ((harm_cont hu).mono hVs)] at h1
    exact h1.trans (mul_le_mul' le_rfl (lintegral_mono fun h => sq_le_one (hf _)))
  let F : Fld V → ℝ≥0∞ := fun k => ∫⁻ a, χ (restrictField V a, reduceField commonPeriod k) ∂S01.diskLaw 0 r
  let G : Fld V → ℝ≥0∞ := fun k => ∫⁻ a, χ (restrictField V a + regular V g, reduceField commonPeriod k) ∂S01.diskLaw 0 r
  have m1 : Measurable fun q : Fld V × Fld (Dk r) => χ (restrictField V q.2, reduceField commonPeriod q.1) :=
    mχ.comp ((mR.comp measurable_snd).prodMk (mr.comp measurable_fst))
  have m2 : Measurable fun q : Fld V × Fld (Dk r) => χ (restrictField V q.2 + regular V g, reduceField commonPeriod q.1) :=
    mχ.comp (((Lib.N25_2.measurable_add_fld (regular V g)).comp (mR.comp measurable_snd)).prodMk (mr.comp measurable_fst))
  have mF : Measurable F := m1.lintegral_prod_right'
  have mG : Measurable G := m2.lintegral_prod_right'
  have hF1 : ∀ k, F k ≤ 1 := fun k => (lintegral_mono fun a => hχ _).trans (by simp)
  have hFG : ∀ k, F k ^ 2 ≤ B * G k := fun k =>
    one hg (fun z hz => (hgC z hz).trans (by linarith)) (fun u => χ (u, reduceField commonPeriod k))
      (mχ.comp (measurable_id.prodMk measurable_const)) fun u => hχ _
  have i1 : ∫⁻ p, χ (readPair V p) ∂(S01.diskLaw 0 r).prod (S01.diskLaw 0 r) = ∫⁻ b, F (restrictField V b) ∂S01.diskLaw 0 r := by
    have mp : Measurable fun p : Fld (Dk r) × Fld (Dk r) => χ (readPair V p) :=
      mχ.comp ((mR.comp measurable_fst).prodMk (mr.comp (mR.comp measurable_snd)))
    rw [lintegral_prod_symm _ mp.aemeasurable]; rfl
  have i2 : ∫⁻ p, χ (restrictField V p.1 + regular V g, reduceField commonPeriod (restrictField V p.2 + regular V g₁))
      ∂(S01.diskLaw 0 r).prod (S01.diskLaw 0 r) = ∫⁻ b, G (restrictField V b + regular V g₁) ∂S01.diskLaw 0 r := by
    have mp : Measurable fun p : Fld (Dk r) × Fld (Dk r) =>
        χ (restrictField V p.1 + regular V g, reduceField commonPeriod (restrictField V p.2 + regular V g₁)) :=
      mχ.comp (((Lib.N25_2.measurable_add_fld (regular V g)).comp (mR.comp measurable_fst)).prodMk
        (mr.comp ((Lib.N25_2.measurable_add_fld (regular V g₁)).comp (mR.comp measurable_snd))))
    rw [lintegral_prod_symm _ mp.aemeasurable]
  rw [i1, i2]
  -- the second field
  have hn : InnerProductSpace.HarmonicOnNhd (fun z => -g₁ z) (points (Dk r)) := hg₁h.neg
  have h1 := H (fun z => -g₁ z) hn (fun z hz => by rw [abs_neg]; exact hg₁C z hz) (fun k => F (k + regular V g₁))
    (mF.comp (Lib.N25_2.measurable_add_fld _))
  simp only [reg_cancel c1] at h1
  refine h1.trans ?_
  rw [mul_assoc]
  refine mul_le_mul' le_rfl ?_
  have mG' : Measurable fun b : Fld (Dk r) => G (restrictField V b + regular V g₁) :=
    mG.comp ((Lib.N25_2.measurable_add_fld (regular V g₁)).comp mR)
  rw [← lintegral_const_mul _ mG']
  exact lintegral_mono fun b => hFG _

/-- The pair read at the place v, scale s, with the height t. -/
def rd (N : Window) (v : ℂ) (s t : ℝ) {D : Window} (p : Fld D × Fld D) : LocalPair N :=
  (shift (MoT.S03F1.comp N (aff v s) p.1) t, reduceField commonPeriod (MoT.S03F1.comp N (aff v s) p.2))

theorem measurable_rd {N D : Window} {v : ℂ} {s t : ℝ} (h : MoT.Conf (aff v s) N D) : Measurable (rd N v s t (D := D)) :=
  ((Lib.N25_2.measurable_add_fld _).comp ((MoT.S03F1.measurable_comp h).comp measurable_fst)).prodMk
    ((Lib.N21_2Fin.measurable_reduce _).comp ((MoT.S03F1.measurable_comp h).comp measurable_snd))

/-- No success at any height of the grid. -/
def fail (N : Window) (χ : LocalPair N → ℝ≥0∞) (v : ℂ) (s t : ℝ) (H : Finset ℚ) {D : Window} (p : Fld D × Fld D) : ℝ≥0∞ :=
  ∏ b ∈ H, (1 - χ (rd N v s (t + b) p))

theorem measurable_fail {N D : Window} {χ : LocalPair N → ℝ≥0∞} (mχ : Measurable χ) {v : ℂ} {s t : ℝ} {H : Finset ℚ}
    (h : MoT.Conf (aff v s) N D) : Measurable (fail N χ v s t H (D := D)) :=
  Finset.measurable_prod _ fun _ _ => measurable_const.sub (mχ.comp (measurable_rd h))

theorem fail_le {N D : Window} {χ : LocalPair N → ℝ≥0∞} {v : ℂ} {s t : ℝ} {H : Finset ℚ} (p : Fld D × Fld D) :
    fail N χ v s t H p ≤ 1 := Finset.prod_le_one fun _ _ => tsub_le_self

/-- **One compartment.** ψ does not see the fields in the disk; `bad` holds the samples with a large harmonic part. -/
theorem step {N : Window} {R r κ s : ℝ} (hR : 0 < R) (hr : 0 < r) (hκ : 0 < κ) (hN : N ≤ Dk r) (hs : 0 < s) {v : ℂ}
    (hsub : S01.diskWindow v (s * r) ≤ Dk R) {M : ℝ → ℝ≥0∞} {w : Fld (Dk R) → Fld (Dk R)} {i : Fld (Dk R) → Fld (Dk r)}
    {Y : Fld (Dk R) → ℝ} (P : Patch R r κ v s M w i Y) {χ : LocalPair N → ℝ≥0∞} (mχ : Measurable χ) (hχ : ∀ x, χ x ≤ 1)
    {p' C T t : ℝ} (hp0 : 0 ≤ p') (hp1 : p' ≤ 1)
    (low : ∀ g g' : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd g (points (Dk r)) → InnerProductSpace.HarmonicOnNhd g' (points (Dk r)) →
      (∀ z : ℂ, ‖z‖ ≤ κ → |g z| ≤ C + 1) → (∀ z : ℂ, ‖z‖ ≤ κ → |g' z - g' 0| ≤ C + 1) →
      ENNReal.ofReal p' ≤ ∫⁻ q, χ (restrictField N q.1 + regular N g, reduceField commonPeriod (restrictField N q.2 + regular N g'))
          ∂(S01.diskLaw 0 r).prod (S01.diskLaw 0 r))
    {H : Finset ℚ} (hH : ∀ x : ℝ, |x| ≤ T → ∃ b ∈ H, |x + (t + b)| ≤ 1)
    {δ : ℝ≥0∞} (hosc : S01.diskLaw 0 R {h | ¬ ∀ g : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd g (points (Dk r)) →
        MoT.S03F1.comp (Dk r) (aff v s) (w h) = regular (Dk r) g → ∀ z : ℂ, ‖z‖ ≤ κ → |g z - g 0| ≤ C} ≤ δ)
    (hT : S01.diskLaw 0 R {h | T < Y (w h)} ≤ δ)
    {ψ : Fld (Dk R) × Fld (Dk R) → ℝ≥0∞} (mψ : Measurable ψ) (hψ : ∀ p, ψ p ≤ 1)
    (hψw : ∀ᵐ p ∂(S01.diskLaw 0 R).prod (S01.diskLaw 0 R), ψ (w p.1, w p.2) = ψ p) :
    ∫⁻ p, ψ p * fail N χ v s t H p ∂(S01.diskLaw 0 R).prod (S01.diskLaw 0 R) ≤
      ENNReal.ofReal (1 - p') * ∫⁻ p, ψ p ∂(S01.diskLaw 0 R).prod (S01.diskLaw 0 R) + ENNReal.ofReal p' * (δ + δ + δ) := by
  have hP := P53.disk_probability 0 hR
  have hP' := P53.disk_probability 0 hr
  have hcD : MoT.Conf (aff v s) (Dk r) (Dk R) := conf_to hs hsub
  have hcN : MoT.Conf (aff v s) N (Dk R) := conf_mono hcD hN
  have mR : Measurable (restrictField (U := Dk r) N) := Lib.N2_3R.measurable_restrictField hN
  have mr : Measurable (reduceField (U := N) commonPeriod) := Lib.N21_2Fin.measurable_reduce _
  have mc := MoT.S03F1.measurable_comp hcN
  set Q := (S01.diskLaw 0 R).prod (S01.diskLaw 0 R) with hQ
  set q₀ := (S01.diskLaw 0 r).prod (S01.diskLaw 0 r) with hq₀
  let rf : ℚ → (Fld (Dk R) × Fld (Dk R)) × (Fld (Dk r) × Fld (Dk r)) → LocalPair N := fun b q =>
    (shift (MoT.S03F1.comp N (aff v s) q.1.1 + restrictField N q.2.1) (t + b),
      reduceField commonPeriod (MoT.S03F1.comp N (aff v s) q.1.2 + restrictField N q.2.2))
  let F : (Fld (Dk R) × Fld (Dk R)) × (Fld (Dk r) × Fld (Dk r)) → ℝ≥0∞ := fun q => ∏ b ∈ H, (1 - χ (rf b q))
  have mrf : ∀ b, Measurable (rf b) := fun b =>
    ((Lib.N25_2.measurable_add_fld _).comp (meas_add (mc.comp (measurable_fst.comp measurable_fst)) (mR.comp (measurable_fst.comp measurable_snd)))).prodMk
      (mr.comp (meas_add (mc.comp (measurable_snd.comp measurable_fst)) (mR.comp (measurable_snd.comp measurable_snd))))
  have mF : Measurable F := Finset.measurable_prod _ fun b _ => measurable_const.sub (mχ.comp (mrf b))
  have hF1 : ∀ q, F q ≤ 1 := fun q => Finset.prod_le_one fun _ _ => tsub_le_self
  have hF : ∀ p : Fld (Dk R) × Fld (Dk R), fail N χ v s t H p = F ((w p.1, w p.2), (i p.1, i p.2)) := fun p => by
    have e : ∀ h : Fld (Dk R), MoT.S03F1.comp N (aff v s) h = MoT.S03F1.comp N (aff v s) (w h) + restrictField N (i h) := fun h => by
      rw [← rest_comp hcD hN h, P.split h, rest_add hN, rest_comp hcD hN]
    simp only [fail, F, rf, rd]
    rw [e p.1, e p.2]
  have hlaw : Q.map (fun p => ((w p.1, w p.2), (i p.1, i p.2))) =
      (((S01.diskLaw 0 R).map w).prod ((S01.diskLaw 0 R).map w)).prod q₀ := by
    have : IsProbabilityMeasure ((S01.diskLaw 0 R).map w) := (Measure.isProbabilityMeasure_map_iff P.mw.aemeasurable).2 inferInstance
    exact split_prod P.mw P.mi P.mw P.mi P.law P.law
  have mw2 : Measurable fun p : Fld (Dk R) × Fld (Dk R) => (w p.1, w p.2) :=
    (P.mw.comp measurable_fst).prodMk (P.mw.comp measurable_snd)
  have mi2 : Measurable fun p : Fld (Dk R) × Fld (Dk R) => (i p.1, i p.2) :=
    (P.mi.comp measurable_fst).prodMk (P.mi.comp measurable_snd)
  have hmw : ((S01.diskLaw 0 R).map w).prod ((S01.diskLaw 0 R).map w) = Q.map fun p => (w p.1, w p.2) :=
    Measure.map_prod_map _ _ P.mw P.mw
  let φ : Fld (Dk R) × Fld (Dk R) → ℝ≥0∞ := fun a => ∫⁻ q, F (a, q) ∂q₀
  have mφ : Measurable φ := mF.lintegral_prod_right'
  have hφ1 : ∀ a, φ a ≤ 1 := fun a => (lintegral_mono fun q => hF1 _).trans (by simp)
  -- conditioning on the outside
  have main : ∫⁻ p, ψ p * fail N χ v s t H p ∂Q = ∫⁻ p, ψ p * φ (w p.1, w p.2) ∂Q := by
    have mG : Measurable fun q : (Fld (Dk R) × Fld (Dk R)) × (Fld (Dk r) × Fld (Dk r)) => ψ q.1 * F q := (mψ.comp measurable_fst).mul mF
    calc ∫⁻ p, ψ p * fail N χ v s t H p ∂Q = ∫⁻ p, ψ (w p.1, w p.2) * F ((w p.1, w p.2), (i p.1, i p.2)) ∂Q :=
          lintegral_congr_ae (hψw.mono fun p hp => by simp only [hF, hp])
      _ = ∫⁻ q, ψ q.1 * F q ∂Q.map (fun p => ((w p.1, w p.2), (i p.1, i p.2))) := (lintegral_map mG (mw2.prodMk mi2)).symm
      _ = ∫⁻ a, ψ a * φ a ∂Q.map (fun p => (w p.1, w p.2)) := by
          have : IsProbabilityMeasure ((S01.diskLaw 0 R).map w) := (Measure.isProbabilityMeasure_map_iff P.mw.aemeasurable).2 inferInstance
          rw [hlaw, lintegral_prod _ mG.aemeasurable, hmw]
          refine lintegral_congr fun a => ?_
          have ma : Measurable fun q => F (a, q) := mF.comp measurable_prodMk_left
          change ∫⁻ q, ψ a * F (a, q) ∂q₀ = _
          exact lintegral_const_mul _ ma
      _ = ∫⁻ p, ψ (w p.1, w p.2) * φ (w p.1, w p.2) ∂Q := lintegral_map (mψ.mul mφ) mw2
      _ = _ := lintegral_congr_ae (hψw.mono fun p hp => by simp only [hp])
  -- the bad samples
  let O : Set (Fld (Dk R)) := {h | ¬ ∀ g : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd g (points (Dk r)) →
        MoT.S03F1.comp (Dk r) (aff v s) (w h) = regular (Dk r) g → ∀ z : ℂ, ‖z‖ ≤ κ → |g z - g 0| ≤ C}
  let bad : Set (Fld (Dk R) × Fld (Dk R)) := (Prod.fst ⁻¹' O ∪ Prod.snd ⁻¹' O) ∪ Prod.fst ⁻¹' {h | T < Y (w h)}
  have hbad : Q bad ≤ δ + δ + δ := by
    have l : ∀ A : Set (Fld (Dk R)), S01.diskLaw 0 R A ≤ δ → Q (Prod.fst ⁻¹' A) ≤ δ ∧ Q (Prod.snd ⁻¹' A) ≤ δ := fun A hA => by
      have e1 : Q (toMeasurable (S01.diskLaw 0 R) A ×ˢ univ) ≤ δ := by
        rw [hQ, Measure.prod_prod, measure_univ, mul_one, measure_toMeasurable]; exact hA
      have e2 : Q (univ ×ˢ toMeasurable (S01.diskLaw 0 R) A) ≤ δ := by
        rw [hQ, Measure.prod_prod, measure_univ, one_mul, measure_toMeasurable]; exact hA
      exact ⟨(measure_mono fun p hp => mem_prod.2 ⟨subset_toMeasurable _ _ hp, mem_univ _⟩).trans e1,
        (measure_mono fun p hp => mem_prod.2 ⟨mem_univ _, subset_toMeasurable _ _ hp⟩).trans e2⟩
    exact (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add (l _ hosc).1 (l _ hosc).2)) (l _ hT).1)
  have key : ∀ᵐ p ∂Q, φ (w p.1, w p.2) ≤ ENNReal.ofReal (1 - p') + ENNReal.ofReal p' * (toMeasurable Q bad).indicator 1 p := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae P.harm, Measure.quasiMeasurePreserving_snd.ae P.harm]
      with p ⟨g, hg, hgr, hgY⟩ ⟨g', hg', hgr', _⟩
    by_cases hb : p ∈ bad
    · rw [indicator_of_mem (subset_toMeasurable _ _ hb), Pi.one_apply, mul_one, ← ENNReal.ofReal_add (by linarith) hp0, sub_add_cancel,
        ENNReal.ofReal_one]
      exact hφ1 _
    · refine le_trans ?_ le_self_add
      have b1 : p.1 ∉ O := fun h => hb (Or.inl (Or.inl h))
      have b2 : p.2 ∉ O := fun h => hb (Or.inl (Or.inr h))
      have b3 : Y (w p.1) ≤ T := not_lt.1 fun h => hb (Or.inr h)
      have o1 := not_not.1 b1 g hg hgr
      have o2 := not_not.1 b2 g' hg' hgr'
      have g0 : |g 0| ≤ T := (hgY 0 (by rw [norm_zero]; exact hκ.le)).trans b3
      obtain ⟨b, hbH, hb1⟩ := hH (g 0) g0
      have h1 := low (fun z => g z + (t + b)) g' (fun z hz => (hg z hz).add (InnerProductSpace.harmonicAt_const _)) hg'
        (fun z hz => by
          have a1 := o1 z hz
          rw [abs_le] at a1 hb1 ⊢
          constructor <;> linarith [a1.1, a1.2, hb1.1, hb1.2])
        (fun z hz => (o2 z hz).trans (by linarith))
      have e3 : ∀ q : Fld (Dk r) × Fld (Dk r), rf b ((w p.1, w p.2), q) = (restrictField N q.1 + regular N (fun z => g z + (t + b)),
          reduceField commonPeriod (restrictField N q.2 + regular N g')) := fun q => by
        have a1 : ∀ {T₀ : Fld (Dk R)} {u : ℂ → ℝ}, InnerProductSpace.HarmonicOnNhd u (points (Dk r)) →
            MoT.S03F1.comp (Dk r) (aff v s) T₀ = regular (Dk r) u → MoT.S03F1.comp N (aff v s) T₀ = regular N u := fun hu h => by
          rw [← rest_comp hcD hN, h, rest_reg hN (loc_cont (harm_cont hu))]
        refine Prod.ext ?_ ?_
        · change shift (MoT.S03F1.comp N (aff v s) (w p.1) + restrictField N q.1) (t + b) = _
          rw [a1 hg hgr, add_comm (regular N g)]
          unfold shift
          rw [add_assoc, reg_add' ((harm_cont hg).mono hN) continuousOn_const]
        · change reduceField commonPeriod (MoT.S03F1.comp N (aff v s) (w p.2) + restrictField N q.2) = _
          rw [a1 hg' hgr', add_comm (regular N g')]
      have mb : Measurable fun q : Fld (Dk r) × Fld (Dk r) => χ (rf b ((w p.1, w p.2), q)) := mχ.comp ((mrf b).comp measurable_prodMk_left)
      calc φ (w p.1, w p.2) ≤ ∫⁻ q, (1 - χ (rf b ((w p.1, w p.2), q))) ∂q₀ := lintegral_mono fun q => by
            change ∏ b ∈ H, (1 - χ (rf b ((w p.1, w p.2), q))) ≤ _
            rw [← Finset.mul_prod_erase H _ hbH]
            exact mul_le_of_le_one_right' (Finset.prod_le_one fun _ _ => tsub_le_self)
        _ ≤ 1 - ∫⁻ q, χ (rf b ((w p.1, w p.2), q)) ∂q₀ := by
            have hle : ∫⁻ q, χ (rf b ((w p.1, w p.2), q)) ∂q₀ ≤ 1 := (lintegral_mono fun q => hχ _).trans (by simp)
            rw [lintegral_sub mb (ne_top_of_le_ne_top ENNReal.one_ne_top hle) (ae_of_all _ fun q => hχ _), lintegral_const,
              measure_univ, mul_one]
        _ ≤ ENNReal.ofReal (1 - p') := by
            rw [ENNReal.ofReal_sub _ hp0, ENNReal.ofReal_one]
            refine tsub_le_tsub_left ?_ _
            simp only [e3]; exact h1
  rw [main]
  calc ∫⁻ p, ψ p * φ (w p.1, w p.2) ∂Q ≤ ∫⁻ p, (ENNReal.ofReal (1 - p') * ψ p + ENNReal.ofReal p' * (toMeasurable Q bad).indicator 1 p) ∂Q := by
        refine lintegral_mono_ae (key.mono fun p hp => (mul_le_mul' le_rfl hp).trans ?_)
        rw [mul_add, mul_comm (ψ p)]
        exact add_le_add le_rfl (mul_le_of_le_one_left' (hψ p))
    _ = ENNReal.ofReal (1 - p') * ∫⁻ p, ψ p ∂Q + ENNReal.ofReal p' * Q bad := by
        have mI : Measurable ((toMeasurable Q bad).indicator (1 : Fld (Dk R) × Fld (Dk R) → ℝ≥0∞)) :=
          measurable_one.indicator (measurableSet_toMeasurable _ _)
        rw [lintegral_add_left (mψ.const_mul _), lintegral_const_mul _ mψ, lintegral_const_mul _ mI,
          lintegral_indicator_one (measurableSet_toMeasurable _ _), measure_toMeasurable]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul' le_rfl hbad)

end CriticalFK.P1876
#print axioms CriticalFK.P1876.step
