import CriticalFK.P860Tel
import CriticalFK.P860Visit
import CriticalFK.P860Disc
import IGBlueprint.Lib.N29_7FinGrad

/-!
# P860: the deterministic count

If `∫_R (1 + |G'|²) S < ∞` for a function `S` which bounds the weights at all visits, then disjoint time intervals over which the
curve `φ = G ∘ γ` moves by `D` near the point `X` are at most `C D^{-127/64}` in number.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric QuantumZipper QuantumZipper.RS QuantumZipper.CA QuantumZipper.CA.Koebe CriticalFK.P302
open scoped ENNReal

namespace CriticalFK.P860

theorem sum_lintegral_le {ι : Type*} {α : Type*} [MeasurableSpace α] (μ : Measure α) (F : Finset ι) (f : ι → α → ℝ≥0∞) :
    ∑ i ∈ F, ∫⁻ a, f i a ∂μ ≤ ∫⁻ a, ∑ i ∈ F, f i a ∂μ := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

/-- **One level.** -/
theorem level_count {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {N : ℕ} (hol : Hol W N) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 8)
    {C₁ : ℝ} (hC₁ : 0 < C₁) : ∃ C : ℝ, 0 < C ∧ ∀ (G : ℂ → ℂ), DifferentiableOn ℂ G H → InjOn G H → ∀ (R : Set ℂ) (S : ℂ → ℝ≥0∞) (m : ℕ),
      2 ≤ m → (∀ w ∈ R, 0 < w.im → ∀ s ∈ Icc (0 : ℝ) N, (∃ u, IsForwardSol W w s u) → ‖fwdMap W s w - ym m * Complex.I‖ ≤ ym m / 8 →
        ENNReal.ofReal (crw W s w) ≤ ENNReal.ofReal (C₁ * ym m ^ (1 / 32 : ℝ)) * S w) →
      ∀ (F : Finset ℕ) (σ : ℕ → ℝ), (∀ k ∈ F, σ k ∈ Icc (0 : ℝ) N ∧ |(k : ℝ) * (1 / 4 : ℝ) ^ m - σ k| ≤ (1 / 4 : ℝ) ^ m ∧
        dsc W θ (σ k) (ym m) ⊆ R) →
        ∑ k ∈ F, ENNReal.ofReal (sizG G W (σ k) (ym m) ^ (127 / 64 : ℝ)) ≤
          ENNReal.ofReal (C * ym m ^ (3 / 128 : ℝ)) * ∫⁻ w in R, (1 + ‖deriv G w‖ₑ ^ 2) * S w := by
  classical
  obtain ⟨c, hc, hdw⟩ := disc_weight hθ hθ1
  obtain ⟨Cv, hCv, hcard⟩ := card_visits hW hol
  refine ⟨c⁻¹ * (Cv * C₁), by positivity, fun G hGd hGi R S m hm hS F σ hF => ?_⟩
  set y := ym m with hy
  have hy0 : 0 < y := ym_pos m
  have hpt : ∀ w, ∑ k ∈ F, (dsc W θ (σ k) y).indicator (fun w => (1 + ‖deriv G w‖ₑ ^ 2) * ENNReal.ofReal (crw W (σ k) w)) w ≤
      ENNReal.ofReal (Cv * C₁ * y ^ (3 / 128 : ℝ)) * R.indicator (fun w => (1 + ‖deriv G w‖ₑ ^ 2) * S w) w := by
    intro w
    simp only [Set.indicator_apply]
    rw [← Finset.sum_filter]
    set F' := F.filter fun k => w ∈ dsc W θ (σ k) y with hF'
    rcases F'.eq_empty_or_nonempty with h0 | ⟨k₀, hk₀⟩
    · rw [h0]; simp
    have hvis : ∀ k ∈ F', σ k ∈ Icc (0 : ℝ) N ∧ |(k : ℝ) * (1 / 4 : ℝ) ^ m - σ k| ≤ (1 / 4 : ℝ) ^ m ∧
        0 < w.im ∧ (∃ u, IsForwardSol W w (σ k) u) ∧ ‖fwdMap W (σ k) w - y * Complex.I‖ ≤ y / 8 := fun k hk => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
      exact ⟨(hF k h1).1, (hF k h1).2.1, dsc_visit hW hW0 (hF k h1).1.1 hθ1 hy0 h2⟩
    have hwR : w ∈ R := by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk₀
      exact (hF k₀ h1).2.2 h2
    rw [if_pos hwR]
    have h1 := hcard m hm w (hvis k₀ hk₀).2.2.1 F' σ fun k hk => ⟨(hvis k hk).1, (hvis k hk).2.1, (hvis k hk).2.2.2⟩
    calc ∑ k ∈ F', (1 + ‖deriv G w‖ₑ ^ 2) * ENNReal.ofReal (crw W (σ k) w)
        ≤ ∑ _k ∈ F', (1 + ‖deriv G w‖ₑ ^ 2) * (ENNReal.ofReal (C₁ * y ^ (1 / 32 : ℝ)) * S w) := by
          refine Finset.sum_le_sum fun k hk => ?_
          gcongr
          exact hS w hwR (hvis k hk).2.2.1 _ (hvis k hk).1 (hvis k hk).2.2.2.1 (hvis k hk).2.2.2.2
      _ = ENNReal.ofReal (F'.card : ℝ) * ENNReal.ofReal (C₁ * y ^ (1 / 32 : ℝ)) * ((1 + ‖deriv G w‖ₑ ^ 2) * S w) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_natCast]; ring
      _ ≤ ENNReal.ofReal (Cv * y ^ (-(1 / 128) : ℝ)) * ENNReal.ofReal (C₁ * y ^ (1 / 32 : ℝ)) * ((1 + ‖deriv G w‖ₑ ^ 2) * S w) := by
          gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 2
          have e : y ^ (3 / 128 : ℝ) = y ^ (-(1 / 128) : ℝ) * y ^ (1 / 32 : ℝ) := by rw [← Real.rpow_add hy0]; norm_num
          rw [e]; ring
  have hsum : ∑ k ∈ F, ENNReal.ofReal (c * sizG G W (σ k) y ^ (127 / 64 : ℝ)) ≤
      ENNReal.ofReal (Cv * C₁ * y ^ (3 / 128 : ℝ)) * ∫⁻ w in R, (1 + ‖deriv G w‖ₑ ^ 2) * S w := by
    calc _ ≤ ∑ k ∈ F, ∫⁻ w in R, (dsc W θ (σ k) y).indicator (fun w => (1 + ‖deriv G w‖ₑ ^ 2) * ENNReal.ofReal (crw W (σ k) w)) w := by
          refine Finset.sum_le_sum fun k hk => ?_
          obtain ⟨h1, h2, h3⟩ := hF k hk
          have hmE := measurableSet_dsc (θ := θ) hW hW0 h1.1 hθ1 hy0
          rw [lintegral_indicator hmE, Measure.restrict_restrict hmE, inter_eq_left.2 h3]
          exact hdw G hGd hGi W hW hW0 _ y h1.1 hy0
      _ ≤ ∫⁻ w in R, ∑ k ∈ F, (dsc W θ (σ k) y).indicator (fun w => (1 + ‖deriv G w‖ₑ ^ 2) * ENNReal.ofReal (crw W (σ k) w)) w :=
          sum_lintegral_le _ _ _
      _ ≤ ∫⁻ w in R, ENNReal.ofReal (Cv * C₁ * y ^ (3 / 128 : ℝ)) * R.indicator (fun w => (1 + ‖deriv G w‖ₑ ^ 2) * S w) w :=
          lintegral_mono fun w => hpt w
      _ = ENNReal.ofReal (Cv * C₁ * y ^ (3 / 128 : ℝ)) * ∫⁻ w in R, R.indicator (fun w => (1 + ‖deriv G w‖ₑ ^ 2) * S w) w :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by
          gcongr with w
          exact Set.indicator_le_self _ _ _
  have hsz : ∀ k ∈ F, ENNReal.ofReal (sizG G W (σ k) y ^ (127 / 64 : ℝ)) =
      ENNReal.ofReal c⁻¹ * ENNReal.ofReal (c * sizG G W (σ k) y ^ (127 / 64 : ℝ)) := fun k _ => by
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel_left₀ hc.ne']
  rw [Finset.sum_congr rfl hsz, ← Finset.mul_sum]
  refine (mul_le_mul_right hsum _).trans (le_of_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2; ring

/-- The number of disjoint intervals with a point of a finite set. -/
theorem card_meet {n M : ℕ} {a b : Fin n → ℝ} (hdis : Pairwise fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))) (h : ℝ)
    (A : Finset (Fin n)) (hA : ∀ i ∈ A, ∃ k ∈ Finset.range M, (k : ℝ) * h ∈ Icc (a i) (b i)) : A.card ≤ M := by
  classical
  choose! k hk hk' using hA
  have h1 := Finset.card_le_card_of_injOn k hk (t := Finset.range M) (s := A) (fun i hi j hj hij => by
    by_contra hne
    exact Set.disjoint_left.1 (hdis hne) (hk' i hi) (hij ▸ hk' j hj))
  rwa [Finset.card_range] at h1

/-- **The deterministic count.** -/
theorem cnt_det {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {N : ℕ} (hol : Hol W N) {G : ℂ → ℂ} (hGd : DifferentiableOn ℂ G H)
    (hGi : InjOn G H) (hGm : MapsTo G H H) {φ : ℝ → ℂ} {X : ℂ} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hlim : ∀ t ∈ Icc (0 : ℝ) N, dist (φ t) X ≤ R₀ → Tendsto (fun m => tipG G W t (ym m)) atTop (𝓝 (φ t)))
    {R : Set ℂ} (hR : ∀ w ∈ H, dist (G w) X ≤ 3 * R₀ → w ∈ R) {S : ℂ → ℝ≥0∞} {m₁ : ℕ} {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hS : ∀ m ≥ m₁, ∀ w ∈ R, 0 < w.im → ∀ s ∈ Icc (0 : ℝ) N, (∃ u, IsForwardSol W w s u) →
      ‖fwdMap W s w - ym m * Complex.I‖ ≤ ym m / 8 → ENNReal.ofReal (crw W s w) ≤ ENNReal.ofReal (C₁ * ym m ^ (1 / 32 : ℝ)) * S w)
    (hI : ∫⁻ w in R, (1 + ‖deriv G w‖ₑ ^ 2) * S w ≠ ⊤) :
    ∃ C : ℝ, ∃ D₀ > (0 : ℝ), ∀ (n : ℕ) (a b : Fin n → ℝ) (D : ℝ), 0 < D → D < D₀ →
      (Pairwise fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))) →
      (∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ N ∧ (∀ t ∈ Icc (a i) (b i), dist (φ t) X ≤ R₀) ∧ D ≤ dist (φ (a i)) (φ (b i))) →
      (n : ℝ) ≤ C * D ^ (-(127 / 64) : ℝ) := by
  classical
  obtain ⟨β, hβ, hlarge⟩ := exists_largeG hGd hGi hW hW0 hol
  set K := koebeStepConst with hK
  have hK0 : 0 < K := by linarith [one_le_koebeStepConst]
  set M : ℝ := ‖X‖ + 2 * R₀ with hM
  have hM0 : 0 < M := by positivity
  set θ : ℝ := min (1 / 8) (R₀ / (K * M)) with hθd
  have hθ : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ1 : θ ≤ 1 / 8 := min_le_left _ _
  have hθ2 : θ * (K * M) ≤ R₀ := by
    have := min_le_right (1 / 8 : ℝ) (R₀ / (K * M))
    rwa [← hθd, le_div_iff₀ (by positivity)] at this
  obtain ⟨C, hC, hlev⟩ := level_count hW hW0 hol hθ hθ1 hC₁
  set I := (∫⁻ w in R, (1 + ‖deriv G w‖ₑ ^ 2) * S w).toReal with hId
  have hI0 : 0 ≤ I := ENNReal.toReal_nonneg
  set m₀ := max 2 m₁ with hm₀
  have hsm := summable_ym (s := 1 / 128) (by norm_num)
  set Sy := ∑' m, ym m ^ (1 / 128 : ℝ) with hSy
  have hSy0 : 0 ≤ Sy := tsum_nonneg fun m => Real.rpow_nonneg (ym_pos m).le _
  set q : ℝ := β ^ (127 / 64 : ℝ) with hq
  have hq0 : 0 < q := by positivity
  refine ⟨((N * 4 ^ m₀ + 1 : ℕ) : ℝ) + C * I / q * Sy, min R₀ 1, lt_min hR₀ one_pos, fun n a b D hD hD₀ hdis hab => ?_⟩
  have hDR : D ≤ R₀ := hD₀.le.trans (min_le_left _ _)
  have hD1 : D ≤ 1 := hD₀.le.trans (min_le_right _ _)
  set P₀ : Fin n → Prop := fun i => ∃ k ∈ Finset.range (N * 4 ^ m₀ + 1), (k : ℝ) * (1 / 4 : ℝ) ^ m₀ ∈ Icc (a i) (b i) with hP₀
  set A₀ := Finset.univ.filter P₀ with hA₀
  set A₁ := Finset.univ.filter fun i => ¬ P₀ i with hA₁
  have hcard : A₀.card + A₁.card = n := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) P₀
    rwa [Finset.card_univ, Fintype.card_fin] at this
  have hone : (1 : ℝ) ≤ D ^ (-(127 / 64) : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hD hD1 (by norm_num)
  have h0c : (A₀.card : ℝ) ≤ ((N * 4 ^ m₀ + 1 : ℕ) : ℝ) := by
    exact_mod_cast card_meet hdis _ A₀ fun i hi => (Finset.mem_filter.1 hi).2
  -- the other pieces
  have hg : ∀ i ∈ A₁, ∃ g : ℕ × ℕ, ∃ s : ℝ, m₀ ≤ g.1 ∧ (g.2 : ℝ) * (1 / 4 : ℝ) ^ g.1 ∈ Icc (a i) (b i) ∧ s ∈ Icc (a i) (b i) ∧
      |(g.2 : ℝ) * (1 / 4 : ℝ) ^ g.1 - s| ≤ (1 / 4 : ℝ) ^ g.1 ∧ β * D * ym g.1 ^ (1 / 128 : ℝ) ≤ sizG G W s (ym g.1) ∧
      dist (tipG G W s (ym g.1)) (φ s) ≤ D := by
    intro i hi
    obtain ⟨h1, h2, h3, h4, h5⟩ := hab i
    have hsub : Icc (a i) (b i) ⊆ Icc (0 : ℝ) N := Icc_subset_Icc h1 h3
    obtain ⟨m, hm, k, hk, s, hs, h6, h7, h8⟩ := hlarge φ (Icc (a i) (b i)) ordConnected_Icc hsub
      (fun t ht => hlim t (hsub ht) (h4 t ht)) m₀ (le_max_left _ _)
      (fun k hk hkJ => (Finset.mem_filter.1 hi).2 ⟨k, hk, hkJ⟩) D hD (a i) (left_mem_Icc.2 h2) (b i) (right_mem_Icc.2 h2) h5
    exact ⟨(m, k), s, hm, hk, hs, h6, h7, h8⟩
  choose! g s hg1 hg2 hs1 hs2 hs3 hs4 using hg
  have hginj : InjOn g (A₁ : Set (Fin n)) := by
    intro i hi j hj hij
    by_contra hne
    have h1 := hg2 i hi
    rw [hij] at h1
    exact Set.disjoint_left.1 (hdis hne) h1 (hg2 j hj)
  -- the time belonging to a mesh time
  set inv : ℕ × ℕ → Fin n → Prop := fun p i => i ∈ A₁ ∧ g i = p with hinv
  set σ : ℕ × ℕ → ℝ := fun p => if h : ∃ i, inv p i then s h.choose else 0 with hσ
  have hσg : ∀ i ∈ A₁, σ (g i) = s i := by
    intro i hi
    have h : ∃ j, inv (g i) j := ⟨i, hi, rfl⟩
    simp only [hσ, dif_pos h]
    congr 1
    exact hginj h.choose_spec.1 hi h.choose_spec.2
  set Ms := A₁.image fun i => (g i).1 with hMs
  set Fm : ℕ → Finset ℕ := fun m => (A₁.filter fun i => (g i).1 = m).image fun i => (g i).2 with hFm
  have hlevel : ∀ m ∈ Ms, ((A₁.filter fun i => (g i).1 = m).card : ℝ) * (q * D ^ (127 / 64 : ℝ)) ≤ C * I * ym m ^ (1 / 128 : ℝ) := by
    intro m hmM
    obtain ⟨i₀, hi₀, hm0⟩ := Finset.mem_image.1 hmM
    have hmm : m₀ ≤ m := by rw [← hm0]; exact hg1 i₀ hi₀
    have hy0 := ym_pos m
    have hy1 : ym m ≤ 1 := by linarith [ym_le ((le_max_left 2 m₁).trans hmm)]
    have hmem : ∀ k ∈ Fm m, ∃ i ∈ A₁, g i = (m, k) := by
      intro k hk
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
      exact ⟨i, h1, Prod.ext h2 rfl⟩
    have hFc : (Fm m).card = (A₁.filter fun i => (g i).1 = m).card := by
      refine Finset.card_image_of_injOn fun i hi j hj hij => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hi)
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hj)
      exact hginj h1 h3 (Prod.ext (h2.trans h4.symm) hij)
    have h1 := hlev G hGd hGi R S m ((le_max_left _ _).trans hmm) (hS m ((le_max_right _ _).trans hmm)) (Fm m) (fun k => σ (m, k)) (by
      intro k hk
      obtain ⟨i, hi, hgi⟩ := hmem k hk
      have e : σ (m, k) = s i := by rw [← hgi]; exact hσg i hi
      have e1 : (g i).1 = m := by rw [hgi]
      have e2 : (g i).2 = k := by rw [hgi]
      obtain ⟨p1, p2, p3, p4, p5⟩ := hab i
      have hsN : s i ∈ Icc (0 : ℝ) N := Icc_subset_Icc p1 p3 (hs1 i hi)
      have hd := hs4 i hi
      have hb := hs2 i hi
      rw [e1] at hd hb
      rw [e2] at hb
      show σ (m, k) ∈ _ ∧ |_ - σ (m, k)| ≤ _ ∧ dsc W θ (σ (m, k)) (ym m) ⊆ R
      rw [e]
      refine ⟨hsN, hb, fun w hw => hR w (dsc_visit hW hW0 hsN.1 hθ1 hy0 hw).1 ?_⟩
      have h2 := dsc_near hGd hGi hW hW0 hsN.1 hθ1 hy0 hw
      have h3 := p4 _ (hs1 i hi)
      have h4 : dist (tipG G W (s i) (ym m)) X ≤ 2 * R₀ := (dist_triangle _ (φ (s i)) _).trans (by linarith)
      have h5 : sizG G W (s i) (ym m) ≤ M := by
        have hIH : (ym m : ℂ) * Complex.I ∈ H := by show 0 < ((ym m : ℂ) * Complex.I).im; simpa using hy0
        have h6 := IGBlueprint.Lib.N29_7Fin.deriv_le_pick (g := FG G W (s i)) (diffOn_FG hGd hW hW0 hsN.1)
          (fun z hz => hGm (fwdMapInv_mem_H hW hW0 hsN.1 hz)) hIH
        have h7 : ((ym m : ℂ) * Complex.I).im = ym m := by simp
        rw [h7] at h6
        have h8 := (le_abs_self _).trans (Complex.abs_im_le_norm (tipG G W (s i) (ym m)))
        have h9 := norm_le_norm_add_norm_sub' (tipG G W (s i) (ym m)) X
        rw [← dist_eq_norm] at h9
        unfold sizG
        have h10 : (FG G W (s i) ((ym m : ℂ) * Complex.I)).im = (tipG G W (s i) (ym m)).im := rfl
        rw [h10] at h6
        linarith
      have h6 : θ * (K * sizG G W (s i) (ym m)) ≤ θ * (K * M) := by gcongr
      rw [← dist_eq_norm] at h2
      have := dist_triangle (G w) (tipG G W (s i) (ym m)) X
      linarith)
    have h2 : ∀ k ∈ Fm m, ENNReal.ofReal (q * D ^ (127 / 64 : ℝ) * ym m ^ (127 / 8192 : ℝ)) ≤
        ENNReal.ofReal (sizG G W (σ (m, k)) (ym m) ^ (127 / 64 : ℝ)) := by
      intro k hk
      obtain ⟨i, hi, hgi⟩ := hmem k hk
      have e : σ (m, k) = s i := by rw [← hgi]; exact hσg i hi
      have hb := hs3 i hi
      rw [show (g i).1 = m by rw [hgi]] at hb
      rw [e]
      refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (Real.rpow_le_rpow (by positivity) hb (by norm_num)))
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hβ.le hD.le, ← Real.rpow_mul hy0.le, hq]
      norm_num
    have h3 := (Finset.sum_le_sum h2).trans h1
    rw [Finset.sum_const, nsmul_eq_mul, hFc, ← ENNReal.ofReal_toReal hI, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    have hyp : 0 < ym m ^ (127 / 8192 : ℝ) := by positivity
    have h4 : ym m ^ (3 / 128 : ℝ) ≤ ym m ^ (1 / 128 : ℝ) * ym m ^ (127 / 8192 : ℝ) := by
      rw [← Real.rpow_add hy0]; exact Real.rpow_le_rpow_of_exponent_ge hy0 hy1 (by norm_num)
    refine le_of_mul_le_mul_right ?_ hyp
    calc _ = ((A₁.filter fun i => (g i).1 = m).card : ℝ) * (q * D ^ (127 / 64 : ℝ) * ym m ^ (127 / 8192 : ℝ)) := by ring
      _ ≤ C * ym m ^ (3 / 128 : ℝ) * I := h3
      _ ≤ C * (ym m ^ (1 / 128 : ℝ) * ym m ^ (127 / 8192 : ℝ)) * I := by gcongr
      _ = _ := by ring
  have hcardA : (A₁.card : ℝ) = ∑ m ∈ Ms, ((A₁.filter fun i => (g i).1 = m).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image (fun i => (g i).1) A₁
  have h1c : (A₁.card : ℝ) * (q * D ^ (127 / 64 : ℝ)) ≤ C * I * Sy := by
    rw [hcardA, Finset.sum_mul]
    refine (Finset.sum_le_sum hlevel).trans ?_
    rw [← Finset.mul_sum]
    gcongr
    exact hsm.sum_le_tsum _ fun m _ => Real.rpow_nonneg (ym_pos m).le _
  have h1c' : (A₁.card : ℝ) ≤ C * I / q * Sy * D ^ (-(127 / 64) : ℝ) := by
    rw [Real.rpow_neg hD.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc _ = (A₁.card : ℝ) * (q * D ^ (127 / 64 : ℝ)) / q := by field_simp
      _ ≤ C * I * Sy / q := by gcongr
      _ = _ := by ring
  calc (n : ℝ) = A₀.card + A₁.card := by exact_mod_cast hcard.symm
    _ ≤ ((N * 4 ^ m₀ + 1 : ℕ) : ℝ) * D ^ (-(127 / 64) : ℝ) + C * I / q * Sy * D ^ (-(127 / 64) : ℝ) :=
        add_le_add (h0c.trans (le_mul_of_one_le_right (by positivity) hone)) h1c'
    _ = _ := by ring

end CriticalFK.P860
