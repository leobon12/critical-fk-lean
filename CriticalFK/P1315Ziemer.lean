import CriticalFK.P535Plan
import CriticalFK.P30Final

/-! P1315: extremal length is continuous along increasing families of curves. The three analytic pieces are
proved with the exact types `P535.Gap1`, `P535.Gap2`, `P535.Gap3`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1315
open P535 (modulus densityDifference)

theorem modulus_le {Γ : Set (S15.Curve ST1.Sphere)} {ρ : ST1.Sphere → ℝ≥0∞} (hm : Measurable ρ)
    (h : ∀ γ ∈ Γ, 1 ≤ S15.lineIntegral ρ γ) : modulus Γ ≤ S15.energy S15.roundArea ρ :=
  iInf_le_of_le ρ (iInf_le_of_le hm (iInf_le_of_le h le_rfl))

theorem energy_mul (s : ℝ≥0∞) {ρ : ST1.Sphere → ℝ≥0∞} (hm : Measurable ρ) :
    S15.energy S15.roundArea (fun x => s * ρ x) = s ^ 2 * S15.energy S15.roundArea ρ := by
  unfold S15.energy
  rw [← lintegral_const_mul _ (hm.pow_const 2)]
  exact lintegral_congr fun x => mul_pow _ _ _

theorem line_mul (s : ℝ≥0∞) {ρ : ST1.Sphere → ℝ≥0∞} (hm : Measurable ρ) (γ : S15.Curve ST1.Sphere) :
    S15.lineIntegral (fun x => s * ρ x) γ = s * S15.lineIntegral ρ γ :=
  lintegral_const_mul _ hm

theorem Gap1_of : P535.Gap1 := by
  intro Γ
  apply le_antisymm
  · refine iSup₂_le fun ρ hρ => ?_
    have hE := hρ.2.1.ne'
    have hE' := hρ.2.2.ne
    set l := ⨅ γ ∈ Γ, S15.lineIntegral ρ γ
    set E := S15.energy S15.roundArea ρ
    have key : ∀ s : ℝ≥0∞, s ≠ 0 → s ≠ ∞ → s ≤ l → s ^ 2 / E ≤ (modulus Γ)⁻¹ := by
      intro s h0 h1 hs
      have h2 : modulus Γ ≤ (s⁻¹) ^ 2 * E := by
        rw [← energy_mul _ hρ.1]
        refine modulus_le (hρ.1.const_mul _) fun γ hγ => ?_
        rw [line_mul _ hρ.1, ← ENNReal.inv_mul_cancel h0 h1]
        gcongr
        exact hs.trans (iInf₂_le γ hγ)
      refine le_trans (le_of_eq ?_) (ENNReal.inv_le_inv.2 h2)
      rw [ENNReal.mul_inv (Or.inr hE') (Or.inr hE), ← ENNReal.inv_pow, inv_inv, div_eq_mul_inv]
    by_cases h0 : l = 0
    · rw [h0]; simp
    by_cases h1 : l = ∞
    · have h2 : ∀ n : ℕ, (n + 1 : ℝ≥0∞) / E ≤ (modulus Γ)⁻¹ := fun n => by
        have hn : (1 : ℝ≥0∞) ≤ n + 1 := le_add_self
        refine le_trans ?_ (key (n + 1) (by positivity) (by finiteness) (by rw [h1]; exact le_top))
        gcongr
        rw [pow_two]; exact le_mul_of_one_le_left zero_le hn
      have h3 : Tendsto (fun n : ℕ => (n + 1 : ℝ≥0∞) / E) atTop (𝓝 (∞ / E)) := by
        refine ENNReal.Tendsto.div_const ?_ (Or.inl ENNReal.top_ne_zero)
        exact tendsto_nhds_top_mono ENNReal.tendsto_nat_nhds_top (Eventually.of_forall fun n => le_self_add)
      rw [h1, ENNReal.top_pow two_ne_zero]
      exact le_of_tendsto' h3 h2
    · exact key l h0 h1 le_rfl
  · rw [ENNReal.inv_le_iff_inv_le]
    refine le_iInf fun ρ => le_iInf fun hm => le_iInf fun h => ?_
    refine le_of_forall_gt fun E hE => ?_
    obtain ⟨E', h1, h2⟩ := exists_between hE
    refine lt_of_le_of_lt ?_ h2
    have := P30.le_extremalLength P30.exists_density_round hm (Γ := Γ) (ℓ := 1)
      (ne_of_gt (zero_le.trans_lt h1)) h2.ne_top h1.le h
    rw [one_pow, one_div] at this
    exact ENNReal.inv_le_iff_inv_le.1 this

/-! ### Near minimizers -/

theorem parallelogram (a b : ℝ≥0∞) :
    ((a - b) + (b - a)) ^ 2 + (a + b) ^ 2 = 2 * a ^ 2 + 2 * b ^ 2 := by
  have key : ∀ a b : ℝ≥0∞, a ≤ b → ((a - b) + (b - a)) ^ 2 + (a + b) ^ 2 = 2 * a ^ 2 + 2 * b ^ 2 := by
    intro a b h
    by_cases ha : a = ∞
    · have hb : b = ∞ := top_le_iff.1 (ha ▸ h)
      subst ha hb; simp
    · rw [tsub_eq_zero_of_le h, zero_add]
      obtain ⟨d, rfl⟩ := exists_add_of_le h
      rw [ENNReal.add_sub_cancel_left ha]; ring
  rcases le_total a b with h | h
  · exact key a b h
  · have := key b a h
    rw [add_comm (a - b), add_comm a b, this, add_comm]

theorem diff_measurable {f g : ST1.Sphere → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    Measurable (densityDifference f g) := (hf.sub hg).add (hg.sub hf)

theorem diff_energy {Γ : Set (S15.Curve ST1.Sphere)} {f g : ST1.Sphere → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) (h1 : ∀ γ ∈ Γ, 1 ≤ S15.lineIntegral f γ) (h2 : ∀ γ ∈ Γ, 1 ≤ S15.lineIntegral g γ) :
    S15.energy S15.roundArea (densityDifference f g) + 4 * modulus Γ ≤
      2 * S15.energy S15.roundArea f + 2 * S15.energy S15.roundArea g := by
  have e : S15.energy S15.roundArea (densityDifference f g) +
      S15.energy S15.roundArea (fun x => f x + g x) =
      2 * S15.energy S15.roundArea f + 2 * S15.energy S15.roundArea g := by
    unfold S15.energy
    rw [← lintegral_add_left ((diff_measurable hf hg).pow_const 2), ← lintegral_const_mul _ (hf.pow_const 2),
      ← lintegral_const_mul _ (hg.pow_const 2), ← lintegral_add_left ((hf.pow_const 2).const_mul 2)]
    exact lintegral_congr fun x => parallelogram _ _
  rw [← e]
  gcongr
  have h3 : modulus Γ ≤ (2⁻¹) ^ 2 * S15.energy S15.roundArea (fun x => f x + g x) := by
    rw [← energy_mul _ (show Measurable fun x => f x + g x from hf.add hg)]
    refine modulus_le ((show Measurable fun x => f x + g x from hf.add hg).const_mul _) fun γ hγ => ?_
    rw [line_mul _ (show Measurable fun x => f x + g x from hf.add hg)]
    have h4 : S15.lineIntegral (fun x => f x + g x) γ = S15.lineIntegral f γ + S15.lineIntegral g γ :=
      lintegral_add_left hf _
    rw [h4, ← ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
    gcongr
    rw [← one_add_one_eq_two]
    exact add_le_add (h1 γ hγ) (h2 γ hγ)
  calc 4 * modulus Γ ≤ 4 * ((2⁻¹) ^ 2 * S15.energy S15.roundArea (fun x => f x + g x)) := by gcongr
    _ = S15.energy S15.roundArea (fun x => f x + g x) := by
      rw [← mul_assoc]
      have : (4 : ℝ≥0∞) * 2⁻¹ ^ 2 = 1 := by
        rw [show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, ← mul_pow,
          ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
      rw [this, one_mul]

theorem half_eq (n : ℕ) : ENNReal.ofReal ((1 / 2 : ℝ) ^ n) = (2⁻¹ : ℝ≥0∞) ^ n := by
  rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp

theorem Gap2_of : P535.Gap2 := by
  intro Γ hΓ hM
  set M := ⨆ n, modulus (Γ n) with hMdef
  let δ : ℕ → ℝ≥0∞ := fun n => 8⁻¹ * ((2⁻¹ : ℝ≥0∞) ^ n) ^ 2
  have hδ : ∀ n, δ n ≠ 0 := fun n => mul_ne_zero (by simp) (pow_ne_zero _ (pow_ne_zero _ (by simp)))
  have hle : ∀ n, modulus (Γ n) ≤ M := fun n => le_iSup (fun n => modulus (Γ n)) n
  have hfin : ∀ n, modulus (Γ n) ≠ ∞ := fun n => ne_top_of_le_ne_top hM (hle n)
  have hmono : Monotone fun n => modulus (Γ n) := fun i j h => P535.modulus_mono (hΓ h)
  have hev : ∀ n, ∀ᶠ k in atTop, M ≤ modulus (Γ k) + δ n := by
    intro n
    have h1 : Tendsto (fun k => modulus (Γ k) + δ n) atTop (𝓝 (M + δ n)) :=
      (tendsto_atTop_iSup hmono).add_const _
    exact (h1.eventually (lt_mem_nhds (ENNReal.lt_add_right hM (hδ n)))).mono fun _ h => h.le
  obtain ⟨φ, hφ, hφM⟩ := extraction_forall_of_eventually hev
  have hex : ∀ n, ∃ ρ : ST1.Sphere → ℝ≥0∞, Measurable ρ ∧ (∀ γ ∈ Γ (φ n), 1 ≤ S15.lineIntegral ρ γ) ∧
      S15.energy S15.roundArea ρ ≤ modulus (Γ (φ n)) + δ n := by
    intro n
    have h := ENNReal.lt_add_right (hfin (φ n)) (hδ n)
    conv_lhs at h => unfold modulus
    obtain ⟨ρ, h⟩ := iInf_lt_iff.1 h
    obtain ⟨h1, h⟩ := iInf_lt_iff.1 h
    obtain ⟨h2, h⟩ := iInf_lt_iff.1 h
    exact ⟨ρ, h1, h2, h.le⟩
  choose ρ hm hc he using hex
  have hδanti : ∀ n, δ (n + 1) ≤ δ n := fun n => by
    have : (2⁻¹ : ℝ≥0∞) ^ (n + 1) ≤ 2⁻¹ ^ n := pow_le_pow_of_le_one zero_le (by simp) (Nat.le_succ n)
    change 8⁻¹ * _ ≤ 8⁻¹ * _
    gcongr
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (2⁻¹ : ℝ≥0∞) ^ n) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp)
    have h2 := ENNReal.Tendsto.const_mul (a := 8⁻¹) (((ENNReal.continuous_pow 2).tendsto _).comp h1)
      (Or.inr (by simp))
    simpa using h2
  refine ⟨ρ, hm, fun n γ hγ => hc n γ (hΓ (hφ.le_apply) hγ), ?_, fun n => ?_⟩
  · have h1 : Tendsto (fun n => modulus (Γ (φ n))) atTop (𝓝 M) :=
      (tendsto_atTop_iSup hmono).comp hφ.tendsto_atTop
    have h2 : Tendsto (fun n => modulus (Γ (φ n)) + δ n) atTop (𝓝 M) := by simpa using h1.add hδ0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun n => modulus_le (hm n) (hc n)) he
  · have h1 := diff_energy (hm n) (hm (n + 1)) (hc n)
      fun γ hγ => hc (n + 1) γ (hΓ (hφ.monotone (Nat.le_succ n)) hγ)
    have h2 : S15.energy S15.roundArea (ρ (n + 1)) ≤ modulus (Γ (φ n)) + δ n + δ n :=
      (he (n + 1)).trans (add_le_add ((hle _).trans (hφM n)) (hδanti n))
    have h3 : S15.energy S15.roundArea (densityDifference (ρ n) (ρ (n + 1))) + 4 * modulus (Γ (φ n)) ≤
        8 * δ n + 4 * modulus (Γ (φ n)) := by
      refine h1.trans ?_
      calc _ ≤ 2 * (modulus (Γ (φ n)) + δ n) + 2 * (modulus (Γ (φ n)) + δ n + δ n) := by
            gcongr
            exact he n
        _ = 6 * δ n + 4 * modulus (Γ (φ n)) := by ring
        _ ≤ _ := by gcongr; norm_num
    have h4 := (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (hfin _))).1 h3
    refine h4.trans (le_of_eq ?_)
    change 8 * (8⁻¹ * _) = _
    rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, one_mul, half_eq]

/-! ### The tail argument -/

theorem minkowski {f g : ST1.Sphere → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) {a b : ℝ≥0∞}
    (h1 : S15.energy S15.roundArea f ≤ a ^ 2) (h2 : S15.energy S15.roundArea g ≤ b ^ 2) :
    S15.energy S15.roundArea (fun x => f x + g x) ≤ (a + b) ^ 2 := by
  have h := ENNReal.lintegral_Lp_add_le (μ := S15.roundArea) hf.aemeasurable hg.aemeasurable one_le_two
  simp only [ENNReal.rpow_two, Pi.add_apply] at h
  have root : ∀ {x y : ℝ≥0∞}, x ≤ y ^ 2 → x ^ (1 / 2 : ℝ) ≤ y := fun {x y} hxy => by
    refine (ENNReal.rpow_le_rpow hxy (by norm_num)).trans (le_of_eq ?_)
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num
  have h3 := h.trans (add_le_add (root h1) (root h2))
  have h4 := pow_le_pow_left₀ zero_le h3 2
  refine le_trans (le_of_eq ?_) h4
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num; rfl

theorem Gap3_of : P535.Gap3 := by
  intro Γ ρ M _ hm hE hd hc
  let d : ℕ → ST1.Sphere → ℝ≥0∞ := fun k => densityDifference (ρ k) (ρ (k + 1))
  have hdm : ∀ k, Measurable (d k) := fun k => diff_measurable (hm k) (hm (k + 1))
  let S : ℕ → ℕ → ST1.Sphere → ℝ≥0∞ := fun n m x => ∑ k ∈ Finset.range m, d (n + k) x
  have hSm : ∀ n m, Measurable (S n m) := fun n m => Finset.measurable_fun_sum _ fun k _ => hdm _
  have hSe : ∀ n m, S15.energy S15.roundArea (S n m) ≤ (∑ k ∈ Finset.range m, (2⁻¹ : ℝ≥0∞) ^ (n + k)) ^ 2 := by
    intro n m
    induction m with
    | zero => simp [S, S15.energy]
    | succ m ih =>
      have e : S n (m + 1) = fun x => S n m x + d (n + m) x := by
        funext x; exact Finset.sum_range_succ _ _
      rw [e, Finset.sum_range_succ]
      exact minkowski (hSm n m) (hdm _) ih (by rw [← half_eq]; exact hd (n + m))
  let T : ℕ → ST1.Sphere → ℝ≥0∞ := fun n x => ⨆ m, S n m x
  have hTm : ∀ n, Measurable (T n) := fun n => Measurable.iSup fun m => hSm n m
  have hSmono : ∀ n, Monotone (S n) := fun n i j hij x =>
    Finset.sum_le_sum_of_subset (Finset.range_mono hij)
  have hsum : ∀ n m, ∑ k ∈ Finset.range m, (2⁻¹ : ℝ≥0∞) ^ (n + k) ≤ 2⁻¹ ^ n * 2 := by
    intro n m
    simp only [pow_add]
    rw [← Finset.mul_sum]
    gcongr
    refine (ENNReal.sum_le_tsum _).trans (le_of_eq ?_)
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  have hTe : ∀ n, S15.energy S15.roundArea (T n) ≤ (2⁻¹ ^ n * 2) ^ 2 := by
    intro n
    have e : ∀ x, (T n x) ^ 2 = ⨆ m, (S n m x) ^ 2 := fun x =>
      (Monotone.map_iSup_of_continuousAt (f := fun y : ℝ≥0∞ => y ^ 2)
        (ENNReal.continuous_pow 2).continuousAt (fun a b h => pow_le_pow_left₀ zero_le h 2) (by simp))
    unfold S15.energy
    simp only [e]
    rw [lintegral_iSup (fun m => (hSm n m).pow_const 2) fun i j hij x =>
      pow_le_pow_left₀ zero_le (hSmono n hij x) 2]
    exact iSup_le fun m => (hSe n m).trans (pow_le_pow_left₀ zero_le (hsum n m) 2)
  have hstep : ∀ n m x, ρ (n + m) x ≤ ρ n x + S n m x := by
    intro n m x
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : ρ (n + (m + 1)) x ≤ ρ (n + m) x + d (n + m) x := by
        change _ ≤ ρ (n + m) x + ((ρ (n + m) x - ρ (n + m + 1) x) + (ρ (n + m + 1) x - ρ (n + m) x))
        calc ρ (n + m + 1) x ≤ ρ (n + m) x + (ρ (n + m + 1) x - ρ (n + m) x) := le_add_tsub
          _ ≤ _ := by gcongr; exact le_add_self
      refine h1.trans ?_
      have e : S n (m + 1) x = S n m x + d (n + m) x := Finset.sum_range_succ _ _
      rw [e, ← add_assoc]
      gcongr
  have hbound : ∀ n, modulus Γ ≤
      ((S15.energy S15.roundArea (ρ n)) ^ (1 / 2 : ℝ) + 2⁻¹ ^ n * 2) ^ 2 := by
    intro n
    refine (modulus_le ((hm n).add (hTm n)) fun γ hγ => ?_).trans
      (minkowski (hm n) (hTm n) (le_of_eq ?_) (hTe n))
    · obtain ⟨m, h1, h2⟩ := ((hc γ hγ).and (eventually_ge_atTop n)).exists
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h2
      refine h1.trans (P30.lineIntegral_mono (fun x => (hstep n j x).trans ?_) γ)
      change _ ≤ ρ n x + T n x
      gcongr
      exact le_iSup (fun m => S n m x) j
    · rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num
  have hlim : Tendsto (fun n => ((S15.energy S15.roundArea (ρ n)) ^ (1 / 2 : ℝ) +
      (2⁻¹ : ℝ≥0∞) ^ n * 2) ^ 2) atTop (𝓝 M) := by
    have h1 : Tendsto (fun n : ℕ => (2⁻¹ : ℝ≥0∞) ^ n * 2) atTop (𝓝 (0 * 2)) :=
      ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp)) (Or.inr (by simp))
    have h2 := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto M).comp hE
    have h3 := ((ENNReal.continuous_pow 2).tendsto _).comp (h2.add h1)
    have e : (M ^ (1 / 2 : ℝ) + 0 * 2) ^ 2 = M := by
      rw [zero_mul, add_zero, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num
    rw [e] at h3; exact h3
  exact ge_of_tendsto' hlim hbound

end CriticalFK.P1315
