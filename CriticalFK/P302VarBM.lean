import CriticalFK.P302VarKey
import CriticalFK.P302VarMoment
import CriticalFK.P300Exh
import InteractingSLE.WangWu.Trace

/-!
# P302: the count of disjoint pieces of the SLE_4 trace in a compact part of the half-plane
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric QuantumZipper QuantumZipper.RS
open scoped NNReal ENNReal

namespace CriticalFK.P302

theorem two_points {a : Set ℂ} {D : ℝ} (hD : 0 < D) (h : D ≤ diam a) : ∃ z ∈ a, ∃ w ∈ a, D / 2 ≤ dist z w := by
  by_contra hne
  push Not at hne
  have := diam_le_of_forall_dist_le (by positivity : 0 ≤ D / 2) fun z hz w hw => (hne z hz w hw).le
  linarith

theorem weight_level (m : ℕ) : 1 ≤ (2 : ℝ) ^ (m / 8 : ℝ) * (ym m ^ (1 / 16 : ℝ)) ^ (15 / 8 : ℝ) := by
  have h1 : (2 : ℝ) ^ (-(m : ℝ)) ≤ ym m := by
    unfold ym
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
    have : 0 < ((2 : ℝ) ^ m)⁻¹ := by positivity
    linarith
  have h2 : ((2 : ℝ) ^ (-(m : ℝ))) ^ (15 / 128 : ℝ) ≤ (ym m ^ (1 / 16 : ℝ)) ^ (15 / 8 : ℝ) := by
    rw [← Real.rpow_mul (ym_pos m).le]
    norm_num
    exact Real.rpow_le_rpow (by positivity) (by simpa using h1) (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by positivity))
  rw [← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
  refine Real.one_le_rpow (by norm_num) ?_
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

/-- **Deterministic**: a finite sum of the weights bounds the number of disjoint long pieces. -/
theorem cnt_trace {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {N : ℕ}
    (hol : ∀ a < (1 / 2 : ℝ), ∃ Ch : ℝ, 0 ≤ Ch ∧ ∀ s ∈ Icc (0 : ℝ) N, ∀ t ∈ Icc (0 : ℝ) N, |s - t| ≤ 1 / 2 →
      |W s - W t| ≤ Ch * |s - t| ^ a)
    (hc : ContinuousOn (trace W) (Icc 0 N)) (hinj : InjOn (trace W) (Icc 0 N)) {δ C : ℝ} (hδ : 0 < δ)
    (htip : ∀ t ∈ Icc (0 : ℝ) N, ∀ y ∈ Ioc (0 : ℝ) 1, ‖tip W t y - trace W t‖ ≤ C * y ^ δ)
    {X : ℝ} (hX : ∀ G : Finset (ℕ × ℕ), (∀ g ∈ G, g.2 ≤ N * 4 ^ g.1) →
      ∑ g ∈ G, (2 : ℝ) ^ (g.1 / 8 : ℝ) * wgt W (g.2 * (1 / 4 : ℝ) ^ g.1) (2 * (1 / 2 : ℝ) ^ g.1) ≤ X)
    {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ H) : Cnt (trace W '' Icc 0 N ∩ K) := by
  classical
  obtain ⟨β, hβ, hlarge⟩ := exists_large hW hW0 hol hc hδ htip
  obtain ⟨i, hi⟩ := P300.exists_exh hK hKH
  set c₀ : ℝ := 1 / ((i : ℝ) + 1) / 2 with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  have hlim : Tendsto (fun m => C * ym m ^ δ) atTop (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 δ (Or.inr hδ.le)).tendsto.comp tendsto_ym).const_mul C
    rwa [Real.zero_rpow hδ.ne', mul_zero] at this
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hc₀0))
  set m₀ := max 2 m₁ with hm₀
  set q : ℝ := (β / 2) ^ (15 / 8 : ℝ) * c₀ ^ (3 / 8 : ℝ) with hq
  have hq0 : 0 < q := by positivity
  refine ⟨((N * 4 ^ m₀ + 1 : ℕ) : ℝ) + X / q, 1, one_pos, fun D hD 𝒜 h𝒜 hdis => ?_⟩
  have hD0 : 0 < D := hD.1
  set J : Set ℂ → Set ℝ := fun a => Icc (0 : ℝ) N ∩ trace W ⁻¹' a with hJ
  have hJo : ∀ a ∈ 𝒜, (J a).OrdConnected := fun a ha =>
    (preconn isCompact_Icc hc hinj (h𝒜 a ha).1.isPreconnected ((h𝒜 a ha).2.1.trans inter_subset_left)).ordConnected
  have hJd : (𝒜 : Set (Set ℂ)).PairwiseDisjoint J := fun a ha a' ha' hne =>
    Set.disjoint_left.2 fun x hx hx' => Set.disjoint_left.1 (hdis ha ha' hne) hx.2 hx'.2
  set P₀ : Set ℂ → Prop := fun a => ∃ k ∈ Finset.range (N * 4 ^ m₀ + 1), (k : ℝ) * (1 / 4 : ℝ) ^ m₀ ∈ J a with hP₀
  set 𝒜₀ := 𝒜.filter P₀ with h𝒜₀
  set 𝒜₁ := 𝒜.filter fun a => ¬ P₀ a with h𝒜₁
  have hcard : 𝒜₀.card + 𝒜₁.card = 𝒜.card := Finset.card_filter_add_card_filter_not _
  have hone : (1 : ℝ) ≤ D ^ (-(15 / 8 : ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hD0 hD.2.le (by norm_num)
  have h0c : (𝒜₀.card : ℝ) ≤ ((N * 4 ^ m₀ + 1 : ℕ) : ℝ) := by
    have := card_le_points 𝒜₀ J (hJd.subset (Finset.coe_subset.2 (Finset.filter_subset _ _))) (Finset.range (N * 4 ^ m₀ + 1))
      (fun k => (k : ℝ) * (1 / 4 : ℝ) ^ m₀) fun a ha => (Finset.mem_filter.1 ha).2
    rw [Finset.card_range] at this
    exact_mod_cast this
  -- the other pieces
  have hg : ∀ a, ∃ g : ℕ × ℕ, a ∈ 𝒜₁ → m₀ ≤ g.1 ∧ (g.2 : ℝ) * (1 / 4 : ℝ) ^ g.1 ∈ J a ∧
      β * (D / 2) * ym g.1 ^ (1 / 16 : ℝ) ≤ siz W (g.2 * (1 / 4 : ℝ) ^ g.1) (ym g.1) := by
    intro a
    by_cases ha : a ∈ 𝒜₁
    · obtain ⟨ha𝒜, hno⟩ := Finset.mem_filter.1 ha
      obtain ⟨z, hz, w, hw, hzw⟩ := two_points hD0 (h𝒜 a ha𝒜).2.2
      obtain ⟨⟨x₁, hx₁, rfl⟩, -⟩ := (h𝒜 a ha𝒜).2.1 hz
      obtain ⟨⟨x₂, hx₂, rfl⟩, -⟩ := (h𝒜 a ha𝒜).2.1 hw
      obtain ⟨m, hm, k, hk, hs⟩ := hlarge (J a) (hJo a ha𝒜) inter_subset_left m₀ (le_max_left _ _)
        (fun k hk hkJ => hno ⟨k, hk, hkJ⟩) (D / 2) (by positivity) x₁ ⟨hx₁, hz⟩ x₂ ⟨hx₂, hw⟩ hzw
      exact ⟨(m, k), fun _ => ⟨hm, hk, hs⟩⟩
    · exact ⟨(0, 0), fun h => absurd h ha⟩
  choose g hg using hg
  have hginj : InjOn g (𝒜₁ : Set (Set ℂ)) := by
    intro a ha b hb hab
    by_contra hne
    have h1 := (hg a ha).2.1
    rw [hab] at h1
    exact Set.disjoint_left.1 (hJd (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 hb).1 hne) h1 (hg b hb).2.1
  have hk : ∀ a ∈ 𝒜₁, (g a).2 ≤ N * 4 ^ (g a).1 := by
    intro a ha
    have h1 := (hg a ha).2.1.1.2
    have h4 : (0 : ℝ) < 4 ^ (g a).1 := by positivity
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ h4] at h1
    exact_mod_cast h1
  have hw : ∀ a ∈ 𝒜₁, q * D ^ (15 / 8 : ℝ) ≤
      (2 : ℝ) ^ ((g a).1 / 8 : ℝ) * wgt W ((g a).2 * (1 / 4 : ℝ) ^ (g a).1) (2 * (1 / 2 : ℝ) ^ (g a).1) := by
    intro a ha
    obtain ⟨hm, hJa, hs⟩ := hg a ha
    set m := (g a).1 with hmd
    set t := ((g a).2 : ℝ) * (1 / 4 : ℝ) ^ m with ht
    have hy := ym_pos m
    have hy1 : ym m ≤ 1 := by linarith [ym_le ((le_max_left 2 m₁).trans hm)]
    have hKt : trace W t ∈ K := ((h𝒜 a (Finset.mem_filter.1 ha).1).2.1 hJa.2).2
    have him : 2 * c₀ ≤ (trace W t).im := by
      have := (hi hKt).2
      rw [hc₀]; simpa [mul_div_cancel₀] using this
    have htp : c₀ ≤ ‖tip W t (ym m)‖ := by
      have h1 := htip t hJa.1 (ym m) ⟨hy, hy1⟩
      have h2 := hm₁ m ((le_max_right 2 m₁).trans hm)
      have h3 := (Complex.abs_im_le_norm (tip W t (ym m) - trace W t)).trans h1
      rw [Complex.sub_im] at h3
      have h4 := (abs_le.1 h3).1
      have h5 := (le_abs_self _).trans (Complex.abs_im_le_norm (tip W t (ym m)))
      linarith
    have hsz : (β / 2) ^ (15 / 8 : ℝ) * D ^ (15 / 8 : ℝ) * (ym m ^ (1 / 16 : ℝ)) ^ (15 / 8 : ℝ) ≤ siz W t (ym m) ^ (15 / 8 : ℝ) := by
      rw [← Real.mul_rpow (by positivity) hD0.le, ← Real.mul_rpow (by positivity) (by positivity)]
      refine Real.rpow_le_rpow (by positivity) (le_trans (le_of_eq ?_) hs) (by norm_num)
      ring
    have e : wgt W t (2 * (1 / 2 : ℝ) ^ m) = siz W t (ym m) ^ (15 / 8 : ℝ) * ‖tip W t (ym m)‖ ^ (3 / 8 : ℝ) := rfl
    rw [e]
    have hl := weight_level m
    have hsn : 0 ≤ siz W t (ym m) ^ (15 / 8 : ℝ) := Real.rpow_nonneg (siz_nonneg W t hy) _
    calc q * D ^ (15 / 8 : ℝ) = q * D ^ (15 / 8 : ℝ) * 1 := by ring
      _ ≤ q * D ^ (15 / 8 : ℝ) * ((2 : ℝ) ^ (m / 8 : ℝ) * (ym m ^ (1 / 16 : ℝ)) ^ (15 / 8 : ℝ)) := by gcongr
      _ = (2 : ℝ) ^ (m / 8 : ℝ) * (((β / 2) ^ (15 / 8 : ℝ) * D ^ (15 / 8 : ℝ) * (ym m ^ (1 / 16 : ℝ)) ^ (15 / 8 : ℝ)) * c₀ ^ (3 / 8 : ℝ)) := by
          rw [hq]; ring
      _ ≤ _ := by gcongr
  have h1c : (𝒜₁.card : ℝ) * (q * D ^ (15 / 8 : ℝ)) ≤ X := by
    refine le_trans ?_ (hX (𝒜₁.image g) fun p hp => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
      exact hk a ha)
    rw [Finset.sum_image hginj, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hw
  have h1c' : (𝒜₁.card : ℝ) ≤ X / q * D ^ (-(15 / 8 : ℝ)) := by
    rw [Real.rpow_neg hD0.le, ← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
    exact h1c
  calc (𝒜.card : ℝ) = 𝒜₀.card + 𝒜₁.card := by exact_mod_cast hcard.symm
    _ ≤ ((N * 4 ^ m₀ + 1 : ℕ) : ℝ) * D ^ (-(15 / 8 : ℝ)) + X / q * D ^ (-(15 / 8 : ℝ)) :=
        add_le_add (h0c.trans (le_mul_of_one_le_right (by positivity) hone)) h1c'
    _ = _ := by ring

/-- **The count for SLE_4**, almost surely for all times and all compact sets. -/
theorem ae_cnt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ N : ℕ, ∀ K : Set ℂ, IsCompact K → K ⊆ H → Cnt (trace (drive 4 B ω) '' Icc 0 N ∩ K) := by
  obtain ⟨δ, hδ, hgood⟩ := ae_sleTrace_good hB (by norm_num : (0 : ℝ) < 4) (by norm_num)
  have ha : ∀ n : ℕ, (1 / 2 : ℝ) - 1 / ((n : ℝ) + 1) < 1 / 2 := fun n => by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  filter_upwards [hgood, ae_all_iff.2 fun n : ℕ => bm_holder hB (ha n), hB.cont, hB.eval_zero_ae_eq_zero,
    ae_sleTrace_simple_of_le_four hB (κ := 4) four_pos le_rfl, ae_all_iff.2 fun N : ℕ => ae_sum_wgt hB N]
    with ω hg hh hc h0 hs hX N K hK hKH
  obtain ⟨X, hX⟩ := hX N
  obtain ⟨C, hC⟩ := hg.2.2 N
  refine cnt_trace (drive_continuous hc) (drive_zero h0) (fun a ha' => ?_) (hg.2.1.mono fun t ht => ht.1)
    (hs.1.mono fun t ht => ht.1) hδ hC hX hK hKH
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < 1 / 2 - a by linarith)
  obtain ⟨Ch, hCh⟩ := hh n (N : ℝ≥0)
  have hd := drive_holder_of (κ := 4) hCh
  refine ⟨Real.sqrt 4 * |Ch|, by positivity, ?_⟩
  have key : ∀ s ∈ Icc (0 : ℝ) N, ∀ t ∈ Icc (0 : ℝ) N, t < s → |s - t| ≤ 1 / 2 →
      |drive 4 B ω s - drive 4 B ω t| ≤ Real.sqrt 4 * |Ch| * |s - t| ^ a := by
    intro s hs t ht hts hst
    rw [abs_of_pos (sub_pos.2 hts)] at hst ⊢
    have h1 := hd t (s - t) ht.1 ht.2 (sub_pos.2 hts) hst
    rw [add_sub_cancel] at h1
    refine h1.trans ?_
    have := Real.rpow_le_rpow_of_exponent_ge (sub_pos.2 hts) (by linarith) (show a ≤ 1 / 2 - 1 / ((n : ℝ) + 1) by linarith)
    gcongr
  intro s hs t ht hst
  rcases lt_trichotomy t s with h | rfl | h
  · exact key s hs t ht h hst
  · rw [sub_self, abs_zero]; positivity
  · rw [abs_sub_comm (drive 4 B ω s), abs_sub_comm s] ; rw [abs_sub_comm s] at hst
    exact key t ht s hs h hst

end CriticalFK.P302
