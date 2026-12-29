import CriticalFK.P373Charge

/-! P373: U9.shortcut-charge, assembly. No hypotheses. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P373
open CriticalFK.S17 CriticalFK.P366

/-- U9.shortcut-charge. No hypotheses. -/
theorem U9_shortcut_charge_of : S17.U9_shortcut_charge := by
  intro Ω O W E hsp hpu _ ω D g hD hmesh hA hg hgo K S r d δ a b ξ δ₁ c c₂ c₁ hd hδ hdδ ha hb _
    hcc hcc' hδ₁0 hδ₁ hlow hr _ hcov u w x y B hP hB
  have hE := hsp.1
  set Λ := liminf (fun j => E.cost ω (u j) (w j)) atTop with hΛ
  have hΛB : Λ ≤ B := liminf_le_of_frequently_le' hB.frequently
  have hlowxy : (c : ℝ≥0∞) * D (x, y) ≤ Λ := hlow u w K x y hP B hB
  have hct : (c : ℝ≥0∞) * D (x, y) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (hlowxy.trans hΛB)
  have hc₂ : (0 : ℝ) < c₂ := c.coe_nonneg.trans_lt hcc
  have hca : 0 < (c₂ : ℝ) * a := mul_pos hc₂ ha
  let cost : ℕ → ℝ := fun n => kap E (u n) 0 (E.edges ω (u n) (w n))
  have hcost : (fun n => E.cost ω (u n) (w n)) = fun n => ENNReal.ofReal (cost n) := by
    funext n; simp [PassageData.cost, cost, kap]
  have hB' : ∀ᶠ n in atTop, cost n ≤ B := by
    filter_upwards [hB] with n hn
    rw [congrFun hcost n, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_le_ofReal_iff B.coe_nonneg] at hn
    exact hn
  obtain ⟨X, hX⟩ : ∃ X, X = ((c : ℝ≥0∞) * D (x, y)).toReal := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := hX ▸ ENNReal.toReal_nonneg
  -- the reference charge between the two ends of the walks
  have href : Tendsto (fun n => ref E ω D c (u n) (w n) 0 (E.edges ω (u n) (w n))) atTop
      (𝓝 X) := by
    have h0 : Tendsto (fun n => E.vertex ω (u n) (w n) 0) atTop (𝓝 x) :=
      hP.2.2.2.2.2.1.congr fun n => (hE.1 ω _ _ (hP.2.2.2.2.1 n)).1.symm
    have h1 : Tendsto (fun n => E.vertex ω (u n) (w n) (E.edges ω (u n) (w n))) atTop (𝓝 y) :=
      hP.2.2.2.2.2.2.1.congr fun n => (hE.1 ω _ _ (hP.2.2.2.2.1 n)).2.1.symm
    rw [hX]
    exact (ENNReal.tendsto_toReal hct).comp (ENNReal.Tendsto.const_mul
      ((D.continuous.tendsto _).comp (h0.prodMk_nhds h1)) (Or.inr ENNReal.coe_ne_top))
  let P : ℕ → ℝ → Prop := fun N ε => ∃ l : List (S N),
    D (x, y) ≤ ENNReal.ofReal (b * wsum ξ l + ε) ∧
      (c : ℝ≥0∞) * D (x, y) + ENNReal.ofReal (δ₁ * wsum ξ l) ≤ Λ ∧
      ENNReal.ofReal (c₂ * a * wsum ξ l) ≤ Λ
  have hP' : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, P N ε := by
    intro ε hε
    obtain ⟨ρ, hρ, h1⟩ := modulus hD x (half_pos hε)
    obtain ⟨ρ', hρ', h2⟩ := modulus hD y (half_pos hε)
    have hr' := hr.const_mul (2 * (g.outer + 2 * g.clearance) + 1)
    rw [mul_zero] at hr'
    filter_upwards [hr'.eventually_lt_const (lt_min hρ hρ')] with N hN
    have hSne : (S N).Nonempty := by
      obtain ⟨s, hs, -⟩ := (hcov N).1.1 x hP.2.2.1
      exact ⟨s, hs⟩
    obtain ⟨l, hl, hl'⟩ := one_chain (ξ := ξ) hSne
      (c := fun n => min ((cost n - X) / δ₁) (cost n / (c₂ * a))) (B := B / (c₂ * a))
      (Q := fun l => D (x, y) ≤ ENNReal.ofReal (b * wsum ξ l + 2 * (ε / 2)))
      (hB'.mono fun n hn => (min_le_right _ _).trans (div_le_div_of_nonneg_right hn hca.le))
      (fun η hη => by
        have hm : 0 < min δ₁ (c₂ * a) := lt_min hδ₁0 hca
        have hη' : 0 < min δ₁ (c₂ * a) * η / 2 := by positivity
        obtain ⟨η', hηe⟩ : ∃ η' : ℝ≥0, (η' : ℝ) = min δ₁ (c₂ * a) * η / 2 := ⟨⟨_, hη'.le⟩, rfl⟩
        have hf := fixed_cover hE hpu hD hmesh hA hg hgo hd hδ hdδ hb hcc hcc' hδ₁0 hδ₁ hlow
          (hcov N) hP hB (half_pos hε)
          (fun z hz => h1 z (hz.trans_le (min_le_left _ _)))
          (fun z hz => h2 z (hz.trans_le (min_le_right _ _))) hN
          (η := η') (NNReal.coe_pos.1 (hηe ▸ hη'))
        filter_upwards [hf, href.eventually (lt_mem_nhds (sub_lt_self X hη'))] with n ⟨l, k1, k2, k3⟩ k4
        refine ⟨l, k1, ?_⟩
        rw [hηe] at k2 k3
        have m1 := mul_le_mul_of_nonneg_right (min_le_left δ₁ (c₂ * a)) hη.le
        have m2 := mul_le_mul_of_nonneg_right (min_le_right δ₁ (c₂ * a)) hη.le
        have m3 : (0 : ℝ) ≤ (l.length : ℝ) + 1 := by positivity
        have n1 := mul_le_mul_of_nonneg_left m1 m3
        have n2 := mul_le_mul_of_nonneg_left m2 m3
        refine le_min ?_ ?_
        · rw [le_div_iff₀ hδ₁0]
          change _ ≤ cost n - X
          change _ ≤ cost n - _ at k2
          linarith
        · rw [le_div_iff₀ hca]
          change _ ≤ cost n at k3
          linarith)
    refine ⟨l, by rwa [mul_div_cancel₀ _ two_ne_zero] at hl, ?_, ?_⟩
    · have h3 : ENNReal.ofReal (X + δ₁ * wsum ξ l) ≤ Λ := by
        rw [hΛ, hcost]
        refine le_liminf_of_loss fun δ' hδ' => ?_
        filter_upwards [hl' (δ' / δ₁) (div_pos hδ' hδ₁0)] with n hn
        have := (le_div_iff₀ hδ₁0).1 (hn.trans (min_le_left _ _))
        rw [sub_mul, div_mul_cancel₀ _ hδ₁0.ne'] at this
        linarith
      rwa [ENNReal.ofReal_add hX0 (mul_nonneg hδ₁0.le (wsum_nonneg ξ l)), hX,
        ENNReal.ofReal_toReal hct] at h3
    · rw [hΛ, hcost]
      refine le_liminf_of_loss fun δ' hδ' => ?_
      filter_upwards [hl' (δ' / (c₂ * a)) (div_pos hδ' hca)] with n hn
      have := (le_div_iff₀ hca).1 (hn.trans (min_le_right _ _))
      rw [sub_mul, div_mul_cancel₀ _ hca.ne'] at this
      linarith
  have hfin : D (x, y) ≠ ∞ := by
    obtain ⟨N, l, hl, -⟩ := (hP' 1 one_pos).exists
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hl
  obtain ⟨e, he, hPe⟩ := diagonal (P := P)
    (fun N s t hst ⟨l, hl, hl'⟩ => ⟨l, hl.trans (ENNReal.ofReal_le_ofReal (by linarith)), hl'⟩)
    (fun N => ⟨(D (x, y)).toReal, [], by simp [wsum, ENNReal.ofReal_toReal hfin],
      by simpa [wsum] using hlowxy, by simp [wsum]⟩) hP'
  choose l hl hl' hl'' using hPe
  refine ⟨fun N => ledger (l N), fun _ => 0, e, tendsto_const_nhds, he,
    fun N => ⟨?_, fun i => ((l N)[i]).2, ?_, ?_, ?_⟩, ?_⟩
  · exact ⟨fun _ => le_rfl, fun _ _ _ => le_rfl⟩
  · rw [ledger_weight, ENNReal.ofReal_zero, add_zero]; exact hl' N
  · rw [ledger_weight]; exact hl N
  · intro m hm hmS
    have h1 := (hl'' N).trans hΛB
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff B.coe_nonneg] at h1
    have h2 := mul_le_mul_of_nonneg_left (length_wsum hmS (l N)) hca.le
    rw [le_div_iff₀ (mul_pos hca hm)]
    change ((l N).length : ℝ) * (c₂ * a * m) ≤ B
    linarith
  · have hlim : Tendsto (fun N => Λ + ENNReal.ofReal (δ₁ / b * e N)) atTop (𝓝 Λ) := by
      have h1 := ENNReal.tendsto_ofReal (he.const_mul (δ₁ / b))
      rw [mul_zero, ENNReal.ofReal_zero] at h1
      simpa using (tendsto_const_nhds (x := Λ)).add h1
    refine ge_of_tendsto' hlim fun N => ?_
    have hkb : 0 ≤ δ₁ / b := (div_pos hδ₁0 hb).le
    calc ENNReal.ofReal ((c : ℝ) + δ₁ / b) * D (x, y)
        = (c : ℝ≥0∞) * D (x, y) + ENNReal.ofReal (δ₁ / b) * D (x, y) := by
          rw [ENNReal.ofReal_add c.coe_nonneg hkb, ENNReal.ofReal_coe_nnreal, add_mul]
      _ ≤ (c : ℝ≥0∞) * D (x, y) +
          ENNReal.ofReal (δ₁ / b) * ENNReal.ofReal (b * wsum ξ (l N) + e N) := by
          gcongr; exact hl N
      _ = (c : ℝ≥0∞) * D (x, y) + ENNReal.ofReal (δ₁ * wsum ξ (l N) + δ₁ / b * e N) := by
        rw [← ENNReal.ofReal_mul hkb]; congr 2; field_simp
      _ ≤ (c : ℝ≥0∞) * D (x, y) +
          (ENNReal.ofReal (δ₁ * wsum ξ (l N)) + ENNReal.ofReal (δ₁ / b * e N)) := by
          gcongr; exact ENNReal.ofReal_add_le
      _ ≤ _ := by rw [← add_assoc]; exact add_le_add (hl' N) le_rfl

end CriticalFK.P373
