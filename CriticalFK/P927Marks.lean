import CriticalFK.P110Mob
import CriticalFK.P112Parent
import MoT.S13C0A

/-! The two ends of a chord chart of the disk are different points of the circle.
Hence the parent chart is the identity as soon as the marks are not valid. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P927
open S05

theorem ratio_ne {A B : ℂ} (hB : B ≠ 0) (h : A / B + Complex.I ≠ 0) :
    A + Complex.I * B ≠ 0 := by
  intro h0
  apply h
  rw [eq_neg_of_add_eq_zero_left h0, neg_div, mul_div_cancel_right₀ _ hB, neg_add_cancel]

theorem mo_ratio {A B : ℂ} (hB : B ≠ 0) (h : A + Complex.I * B ≠ 0) :
    P110.Mo 1 Complex.I (A / B) =
      Complex.I * (Complex.I * A + B) / (A + Complex.I * B) := by
  have h1 : Complex.I * (A / B) + 1 = (Complex.I * A + B) / B := by field_simp
  have h2 : A / B + Complex.I = (A + Complex.I * B) / B := by field_simp
  rw [P110.Mo, h1, h2, one_mul, mul_div_assoc, mul_div_assoc, div_div_div_cancel_right₀ hB]

theorem chord_formula {f : SphereMap} {x y : ℂ} (hf : ChordChart f disc (pt x) (pt y)) :
    ∃ a b c d : ℝ, 0 < a * d - b * c ∧ ∀ z ∈ IGBlueprint.H,
      ((a * z + b : ℂ) + Complex.I * (c * z + d)) ≠ 0 ∧
      f (pt z) = pt (Complex.I * (Complex.I * (a * z + b) + (c * z + d)) /
        ((a * z + b) + Complex.I * (c * z + d))) := by
  have hg := P110.moS_chart (x := 1) (m := Complex.I) (by simp) (by simp) (by simp)
  have hU : pole ∉ disc := by
    rintro ⟨z, -, hz⟩
    exact OnePoint.coe_ne_infty z hz
  obtain ⟨a, b, c, d, hdet, h, -⟩ := MoT.S13C0.exists_mobius hf hg hU
  refine ⟨a, b, c, d, hdet, fun z hz => ?_⟩
  have hz' : 0 < z.im := hz
  have hcd : (c * z + d : ℂ) ≠ 0 := by
    intro h0
    have h1 := congrArg Complex.im h0
    have h2 := congrArg Complex.re h0
    simp at h1 h2
    rcases h1 with h1 | h1
    · subst h1; simp at h2; subst h2; simp at hdet
    · exact hz'.ne' h1
  have hm := QuantumZipper.CA.realMobius_mem_H hdet hz
  have hden : (a * z + b) / (c * z + d) + Complex.I ≠ 0 :=
    P110.mo_den (m := Complex.I) (by simp) (le_of_lt hm)
  have hne := ratio_ne hcd hden
  refine ⟨hne, ?_⟩
  rw [h z hz, P110.moS_pt, mo_ratio hcd hne]

theorem unit_ratio {p q : ℝ} (h : (p : ℂ) + Complex.I * q ≠ 0) :
    ‖Complex.I * (Complex.I * p + q) / ((p : ℂ) + Complex.I * q)‖ = 1 := by
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 h), norm_mul, Complex.norm_I, one_mul]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]
  ring

theorem real_pair_ne {p q : ℝ} (h : p ≠ 0 ∨ q ≠ 0) : (p : ℂ) + Complex.I * q ≠ 0 := by
  intro h0
  have h1 := congrArg Complex.re h0
  have h2 := congrArg Complex.im h0
  simp at h1 h2
  tauto

theorem chord_ends {f : SphereMap} {x y : ℂ} (hf : ChordChart f disc (pt x) (pt y)) :
    ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ x ≠ y := by
  obtain ⟨a, b, c, d, hdet, h⟩ := chord_formula hf
  have hbd : (b : ℂ) + Complex.I * d ≠ 0 := real_pair_ne (by
    by_contra hn; push Not at hn; rw [hn.1, hn.2] at hdet; simp at hdet)
  have hac : (a : ℂ) + Complex.I * c ≠ 0 := real_pair_ne (by
    by_contra hn; push Not at hn; rw [hn.1, hn.2] at hdet; simp at hdet)
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  -- the value at zero
  have hx : x = Complex.I * (Complex.I * b + d) / ((b : ℂ) + Complex.I * d) := by
    have h1 : Tendsto (fun s : ℝ => f (pt (Complex.I * s))) (𝓝[>] 0) (𝓝 (f (pt 0))) := by
      have h0 : pt 0 ∈ closure half := by
        simpa [realPt] using (IGBlueprint.Lib.N11_4Tfc.pt_cl.2 (by simp) : pt (0 : ℂ) ∈ closure half)
      refine (hf.1.2 _ h0).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have hc : Continuous fun s : ℝ => pt (Complex.I * s) := hpt.comp (by fun_prop)
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [hpos] with s hs
        exact subset_closure ⟨_, (by show 0 < (Complex.I * (s : ℂ)).im; simpa using hs), rfl⟩
    have h2 : Tendsto (fun s : ℝ => pt (Complex.I *
        (Complex.I * (a * (Complex.I * s) + b) + (c * (Complex.I * s) + d)) /
        ((a * (Complex.I * s) + b) + Complex.I * (c * (Complex.I * s) + d)))) (𝓝[>] 0)
        (𝓝 (pt (Complex.I * (Complex.I * b + d) / ((b : ℂ) + Complex.I * d)))) := by
      refine (hpt.tendsto _).comp ?_
      have hc : ContinuousAt (fun s : ℝ => Complex.I *
          (Complex.I * (a * (Complex.I * s) + b) + (c * (Complex.I * s) + d)) /
          ((a * (Complex.I * s) + b) + Complex.I * (c * (Complex.I * s) + d))) 0 :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hbd)
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have h3 := tendsto_nhds_unique (h1.congr' (by
      filter_upwards [hpos] with s hs
      exact (h _ (by show 0 < (Complex.I * (s : ℂ)).im; simpa using hs)).2)) h2
    exact OnePoint.coe_injective (hf.2.1.symm.trans h3)
  -- the value at infinity
  have hy : y = Complex.I * (Complex.I * a + c) / ((a : ℂ) + Complex.I * c) := by
    have hH (s : ℝ) (hs : 0 < s) : Complex.I * ((s⁻¹ : ℝ) : ℂ) ∈ IGBlueprint.H := by
      show 0 < (Complex.I * ((s⁻¹ : ℝ) : ℂ)).im
      simpa using hs
    have h1 : Tendsto (fun s : ℝ => f (pt (Complex.I * ((s⁻¹ : ℝ) : ℂ)))) (𝓝[>] 0)
        (𝓝 (f pole)) := by
      have ht : Tendsto (fun s : ℝ => pt (Complex.I * ((s⁻¹ : ℝ) : ℂ))) (𝓝[>] 0) (𝓝 pole) := by
        refine OnePoint.tendsto_coe_infty.comp ?_
        rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        have he : (fun s : ℝ => ‖Complex.I * ((s⁻¹ : ℝ) : ℂ)‖) = fun s => |s⁻¹| := by
          funext s; simp
        rw [he]
        exact tendsto_abs_atTop_atTop.comp tendsto_inv_nhdsGT_zero
      have hm : ∀ᶠ s : ℝ in 𝓝[>] 0, pt (Complex.I * ((s⁻¹ : ℝ) : ℂ)) ∈ closure half := by
        filter_upwards [hpos] with s hs using subset_closure ⟨_, hH s hs, rfl⟩
      exact (hf.1.2 _ (mem_closure_of_tendsto ht hm |> fun h => by
        simpa only [closure_closure] using h)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨ht, hm⟩)
    have h2 : Tendsto (fun s : ℝ => pt (Complex.I *
        (Complex.I * (a * Complex.I + b * s) + (c * Complex.I + d * s)) /
        ((a * Complex.I + b * s) + Complex.I * (c * Complex.I + d * s)))) (𝓝[>] 0)
        (𝓝 (pt (Complex.I * (Complex.I * a + c) / ((a : ℂ) + Complex.I * c)))) := by
      refine (hpt.tendsto _).comp ?_
      have hne : (a * Complex.I : ℂ) + Complex.I * (c * Complex.I) ≠ 0 := by
        have := mul_ne_zero Complex.I_ne_zero hac
        intro h0; apply this; linear_combination h0
      have hc : ContinuousAt (fun s : ℝ => Complex.I *
          (Complex.I * (a * Complex.I + b * s) + (c * Complex.I + d * s)) /
          ((a * Complex.I + b * s) + Complex.I * (c * Complex.I + d * s))) 0 :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hne)
      convert hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)) using 2
      simp only [Complex.ofReal_zero, mul_zero, add_zero]
      rw [div_eq_div_iff hac hne]
      ring
    have h3 := tendsto_nhds_unique (h1.congr' (by
      filter_upwards [hpos] with s hs
      obtain ⟨hn, he⟩ := h _ (hH s hs)
      rw [he]
      congr 1
      have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      have hn' : (a * Complex.I + b * s : ℂ) + Complex.I * (c * Complex.I + d * s) ≠ 0 := by
        intro h0; apply hn; push_cast; field_simp; linear_combination h0
      rw [div_eq_div_iff hn hn']
      push_cast
      field_simp)) h2
    exact OnePoint.coe_injective (hf.2.2.symm.trans h3)
  refine ⟨hx ▸ unit_ratio hbd, hy ▸ unit_ratio hac, fun he => ?_⟩
  rw [hx, hy, div_eq_div_iff hbd hac] at he
  have h1 := congrArg Complex.im he
  simp at h1
  nlinarith

theorem parentChart_invalid {d : MarkedD} (hd : ¬ P112.Marks d) : parentChart d = id := by
  apply dite_eq_right
  rintro ⟨f, hf, -⟩
  exact hd (chord_ends hf)

end CriticalFK.P927
