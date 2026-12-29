import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic

/-! Step 1 of `FreeStrands`: a function which changes only inside one strand, found by lifting a circle-valued
function on a convex domain to the reals. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace CriticalFK.P301

/-- An integer-valued difference is constant on a preconnected set. -/
theorem int_const {V : Set ℂ} (hV : IsPreconnected V) {h : ℂ → ℝ} (hc : ContinuousOn h V)
    (hi : ∀ w ∈ V, ∃ n : ℤ, h w = n) {a b : ℂ} (ha : a ∈ V) (hb : b ∈ V) : h a = h b := by
  have hT : IsDiscrete (range ((↑) : ℤ → ℝ)) :=
    Int.isClosedEmbedding_coe_real.isEmbedding.isDiscrete_range
  exact hV.constant_of_mapsTo hT hc (fun w hw => by
    obtain ⟨n, hn⟩ := hi w hw
    exact ⟨n, hn.symm⟩) ha hb

/-- The lift: equal to `f` on `V`, integer valued off `V`. -/
theorem exists_lift {S V : Set ℂ} {f : ℂ → ℝ} (hSo : IsOpen S) (hS : Convex ℝ S)
    (hVo : IsOpen V) (hVS : V ⊆ S) (hV : IsPreconnected V) (hVn : V.Nonempty)
    (hf : ContinuousOn f S)
    (hsep : ∀ w ∈ S, w ∉ V → ∀ᶠ w' in 𝓝 w, w' ∈ V → f w' = 0 ∨ f w' = 1) :
    ∃ φ : ℂ → ℝ, ContinuousOn φ S ∧ (∀ w ∈ V, φ w = f w) ∧
      ∀ w ∈ S, w ∉ V → ∃ m : ℤ, ∀ᶠ w' in 𝓝 w, φ w' = m := by
  classical
  obtain ⟨v, hv⟩ := hVn
  let θ : S → AddCircle (1 : ℝ) := fun w => if (w : ℂ) ∈ V then ((f w : ℝ) : AddCircle (1 : ℝ)) else 0
  have hθ0 : ∀ w ∈ S, w ∉ V → ∀ᶠ w' in 𝓝 w, ∀ h : w' ∈ S, θ ⟨w', h⟩ = 0 := by
    intro w hw hwV
    filter_upwards [hsep w hw hwV] with w' h' hS'
    by_cases hw' : w' ∈ V
    · rcases h' hw' with h | h
      · simp [θ, hw', h]
      · simp [θ, hw', h]
    · simp [θ, hw']
  have hθ : Continuous θ := by
    rw [continuous_iff_continuousAt]
    rintro ⟨w, hw⟩
    by_cases hwV : w ∈ V
    · have h1 : ContinuousAt (fun x : S => ((f x : ℝ) : AddCircle (1 : ℝ))) ⟨w, hw⟩ :=
        (AddCircle.continuous_mk' (1 : ℝ)).continuousAt.comp
          ((hf.comp_continuous continuous_subtype_val fun x => x.2).continuousAt)
      refine h1.congr ?_
      filter_upwards [(hVo.preimage continuous_subtype_val).mem_nhds
        (show (⟨w, hw⟩ : S) ∈ Subtype.val ⁻¹' V from hwV)] with x hx
      have hx' : (x : ℂ) ∈ V := hx
      simp [θ, hx']
    · have h1 : θ =ᶠ[𝓝 (⟨w, hw⟩ : S)] fun _ => 0 := by
        have h2 : Tendsto (Subtype.val : S → ℂ) (𝓝 ⟨w, hw⟩) (𝓝 w) :=
          continuous_subtype_val.continuousAt
        have := h2.eventually (hθ0 w hw hwV)
        filter_upwards [this] with x hx
        exact hx x.2
      exact continuousAt_const.congr h1.symm
  let : ContractibleSpace S := hS.contractibleSpace ⟨v, hVS hv⟩
  let : LocallyPathConnectedSpace S := hSo.locallyPathConnectedSpace
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    ⟨θ, hθ⟩ ⟨v, hVS hv⟩ (f v) (by simp [θ, hv])
  have hF' : ∀ x : S, ((F x : ℝ) : AddCircle (1 : ℝ)) = θ x := fun x => congrFun hF x
  let φ : ℂ → ℝ := fun w => if h : w ∈ S then F ⟨w, h⟩ else 0
  have hφ : ∀ x : S, φ x = F x := fun x => by simp [φ, x.2]
  have hφc : ContinuousOn φ S := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact F.continuous.congr fun x => (hφ x).symm
  have hint : ∀ x : S, θ x = 0 → ∃ m : ℤ, φ x = m := by
    intro x hx
    have := (hF' x).trans hx
    rw [AddCircle.coe_eq_zero_iff] at this
    obtain ⟨m, hm⟩ := this
    exact ⟨m, by rw [hφ, ← hm]; simp⟩
  refine ⟨φ, hφc, ?_, ?_⟩
  · intro w hw
    have hd : ∀ u ∈ V, ∃ n : ℤ, (φ u - f u) = n := by
      intro u hu
      have h1 := hF' ⟨u, hVS hu⟩
      have h2 : θ ⟨u, hVS hu⟩ = ((f u : ℝ) : AddCircle (1 : ℝ)) := by simp [θ, hu]
      rw [h2, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h1
      obtain ⟨m, hm⟩ := h1
      refine ⟨m, ?_⟩
      rw [hφ ⟨u, hVS hu⟩, ← hm]
      simp
    have h0 : φ w - f w = φ v - f v :=
      int_const hV ((hφc.mono hVS).sub (hf.mono hVS)) hd hw hv
    have h1 : φ v = f v := by rw [hφ ⟨v, hVS hv⟩, hF0]
    linarith
  · intro w hw hwV
    obtain ⟨m, hm⟩ := hint ⟨w, hw⟩ (by simp [θ, hwV])
    refine ⟨m, ?_⟩
    have hcw : ContinuousAt φ w := hφc.continuousAt (hSo.mem_nhds hw)
    have hnear : ∀ᶠ w' in 𝓝 w, |φ w' - φ w| < 1 := by
      have := Metric.tendsto_nhds.1 hcw 1 one_pos
      simpa only [Real.dist_eq] using this
    filter_upwards [hnear, hθ0 w hw hwV, hSo.mem_nhds hw] with w' h1 h2 h3
    obtain ⟨n, hn⟩ := hint ⟨w', h3⟩ (h2 h3)
    have hn' : φ w' = n := hn
    have hm' : φ w = m := hm
    rw [hn', hm'] at h1
    have h4 : |n - m| < 1 := by exact_mod_cast h1
    have h5 : n = m := by
      rw [Int.abs_lt_one_iff] at h4
      omega
    rw [hn', h5]

/-- **The function of one strand.** It vanishes on `A`, its gradient is that of `f` inside `V` and zero outside, and it is
`1` at one of the two ends of `V`. -/
theorem exists_strand {S V A : Set ℂ} {f : ℂ → ℝ} (hSo : IsOpen S) (hS : Convex ℝ S)
    (hVo : IsOpen V) (hVS : V ⊆ S) (hV : IsPreconnected V) (hVn : V.Nonempty)
    (hf : ContDiffOn ℝ 1 f S) (hf01 : ∀ w, 0 ≤ f w ∧ f w ≤ 1)
    (hsep : ∀ w ∈ S, w ∉ V → ∀ᶠ w' in 𝓝 w, w' ∈ V → f w' = 0 ∨ f w' = 1)
    (hA : IsConnected A) (hAS : A ⊆ S) (hAV : ∀ w ∈ A, w ∉ V) :
    ∃ g : ℂ → ℝ, ContDiffOn ℝ 1 g S ∧ (∀ w, 0 ≤ g w ∧ g w ≤ 1) ∧ (∀ w ∈ A, g w = 0) ∧
      (∀ w ∈ S, w ∈ V → ‖fderiv ℝ g w‖ ≤ ‖fderiv ℝ f w‖) ∧
      (∀ w ∈ S, w ∉ V → fderiv ℝ g w = 0) ∧
      (∀ w ∈ S, 0 < g w → g w < 1 → 0 < f w ∧ f w < 1) ∧
      ((∀ w ∈ V, f w = 1 → g w = 1) ∨ (∀ w ∈ V, f w = 0 → g w = 1)) := by
  obtain ⟨φ, hφc, hφV, hφo⟩ := exists_lift hSo hS hVo hVS hV hVn hf.continuousOn hsep
  obtain ⟨a, ha⟩ := hA.nonempty
  obtain ⟨m, hm⟩ := hφo a (hAS ha) (hAV a ha)
  have hma : φ a = m := hm.self_of_nhds
  have hφA : ∀ w ∈ A, φ w = m := by
    intro w hw
    rw [← hma]
    exact int_const hA.isPreconnected (hφc.mono hAS) (fun u hu => by
      obtain ⟨n, hn⟩ := hφo u (hAS hu) (hAV u hu)
      exact ⟨n, hn.self_of_nhds⟩) hw ha
  let g : ℂ → ℝ := fun w => min 1 |φ w - m|
  have hgo : ∀ w ∈ S, w ∉ V → ∃ c : ℝ, (c = 0 ∨ c = 1) ∧ g =ᶠ[𝓝 w] fun _ => c := by
    intro w hw hwV
    obtain ⟨n, hn⟩ := hφo w hw hwV
    refine ⟨min 1 |(n : ℝ) - m|, ?_, ?_⟩
    · by_cases h : n = m
      · left; simp [h]
      · right
        apply min_eq_left
        have : (1 : ℤ) ≤ |n - m| := Int.one_le_abs (sub_ne_zero.2 h)
        exact_mod_cast this
    · filter_upwards [hn] with w' hw'
      simp [g, hw']
  have hgV : (∀ w ∈ V, g w = f w) ∨ (∀ w ∈ V, g w = 1 - f w) ∨ (∀ w ∈ V, g w = 1) := by
    rcases lt_trichotomy m 0 with h | h | h
    · right; right
      intro w hw
      have h1 : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
      simp only [g, hφV w hw]
      apply min_eq_left
      rw [abs_of_nonneg (by linarith [(hf01 w).1])]
      linarith [(hf01 w).1]
    · left
      intro w hw
      simp only [g, hφV w hw, h, Int.cast_zero, sub_zero, abs_of_nonneg (hf01 w).1]
      exact min_eq_right (hf01 w).2
    · rcases eq_or_lt_of_le (show 1 ≤ m by omega) with h' | h'
      · right; left
        intro w hw
        simp only [g, hφV w hw, ← h', Int.cast_one]
        rw [abs_of_nonpos (by linarith [(hf01 w).2]), min_eq_right (by linarith [(hf01 w).1])]
        ring
      · right; right
        intro w hw
        have h1 : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : (2 : ℤ) ≤ m)
        simp only [g, hφV w hw]
        apply min_eq_left
        rw [abs_of_nonpos (by linarith [(hf01 w).2])]
        linarith [(hf01 w).2]
  have hgn : ∀ w ∈ V, (g =ᶠ[𝓝 w] f) ∨ (g =ᶠ[𝓝 w] fun u => 1 - f u) ∨ (g =ᶠ[𝓝 w] fun _ => 1) := by
    intro w hw
    have hn := hVo.mem_nhds hw
    rcases hgV with h | h | h
    · left; filter_upwards [hn] with u hu using h u hu
    · right; left; filter_upwards [hn] with u hu using h u hu
    · right; right; filter_upwards [hn] with u hu using h u hu
  refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    have hfw : ContDiffAt ℝ 1 f w := hf.contDiffAt (hSo.mem_nhds hw)
    apply ContDiffAt.contDiffWithinAt
    by_cases hwV : w ∈ V
    · rcases hgn w hwV with h | h | h
      · exact hfw.congr_of_eventuallyEq h
      · exact (contDiffAt_const.sub hfw).congr_of_eventuallyEq h
      · exact contDiffAt_const.congr_of_eventuallyEq h
    · obtain ⟨c, -, h⟩ := hgo w hw hwV
      exact contDiffAt_const.congr_of_eventuallyEq h
  · exact fun w => ⟨le_min zero_le_one (abs_nonneg _), min_le_left _ _⟩
  · intro w hw
    simp [g, hφA w hw]
  · intro w hw hwV
    rcases hgn w hwV with h | h | h
    · rw [h.fderiv_eq]
    · rw [h.fderiv_eq, fderiv_const_sub, norm_neg]
    · rw [h.fderiv_eq]; simp
  · intro w hw hwV
    obtain ⟨c, -, h⟩ := hgo w hw hwV
    rw [h.fderiv_eq]; simp
  · intro w hw h0 h1
    by_cases hwV : w ∈ V
    · rcases hgV with h | h | h
      · rw [h w hwV] at h0 h1; exact ⟨h0, h1⟩
      · rw [h w hwV] at h0 h1; constructor <;> linarith
      · rw [h w hwV] at h1; exact absurd h1 (lt_irrefl _)
    · obtain ⟨c, hc, h⟩ := hgo w hw hwV
      have := h.self_of_nhds
      rw [this] at h0 h1
      rcases hc with rfl | rfl
      · exact absurd h0 (lt_irrefl _)
      · exact absurd h1 (lt_irrefl _)
  · rcases hgV with h | h | h
    · left; intro w hw h1; rw [h w hw, h1]
    · right; intro w hw h1; rw [h w hw, h1, sub_zero]
    · left; intro w hw _; exact h w hw

end CriticalFK.P301
