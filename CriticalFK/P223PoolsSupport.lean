import CriticalFK.P223PoolsBasic

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal Classical
namespace CriticalFK.P223
open S11
variable {E : Type} [MeasurableSpace E]

theorem categoryLaw_ae (L : SourceLayout E) (s c : ℕ) :
    ∀ᵐ n ∂categoryLaw L s c, ∀ k, n = k + 1 →
      k ∈ L.slots s c ∧ 0 < L.common k univ := by
  rw [categoryLaw, ae_add_measure_iff]
  constructor
  · rw [ae_finsetSum_measure_iff]
    intro k hk
    by_cases h : L.common k univ = 0
    · simp [h]
    · apply Measure.ae_smul_measure
      apply (ae_dirac_iff (by measurability)).2
      intro j hj
      have : k = j := Nat.add_right_cancel hj
      subst j
      exact ⟨hk, pos_iff_ne_zero.2 h⟩
  · apply Measure.ae_smul_measure
    apply (ae_dirac_iff (by measurability)).2
    intro k hk
    omega

theorem selector_map (e₀ : E) (L : SourceLayout E) (hL : L.Valid) (s c : ℕ) :
    (sourceSeedLaw e₀ L).map (fun ω => ω.2.1 s c) = categoryLaw L s c := by
  letI : ∀ s c, IsProbabilityMeasure (categoryLaw L s c) := categoryLaw_probability L hL
  change (sourceSeedLaw e₀ L).map
    ((fun a : ℕ → ℕ → ℕ => a s c) ∘ (Prod.fst ∘ Prod.snd)) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [sourceSeedLaw, Measure.map_snd_prod, measure_univ, one_smul,
    Measure.map_fst_prod]
  change (Measure.infinitePi (fun s => Measure.infinitePi (categoryLaw L s))).map
    ((fun a : ℕ → ℕ => a c) ∘ (fun a => a s)) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop),
    Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]

theorem selectors_valid (e₀ : E) (L : SourceLayout E) (hL : L.Valid) :
    ∀ᵐ ω ∂sourceSeedLaw e₀ L, ∀ s c k, ω.2.1 s c = k + 1 →
      k ∈ L.slots s c ∧ 0 < L.common k univ ∧ sourceAt ω s c = ω.1 k := by
  have heach (s c : ℕ) : ∀ᵐ ω ∂sourceSeedLaw e₀ L,
      ∀ k, ω.2.1 s c = k + 1 → k ∈ L.slots s c ∧ 0 < L.common k univ := by
    apply ae_of_ae_map (p := fun n => ∀ k, n = k + 1 →
      k ∈ L.slots s c ∧ 0 < L.common k univ)
      (show Measurable (fun ω : SourceSeeds E => ω.2.1 s c) from by
      fun_prop).aemeasurable
    rw [selector_map e₀ L hL]
    exact categoryLaw_ae L s c
  filter_upwards [ae_all_iff.2 fun s => ae_all_iff.2 (heach s)] with ω hω
  intro s c k hk
  exact ⟨(hω s c k hk).1, (hω s c k hk).2, by simp [sourceAt, hk]⟩

theorem densePool_hits (e₀ : E) [TopologicalSpace E] [SecondCountableTopology E]
    [BorelSpace E] (ν : Measure E) (h0 : 0 < ν univ) (hfin : ν univ < ⊤) :
    ∀ᵐ pool ∂densePoolLaw e₀ ν,
      ∀ V : Set E, IsOpen V → ν V ≠ 0 → ∃ n, pool n ∈ V := by
  have hs : seedLaw e₀ ν = lengthSampling ν := by simp [seedLaw, h0, hfin]
  haveI : IsProbabilityMeasure (densePoolLaw e₀ ν) := by
    dsimp [densePoolLaw]; infer_instance
  have hd := P04.iid_ae_support_subset_closure_range (densePoolLaw e₀ ν)
    (seedLaw e₀ ν) (fun n pool => pool n) measurable_pi_apply
    (iIndepFun_infinitePi (X := fun _ y => y) (by fun_prop))
    (fun n => Measure.infinitePi_map_eval _ n)
  filter_upwards [hd] with pool hp
  intro V hV hpos
  have hm : 0 < seedLaw e₀ ν V := by
    rw [hs, lengthSampling, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.2 hfin.ne) hpos
  obtain ⟨x, hxV, hxs⟩ := Measure.nonempty_inter_support_of_pos hm
  obtain ⟨y, hyV, n, rfl⟩ := (mem_closure_iff.1 (hp hxs)) V hV hxV
  exact ⟨n, hyV⟩

end CriticalFK.P223
