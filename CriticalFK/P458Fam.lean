import CriticalFK.P458Kern
import CriticalFK.P458Meas

/-! P458, part 7: almost surely all chains of a recursive family are good, and all beads have their lengths in a given set of full measure. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P458
open S42 S41

variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {n1 n3 : ℝ → ℝ → ℝ≥0∞} {c : ℝ} {Q B : ℝ × ℝ → Measure OChain}
  {J : Measure Ω} {a : ι → Ω → ℝ} {T : Ω → ℝ} {N : ι → Ω → Nest}

/-- The samples: starts, trunk length, nests. -/
abbrev Smp (ι : Type) := ((ι → ℝ) × ℝ) × (ι → Nest)

def smp (a : ι → Ω → ℝ) (T : Ω → ℝ) (N : ι → Ω → Nest) (ω : Ω) : Smp ι := ((fun i => a i ω, T ω), fun i => N i ω)

omit [Fintype ι] in
theorem meas_smp_node (i : ι) (σ : List ℕ) : Measurable fun x : Smp ι => x.2 i σ :=
  (meas_node σ).comp ((measurable_pi_apply i).comp measurable_snd)

omit [Fintype ι] in
theorem meas_smp_row (i : ι) (σ : List ℕ) : Measurable fun x : Smp ι => (x.2 i).row σ :=
  (meas_row σ).comp ((measurable_pi_apply i).comp measurable_snd)

omit [Fintype ι] in
theorem meas_mk_row {f : OChain → ℝ≥0∞} (hf : Measurable f) (i : ι) (σ : List ℕ) :
    Measurable fun x : Smp ι => f (Chain.mk ((x.2 i).row σ)) := hf.comp (Chain.measurable_mk.comp (meas_smp_row i σ))

omit [Fintype ι] in
/-- One factor of the clause `step`. -/
theorem meas_factor {f : OChain → ℝ≥0∞} (hf : Measurable f) (i : ι) (σ : List ℕ) :
    Measurable fun x : Smp ι => (x.2 i σ).elim 1 fun _ => f (Chain.mk ((x.2 i).row σ)) := by
  have h : Measurable fun q : Option (ℝ × (ℝ × ℝ)) × ℝ≥0∞ => q.1.elim 1 fun _ => q.2 := meas_elim₂ 1 (f := fun q => q.2) measurable_snd
  exact h.comp ((meas_smp_node i σ).prodMk (meas_mk_row hf i σ))

theorem fam_sm (F : Family n1 Q B J a T N) : AEMeasurable (smp a T N) J := F.meas

/-- An event at the root. -/
theorem root_ae (F : Family n1 Q B J a T N) (i₀ : ι) {G0 : ℝ × ℝ → ℝ≥0∞} {F0 : OChain → ℝ≥0∞} (hG : Measurable G0) (hF : Measurable F0)
    (h : ∀ᵐ p ∂volume.restrict quadrant, G0 p * (n1 p.1 p.2 * ∫⁻ y, F0 y ∂Q p) = 0) :
    ∀ᵐ ω ∂J, G0 (a i₀ ω, T ω) * F0 (Chain.mk ((N i₀ ω).row [])) = 0 := by
  obtain ⟨k, -, -, hk⟩ := F.root
  have hm : ∀ i, Measurable (if i = i₀ then F0 else fun _ => 1) := fun i => by split_ifs; exacts [hF, measurable_const]
  have mG : Measurable fun x : (ι → ℝ) × ℝ => G0 (x.1 i₀, x.2) := hG.comp (((measurable_pi_apply i₀).comp measurable_fst).prodMk measurable_snd)
  have h1 := hk _ (fun i => if i = i₀ then F0 else fun _ => 1) mG hm
  have e : ∀ g : ι → OChain, ∏ i, (if i = i₀ then F0 else fun _ => 1) (g i) = F0 (g i₀) := fun g => by
    rw [Finset.prod_eq_single i₀ (fun i _ hi => by rw [ite_eq_right hi]) (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
  simp only [e] at h1
  have h2 : ∀ᵐ x ∂volume.restrict (univ.pi fun _ : ι => Ioi (0 : ℝ)), ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      G0 (x i₀, t) * (n1 (x i₀) t * ∫⁻ y, F0 y ∂Q (x i₀, t)) = 0 := by
    rw [quad_prod] at h
    have h3 := Measure.ae_ae_of_ae_prod h
    rw [volume_pi, Measure.restrict_pi_pi]
    exact (Measure.quasiMeasurePreserving_eval (fun _ : ι => volume.restrict (Ioi (0 : ℝ))) i₀).ae h3
  have h4 : ∫⁻ x in univ.pi fun _ : ι => Ioi (0 : ℝ), ∫⁻ t in Ioi 0, G0 (x i₀, t) *
      ∏ i, (n1 (x i) t * ∫⁻ y, (if i = i₀ then F0 else fun _ => 1) y ∂Q (x i, t)) = 0 := by
    rw [lintegral_congr_ae (h2.mono fun x hx => ?_), lintegral_zero]
    rw [lintegral_congr_ae (hx.mono fun t ht => ?_), lintegral_zero]
    rcases mul_eq_zero.1 ht with h5 | h5
    · rw [h5, zero_mul]
    · rw [Finset.prod_eq_zero (Finset.mem_univ i₀), mul_zero]
      simpa using h5
  rw [h4, mul_zero] at h1
  have m1 : Measurable fun x : Smp ι => G0 (x.1.1 i₀, x.1.2) * F0 (Chain.mk ((x.2 i₀).row [])) :=
    (mG.comp measurable_fst).mul (meas_mk_row hF i₀ [])
  exact (lintegral_eq_zero_iff' (m1.comp_aemeasurable (fam_sm F))).1 h1

/-- An event at one node. -/
theorem step_ae (F : Family n1 Q B J a T N) (i : ι) {n : ℕ} {σ : List ℕ} (hσ : σ.length = n + 1) {W : Set ℝ≥0∞} {Y : Set OChain}
    (hW : MeasurableSet W) (hY : MeasurableSet Y) (h : ∀ᵐ ω ∂J, ∀ p, N i ω σ = some p → ENNReal.ofReal p.2.2 ∈ W → B p.2 Y = 0) :
    ∀ᵐ ω ∂J, ∀ p, N i ω σ = some p → ENNReal.ofReal p.2.2 ∈ W → Chain.mk ((N i ω).row σ) ∉ Y := by
  have mg : Measurable fun o : Option (ℝ × (ℝ × ℝ)) => o.elim 0 fun p => ind W (ENNReal.ofReal p.2.2) :=
    S04J0.measurable_elim 0 ((measurable_one.indicator hW).comp (by fun_prop))
  have mY : Measurable (ind Y) := measurable_one.indicator hY
  have mG : Measurable fun x : Smp ι => (x.2 i σ).elim 0 fun p => ind W (ENNReal.ofReal p.2.2) := mg.comp (meas_smp_node i σ)
  have h1 := F.step n {(i, σ)} (by simpa using hσ) (fun _ => ind Y) _ (fun _ => mY) mG
  have e : ∀ ω, ((N i ω).upToLevel (n + 1)) σ = N i ω σ := fun ω => ite_eq_left hσ.le
  simp only [Finset.prod_singleton, e] at h1
  have h2 : ∫⁻ ω, ((N i ω σ).elim 0 fun p => ind W (ENNReal.ofReal p.2.2)) * (N i ω σ).elim 1 (fun p => ∫⁻ y, ind Y y ∂B p.2) ∂J = 0 := by
    rw [lintegral_congr_ae (h.mono fun ω hω => ?_), lintegral_zero]
    cases hN : N i ω σ with
    | none => simp
    | some p =>
      simp only [Option.elim_some]
      by_cases hp : ENNReal.ofReal p.2.2 ∈ W
      · rw [ind, ind, lintegral_indicator_one hY, hω p hN hp, mul_zero]
      · rw [ind, indicator_of_notMem hp, zero_mul]
  rw [h2] at h1
  have h3 := (lintegral_eq_zero_iff' ((mG.mul (meas_factor mY i σ)).comp_aemeasurable (fam_sm F))).1 h1
  filter_upwards [h3] with ω hω p hp hW' hY'
  have h4 : ((N i ω σ).elim 0 fun p => ind W (ENNReal.ofReal p.2.2)) * (N i ω σ).elim 1 (fun _ => ind Y (Chain.mk ((N i ω).row σ))) = 0 := hω
  rw [hp, Option.elim_some, Option.elim_some, ind, ind, indicator_of_mem hW', indicator_of_mem hY'] at h4
  simp at h4

variable (H : Masses n1 n3 c) (hQ : IsChainKernel n1 n3 Q) (hB : IsBeadKernel n3 B) (F : Family n1 Q B J a T N)
include H hQ hB F

/-- **All chains of the level `n` are good**, their beads lie in `A`. -/
theorem level_good (n : ℕ) : ∀ A : Set (ℝ × ℝ), MeasurableSet A → (∀ᵐ p ∂beadM n3, p ∈ A) → ∀ (i : ι) (σ : List ℕ), σ.length = n →
    ∀ᵐ ω ∂J, ∀ p, N i ω σ = some p → Chain.mk ((N i ω).row σ) ∈ CGood A ∧ ctrunk (Chain.mk ((N i ω).row σ)) = ENNReal.ofReal p.2.2 := by
  induction n with
  | zero =>
    intro A mA hA i σ hσ
    obtain rfl := List.length_eq_zero_iff.1 hσ
    have h1 : ∀ j, ∀ᵐ ω ∂J, ind (U j) (ENNReal.ofReal (T ω)) * ind (V A j) (Chain.mk ((N i ω).row [])) = 0 := fun j => by
      refine root_ae F i (G0 := fun p => ind (U j) (ENNReal.ofReal p.2)) (F0 := ind (V A j))
        ((measurable_one.indicator (meas_U j)).comp (by fun_prop)) (measurable_one.indicator (meas_V mA j)) ?_
      have h2 := nice_Q H hQ mA hA
      rw [ae_withDensity_iff H.meas1] at h2
      filter_upwards [h2] with p hp
      by_cases h0 : n1 p.1 p.2 = 0
      · rw [h0, zero_mul, mul_zero]
      · by_cases hU : ENNReal.ofReal p.2 ∈ U j
        · rw [ind, ind, lintegral_indicator_one (meas_V mA j), hp h0 j hU, mul_zero, mul_zero]
        · rw [ind, indicator_of_notMem hU, zero_mul]
    filter_upwards [ae_all_iff.2 h1, F.top] with ω hω htop p hp
    rw [htop i] at hp
    obtain rfl := Option.some.inj hp
    refine rect_iff.1 fun j h2 h3 => ?_
    have h4 := hω j
    rw [ind, ind, indicator_of_mem h2, indicator_of_mem h3] at h4
    simp at h4
  | succ n ih =>
    intro A mA hA i σ hσ
    obtain ⟨A', hA', mA', hA0⟩ := ae_iff_exists_measurableSet_conull (nice_B H hB mA hA)
    cases σ with
    | nil => simp at hσ
    | cons k τ =>
      have h1 := ih A' mA' hA0 i τ (by simpa using hσ)
      have h2 : ∀ᵐ ω ∂J, ∀ p, N i ω (k :: τ) = some p → Nice B A p.2 := by
        filter_upwards [h1, F.dead] with ω hω hd p hp
        cases hτ : N i ω τ with
        | none => rw [hd i τ k hτ] at hp; cases hp
        | some q => exact hA' _ ((mk_good.1 (hω q hτ).1).2 k p hp)
      have h3 : ∀ j, ∀ᵐ ω ∂J, ∀ p, N i ω (k :: τ) = some p → ENNReal.ofReal p.2.2 ∈ U j → Chain.mk ((N i ω).row (k :: τ)) ∉ V A j :=
        fun j => step_ae F i hσ (meas_U j) (meas_V mA j) (h2.mono fun ω hω p hp hU => hω p hp j hU)
      filter_upwards [ae_all_iff.2 h3] with ω hω p hp
      exact rect_iff.1 fun j => hω j p hp

/-- All beads have their lengths in `A`. -/
theorem beads_in {A : Set (ℝ × ℝ)} (hA : ∀ᵐ p ∂beadM n3, p ∈ A) :
    ∀ᵐ ω ∂J, ∀ i k τ p, N i ω (k :: τ) = some p → p.2 ∈ A := by
  obtain ⟨A', hA', mA', hA0⟩ := ae_iff_exists_measurableSet_conull hA
  have h : ∀ᵐ ω ∂J, ∀ (i : ι) (τ : List ℕ), ∀ p, N i ω τ = some p → Chain.mk ((N i ω).row τ) ∈ CGood A' ∧ ctrunk (Chain.mk ((N i ω).row τ)) = ENNReal.ofReal p.2.2 :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun τ => level_good H hQ hB F _ A' mA' hA0 i τ rfl
  filter_upwards [h, F.dead] with ω hω hd i k τ p hp
  cases hτ : N i ω τ with
  | none => rw [hd i τ k hτ] at hp; cases hp
  | some q => exact hA' _ ((mk_good.1 (hω i τ q hτ).1).2 k p hp)

/-- **Almost surely all nests are good.** -/
theorem family_good : ∀ᵐ ω ∂J, ∀ i, GoodNest (N i ω) := by
  have h : ∀ᵐ ω ∂J, ∀ (i : ι) (τ : List ℕ), ∀ p, N i ω τ = some p → Chain.mk ((N i ω).row τ) ∈ CGood univ ∧ ctrunk (Chain.mk ((N i ω).row τ)) = ENNReal.ofReal p.2.2 :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun τ => level_good H hQ hB F _ univ MeasurableSet.univ (ae_of_all _ fun _ => mem_univ _) i τ rfl
  have hpos : ∀ᵐ ω ∂J, ∀ i, 0 < a i ω ∧ 0 < T ω := ae_all_iff.2 fun i => by
    have h1 := root_ae F i (G0 := ind quadrantᶜ) (F0 := fun _ => 1) (measurable_one.indicator measurableSet_quadrant.compl) measurable_const
      ((ae_restrict_mem measurableSet_quadrant).mono fun p hp => by rw [ind, indicator_of_notMem (by simpa using hp), zero_mul])
    filter_upwards [h1] with ω hω
    by_contra hn
    have h2 : (a i ω, T ω) ∈ quadrantᶜ := fun h2 => hn ⟨h2.1, h2.2⟩
    rw [ind, indicator_of_mem h2] at hω
    simp at hω
  filter_upwards [h, hpos, F.dead, F.top] with ω h1 h2 h3 h4 i
  refine ⟨⟨_, h4 i, h2 i⟩, h3 i, fun σ hσ => ?_, fun σ p hp => (h1 i σ p hp).2⟩
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hσ
  exact (mk_good.1 (h1 i σ p hp).1).1

end CriticalFK.P458
