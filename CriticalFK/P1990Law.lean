import CriticalFK.P1990List

/-! P1990, part 3: **the law of the list in a window** (`loc_law`, `loc_same`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical Topology
namespace CriticalFK.P1990

section List
variable {E : Type} [MeasurableSpace E]

/-- The law of a point given whether it lies in V. -/
def side (p : Measure E) (V : Set E) : Bool → Measure E
  | true => p[|V]
  | false => if p Vᶜ = 0 then p else p[|Vᶜ]

variable {p : Measure E} [IsProbabilityMeasure p] {V : Set E}

theorem side_prob (h0 : p V ≠ 0) (b : Bool) : IsProbabilityMeasure (side p V b) := by
  cases b with
  | true => exact cond_isProbabilityMeasure h0
  | false =>
    unfold side; split_ifs with h
    · infer_instance
    · exact cond_isProbabilityMeasure h

theorem side_mix (hV : MeasurableSet V) (h0 : p V ≠ 0) (S : Set E) : ∫⁻ x, side p V (decide (x ∈ V)) S ∂p = p S := by
  rw [← lintegral_add_compl _ hV]
  have h1 : ∫⁻ x in V, side p V (decide (x ∈ V)) S ∂p = p (S ∩ V) := by
    rw [setLIntegral_congr_fun hV (g := fun _ => p[|V] S) fun x hx => by simp only [decide_eq_true hx]; rfl, setLIntegral_const, cond_apply hV, mul_comm, ← mul_assoc,
      ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul, inter_comm]
  have h2 : ∫⁻ x in Vᶜ, side p V (decide (x ∈ V)) S ∂p = p (S ∩ Vᶜ) := by
    rw [setLIntegral_congr_fun hV.compl (g := fun _ => side p V false S) fun x hx => by simp only [decide_eq_false hx], setLIntegral_const]
    by_cases h : p Vᶜ = 0
    · rw [h, mul_zero]; exact (measure_mono_null inter_subset_right h).symm
    · have e : side p V false = p[|Vᶜ] := by unfold side; exact ite_eq_right h
      rw [e, cond_apply hV.compl, mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel h (measure_ne_top _ _), one_mul, inter_comm]
  rw [h1, h2]; exact measure_inter_add_sdiff S hV

/-- Infinitely many points lie in V. -/
theorem often (hV : MeasurableSet V) (h0 : p V ≠ 0) : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => p), (Set.ofPred fun i => x i ∈ V).Infinite := by
  have h1 : p Vᶜ < 1 := by
    rw [prob_compl_eq_one_sub hV]; exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero h0
  have h2 : ∀ n, ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => p), ∃ i ≥ n, x i ∈ V := fun n => by
    refine ae_iff.2 (le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h1) fun m => ?_) zero_le)
    calc Measure.infinitePi (fun _ : ℕ => p) {x | ¬∃ i ≥ n, x i ∈ V} ≤ Measure.infinitePi (fun _ : ℕ => p) ((Finset.Ico n (n + m) : Set ℕ).pi fun _ => Vᶜ) :=
          measure_mono fun x hx i hi => fun h => hx ⟨i,(Finset.mem_Ico.1 hi).1,h⟩
      _ = p Vᶜ ^ m := by rw [Measure.infinitePi_pi _ fun _ _ => hV.compl, Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel_left]
  filter_upwards [ae_all_iff.2 h2] with x hx
  exact Set.infinite_of_not_bddAbove fun ⟨n,hn⟩ => by
    obtain ⟨i,hi,h⟩ := hx (n + 1)
    exact absurd (hn h) (by omega)

/-- Independent points, drawn in two steps: first which of them lie in V. -/
theorem two_steps (hV : MeasurableSet V) (h0 : p V ≠ 0) {S : Set (ℕ → E)} (hS : MeasurableSet S) :
    Measure.infinitePi (fun _ : ℕ => p) S = ∫⁻ x, Measure.infinitePi (fun i : ℕ => side p V (decide (x i ∈ V))) S ∂Measure.infinitePi (fun _ : ℕ => p) := by
  have ip := side_prob (p := p) h0
  have md : Measurable fun x : E => side p V (decide (x ∈ V)) :=
    (measurable_of_countable (side p V)).comp (measurable_to_bool (by
      have : (fun x : E => decide (x ∈ V)) ⁻¹' {true} = V := by ext x; simp
      rw [this]; exact hV))
  have mK : Measurable fun x : ℕ → E => Measure.infinitePi (fun i : ℕ => side p V (decide (x i ∈ V))) :=
    P227.measurable_infinitePi (ν := fun i (x : ℕ → E) => side p V (decide (x i ∈ V))) (fun i => md.comp (measurable_pi_apply i)) fun i x => ip _
  have e : (Measure.infinitePi fun _ : ℕ => p).bind (fun x => Measure.infinitePi (fun i : ℕ => side p V (decide (x i ∈ V)))) = Measure.infinitePi fun _ : ℕ => p := by
    refine Measure.eq_infinitePi _ fun s t ht => ?_
    rw [Measure.bind_apply (MeasurableSet.pi s.countable_toSet fun i _ => ht i) mK.aemeasurable]
    simp only [Measure.infinitePi_pi _ fun i _ => ht i]
    have mt : ∀ i, Measurable fun x : E => side p V (decide (x ∈ V)) (t i) := fun i => (Measure.measurable_coe (ht i)).comp md
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun s (fun i (x : ℕ → E) => side p V (decide (x i ∈ V)) (t i))
      (iIndepFun_infinitePi (X := fun i (x : E) => side p V (decide (x ∈ V)) (t i)) mt) fun i => (mt i).comp (measurable_pi_apply i)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← side_mix hV h0 (t i)]
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => p) i).lintegral_comp (mt i)
  conv_lhs => rw [← e]
  exact Measure.bind_apply hS mK.aemeasurable

/-- **The list in V is a list of independent points of V.** -/
theorem loc_law (hV : MeasurableSet V) (h0 : p V ≠ 0) (e₀ : E) :
    (Measure.infinitePi fun _ : ℕ => p).map (fun X k => enc e₀ (loc V X k)) = (Measure.infinitePi fun _ : ℕ => p[|V]).map fun X k => enc e₀ (some (X k)) := by
  have ip := side_prob (p := p) h0
  have iq : IsProbabilityMeasure p[|V] := ip true
  have mL := loc_measurable hV e₀
  have mR : Measurable fun (X : ℕ → E) (k : ℕ) => enc e₀ (some (X k)) := measurable_pi_iff.2 fun k => measurable_const.prodMk (measurable_pi_apply k)
  ext S hS
  rw [Measure.map_apply mL hS, two_steps hV h0 (mL hS)]
  rw [lintegral_congr_ae (g := fun _ => ((Measure.infinitePi fun _ : ℕ => p[|V]).map fun X k => enc e₀ (some (X k))) S), lintegral_const, measure_univ, mul_one]
  have ha : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => p), ∀ i, x i ∉ V → p Vᶜ ≠ 0 := ae_all_iff.2 fun i => by
    by_cases h : p Vᶜ = 0
    · have h1 : ∀ᵐ y ∂p, y ∈ V := by rw [ae_iff]; exact h
      have h2 := (measurePreserving_eval_infinitePi (fun _ : ℕ => p) i).quasiMeasurePreserving.ae h1
      exact h2.mono fun x hx hn => absurd hx hn
    · exact ae_of_all _ fun _ _ => h
  filter_upwards [often hV h0,ha] with x hx hy
  let B : ℕ → Bool := fun i => decide (x i ∈ V)
  have hB : (Set.ofPred fun i => B i = true).Infinite := by
    have : (Set.ofPred fun i => B i = true) = Set.ofPred fun i => x i ∈ V := by ext i; simp [B]
    rw [this]; exact hx
  let τ := Nat.nth fun i => B i = true
  have hτ : ∀ k, B (τ k) = true := Nat.nth_mem_of_infinite hB
  have ib : ∀ i, IsProbabilityMeasure (side p V (B i)) := fun i => ip _
  have h1 : ∀ᵐ X ∂Measure.infinitePi (fun i : ℕ => side p V (B i)), ∀ i, X i ∈ V ↔ B i = true := ae_all_iff.2 fun i => by
    have h2 : ∀ᵐ z ∂side p V (B i), z ∈ V ↔ B i = true := by
      by_cases hi : x i ∈ V
      · have hb : B i = true := decide_eq_true hi
        rw [hb]
        have : ∀ᵐ z ∂p[|V], z ∈ V := Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem hV)
        exact this.mono fun z hz => ⟨fun _ => rfl,fun _ => hz⟩
      · have hb : B i = false := decide_eq_false hi
        rw [hb]
        have e : side p V false = p[|Vᶜ] := by unfold side; exact ite_eq_right (hy i hi)
        rw [e]
        have : ∀ᵐ z ∂p[|Vᶜ], z ∈ Vᶜ := Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem hV.compl)
        exact this.mono fun z hz => ⟨fun h => absurd h hz,fun h => by simp at h⟩
    exact (measurePreserving_eval_infinitePi (fun i : ℕ => side p V (B i)) i).quasiMeasurePreserving.ae h2
  have h3 : (Measure.infinitePi (fun i : ℕ => side p V (B i))).map (fun X k => enc e₀ (loc V X k)) =
      (Measure.infinitePi fun _ : ℕ => p[|V]).map fun X k => enc e₀ (some (X k)) := by
    have h4 : (Measure.infinitePi (fun i : ℕ => side p V (B i))).map (fun X k => X (τ k)) = Measure.infinitePi fun _ : ℕ => p[|V] := by
      rw [Measure.map_infinitePi_infinitePi_of_inj (Nat.nth_injective hB)]
      congr 1; funext k; rw [hτ k]; rfl
    rw [← h4, Measure.map_map mR (measurable_pi_iff.2 fun k => measurable_pi_apply _)]
    refine Measure.map_congr (h1.mono fun X hX => ?_)
    funext k
    exact congrArg (enc e₀) (loc_nth hX hB k)
  change Measure.infinitePi (fun i : ℕ => side p V (B i)) _ = _
  rw [← h3, Measure.map_apply mL hS]

theorem loc_law_null (h0 : p V = 0) (e₀ : E) :
    (Measure.infinitePi fun _ : ℕ => p).map (fun X k => enc e₀ (loc V X k)) = Measure.dirac fun _ => enc e₀ none := by
  have h1 : ∀ᵐ X ∂Measure.infinitePi (fun _ : ℕ => p), ∀ i, X i ∉ V := ae_all_iff.2 fun i =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => p) i).quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.1 h0)
  rw [Measure.map_congr (h1.mono fun X hX => funext fun k => congrArg (enc e₀) (loc_none hX k)), Measure.map_const, measure_univ, one_smul]

/-- **Two laws which are proportional on V have the same list in V.** -/
theorem loc_same {p' : Measure E} [IsProbabilityMeasure p'] (hV : MeasurableSet V) {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞) (h : p.restrict V = c • p'.restrict V) (e₀ : E) :
    (Measure.infinitePi fun _ : ℕ => p).map (fun X k => enc e₀ (loc V X k)) = (Measure.infinitePi fun _ : ℕ => p').map fun X k => enc e₀ (loc V X k) := by
  have h1 : p V = c * p' V := by
    have := congrArg (fun m : Measure E => m univ) h
    simpa using this
  by_cases h0 : p' V = 0
  · rw [loc_law_null h0, loc_law_null (by rw [h1, h0, mul_zero])]
  · have h2 : p V ≠ 0 := by rw [h1]; exact mul_ne_zero hc h0
    have e : p[|V] = p'[|V] := by
      unfold ProbabilityTheory.cond
      rw [h, h1, smul_smul, ENNReal.mul_inv (Or.inl hc) (Or.inl hc'), mul_right_comm, ENNReal.inv_mul_cancel hc hc', one_mul]
    rw [loc_law hV h2, loc_law hV h0, e]

end List

end CriticalFK.P1990
#print axioms CriticalFK.P1990.loc_same
