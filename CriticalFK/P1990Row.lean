import CriticalFK.P1990Caller

/-! P1990, part 10: **the readings of all callers at once.** μ k, μ' k: laws of the ends of caller k of x and of y; R k, R' k: what is read of them; σ k: the mate of k. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical Topology
namespace CriticalFK.P1990

/-- `product_ac` after readings: finitely many factors k ∈ F have no new null sets on the event B k, the others are equal. -/
theorem reading_ac {S C : Type} [MeasurableSpace S] [MeasurableSpace C] (μ : ℕ → Measure S) [∀ k, IsProbabilityMeasure (μ k)] (ν : ℕ → Measure C) [∀ k, IsProbabilityMeasure (ν k)]
    {R : ℕ → S → C} (hR : ∀ k, Measurable (R k)) {B : ℕ → Set S} (hB : ∀ k, MeasurableSet (B k)) (F : Finset ℕ)
    (h1 : ∀ k, k ∉ F → (μ k).map (R k) = ν k) (h2 : ∀ k ∈ F, ((μ k).restrict (B k)).map (R k) ≪ ν k) :
    ((Measure.infinitePi μ).restrict {s | ∀ k ∈ F, s k ∈ B k}).map (fun s k => R k (s k)) ≪ Measure.infinitePi ν := by
  let Q : ℕ → S → C × Bool := fun k s => (R k s,decide (s ∈ B k))
  have mQ : ∀ k, Measurable (Q k) := fun k => (hR k).prodMk (measurable_to_bool (by
    have : (fun s => decide (s ∈ B k)) ⁻¹' {true} = B k := by ext s; simp
    rw [this]; exact hB k))
  have iQ : ∀ k, IsProbabilityMeasure ((μ k).map (Q k)) := fun k => (Measure.isProbabilityMeasure_map_iff (mQ k).aemeasurable).2 inferInstance
  let ν₂ : ℕ → Measure (C × Bool) := fun k => if k ∈ F then (ν k).prod (Measure.dirac true) else (μ k).map (Q k)
  have i2 : ∀ k, IsProbabilityMeasure (ν₂ k) := fun k => by simp only [ν₂]; split_ifs <;> infer_instance
  let T : Set (C × Bool) := {c | c.2 = true}
  have mT : MeasurableSet T := measurable_snd (measurableSet_singleton true)
  have key := product_ac (ν := ν₂) (B := fun _ => T) (fun _ => mT) F (fun k => (μ k).map (Q k)) (fun k hk => by simp only [ν₂]; rw [ite_eq_right hk]) fun k hk => by
    simp only [ν₂]; rw [ite_eq_left hk, Measure.restrict_map (mQ k) mT]
    have e : Q k ⁻¹' T = B k := by ext s; simp [Q, T]
    rw [e]
    have e2 : ((μ k).restrict (B k)).map (Q k) = (((μ k).restrict (B k)).map (R k)).map fun c => (c,true) := by
      rw [Measure.map_map (by fun_prop) (hR k)]
      refine Measure.map_congr ((ae_restrict_mem (hB k)).mono fun s hs => ?_)
      exact Prod.ext rfl (decide_eq_true hs)
    rw [e2, Measure.prod_dirac]
    exact (h2 k hk).map (by fun_prop)
  have mm : Measurable fun s : ℕ → S => fun k => Q k (s k) := measurable_pi_iff.2 fun k => (mQ k).comp (measurable_pi_apply k)
  have mf : Measurable fun s : ℕ → C × Bool => fun k => (s k).1 := measurable_pi_iff.2 fun k => (measurable_pi_apply k).fst
  have mE : MeasurableSet {s : ℕ → C × Bool | ∀ k ∈ F, s k ∈ T} := by
    have : {s : ℕ → C × Bool | ∀ k ∈ F, s k ∈ T} = ⋂ k ∈ F, {s | s k ∈ T} := by ext s; simp
    rw [this]; exact F.measurableSet_biInter fun k _ => (measurable_pi_apply k) mT
  have e1 : (Measure.infinitePi fun k => (μ k).map (Q k)) = (Measure.infinitePi μ).map fun s k => Q k (s k) := (Measure.infinitePi_map_pi μ fun k => mQ k).symm
  have e3 : (Measure.infinitePi ν₂).map (fun s k => (s k).1) = Measure.infinitePi ν := by
    refine (Measure.infinitePi_map_pi ν₂ fun k => measurable_fst).trans (congrArg _ (funext fun k => ?_))
    by_cases hk : k ∈ F
    · simp only [ν₂]; rw [ite_eq_left hk]
      change ((ν k).prod (Measure.dirac true)).fst = _
      rw [Measure.fst_prod]
    · simp only [ν₂]; rw [ite_eq_right hk, Measure.map_map measurable_fst (mQ k)]; exact h1 k hk
  rw [e1, Measure.restrict_map mm mE] at key
  have h3 := key.map mf
  rw [e3, Measure.map_map mf mm] at h3
  have e4 : (fun s : ℕ → S => fun k => Q k (s k)) ⁻¹' {s : ℕ → C × Bool | ∀ k ∈ F, s k ∈ T} = {s | ∀ k ∈ F, s k ∈ B k} := by
    ext s; simp [Q, T]
  rw [e4] at h3
  exact h3

variable {E : Type} [MeasurableSpace E]

/-- How two rims compare, with laws p and p' of a point: `inner`: the same law; `part`: proportional on V, with the same null sets off the balls. -/
structure Compare (V G : Set E) (inner : Bool) (p p' : Measure E) : Prop where
  prob : IsProbabilityMeasure p
  prob' : IsProbabilityMeasure p'
  inner : inner = true → p = p'
  near : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ p.restrict V = c • p'.restrict V
  far : p Vᶜ ≠ 0 → p' Vᶜ ≠ 0
  off : p.restrict G ≪ p'

/-- **All callers.** The mates are σ; only finitely many callers k with a mate, which are not inner ones, see V. Then the readings of x, on the event that the first ends of the first
callers avoid the balls, have no new null sets for y. -/
theorem row_ac (e₀ : E) {V G : Set E} (hV : MeasurableSet V) (hG : MeasurableSet G) {S S' : Type} [MeasurableSpace S] [MeasurableSpace S'] (μ : ℕ → Measure S) (μ' : ℕ → Measure S')
    [∀ k, IsProbabilityMeasure (μ k)] [∀ k, IsProbabilityMeasure (μ' k)] {D : ℕ → S → E × (ℕ → E)} {D' : ℕ → S' → E × (ℕ → E)} (hD : ∀ k, Measurable (D k)) (hD' : ∀ k, Measurable (D' k))
    {p p' : ℕ → Measure E} (hp : ∀ k, (μ k).map (D k) = endsOf (p k)) (hp' : ∀ k, (μ' k).map (D' k) = endsOf (p' k)) {σ : ℕ → Option ℕ} (hσ : ∀ k l b, σ k = some b → σ l = some b → k = l)
    {inner : ℕ → Bool} (hc : ∀ k b, σ k = some b → Compare V G (inner k) (p k) (p' b)) (hf : {k | (σ k).isSome ∧ inner k = false ∧ p k V ≠ 0}.Finite) (n : ℕ) (c₀ : Seen E) :
    ((Measure.infinitePi μ).restrict {s | ∀ k < n, D k (s k) ∈ Clear G n}).map (fun s k => (σ k).elim c₀ fun _ => read e₀ V (inner k) (if k < n then n else 0) (D k (s k))) ≪
      (Measure.infinitePi μ').map fun s k => (σ k).elim c₀ fun b => read e₀ V (inner k) (if k < n then n else 0) (D' b (s b)) := by
  let m : ℕ → ℕ := fun k => if k < n then n else 0
  let R : ℕ → S → Seen E := fun k s => (σ k).elim c₀ fun _ => read e₀ V (inner k) (m k) (D k s)
  have mR : ∀ k, Measurable (R k) := fun k => by
    cases h : σ k with
    | none => simp only [R, h, Option.elim_none]; exact measurable_const
    | some b => simp only [R, h, Option.elim_some]; exact (read_measurable e₀ hV _ _).comp (hD k)
  have mC : ∀ l, MeasurableSet (Clear G l) := fun l => by
    rw [clear_eq]; exact ((MeasurableSet.const _).imp hG).prod (first_measurable hG l)
  have iD : ∀ k, IsProbabilityMeasure ((μ k).map (D k)) := fun k => (Measure.isProbabilityMeasure_map_iff (hD k).aemeasurable).2 inferInstance
  have iD' : ∀ k, IsProbabilityMeasure ((μ' k).map (D' k)) := fun k => (Measure.isProbabilityMeasure_map_iff (hD' k).aemeasurable).2 inferInstance
  -- the law of the readings of y
  let R' : ℕ → (E × (ℕ → E)) → Seen E := fun k x => read e₀ V (inner k) (m k) x
  have mR' : ∀ k, Measurable (R' k) := fun k => read_measurable e₀ hV _ _
  have ey : (Measure.infinitePi μ').map (fun s k => (σ k).elim c₀ fun b => R' k (D' b (s b))) = Measure.infinitePi fun k => (σ k).elim (Measure.dirac c₀) fun b => (endsOf (p' b)).map (R' k) := by
    have h1 := partner_law (fun k => (μ' k).map (D' k)) hσ mR' c₀
    simp only [hp'] at h1
    rw [← h1]
    have h2 := Measure.infinitePi_map_pi μ' fun k => hD' k
    simp only [hp'] at h2
    have m1 : Measurable fun (s : ℕ → S') i => D' i (s i) := measurable_pi_iff.2 fun k => (hD' k).comp (measurable_pi_apply k)
    have m2 : Measurable fun (s : ℕ → E × (ℕ → E)) k => (σ k).elim c₀ fun b => R' k (s b) := by
      refine measurable_pi_iff.2 fun k => ?_
      cases h : σ k with
      | none => simp only [Option.elim_none]; exact measurable_const
      | some b => simp only [Option.elim_some]; exact (mR' k).comp (measurable_pi_apply b)
    rw [← h2]; exact (Measure.map_map m2 m1).symm
  let ν : ℕ → Measure (Seen E) := fun k => (σ k).elim (Measure.dirac c₀) fun b => (endsOf (p' b)).map (R' k)
  have iν : ∀ k, IsProbabilityMeasure (ν k) := fun k => by
    cases h : σ k with
    | none => simp only [ν, h, Option.elim_none]; infer_instance
    | some b =>
      simp only [ν, h, Option.elim_some]
      have := iD' b; rw [hp'] at this
      exact (Measure.isProbabilityMeasure_map_iff (mR' k).aemeasurable).2 this
  let F : Finset ℕ := Finset.range n ∪ hf.toFinset
  have key := reading_ac μ ν mR (B := fun k => D k ⁻¹' Clear G (m k)) (fun k => hD k (mC _)) F ?_ ?_
  · have e : {s : ℕ → S | ∀ k ∈ F, s k ∈ D k ⁻¹' Clear G (m k)} = {s | ∀ k < n, D k (s k) ∈ Clear G n} := by
      ext s
      constructor
      · intro h k hk
        have := h k (Finset.mem_union_left _ (Finset.mem_range.2 hk))
        simp only [m, ite_eq_left hk] at this; exact this
      · intro h k hk
        by_cases hk' : k < n
        · change D k (s k) ∈ Clear G (m k); simp only [m, ite_eq_left hk']; exact h k hk'
        · change D k (s k) ∈ Clear G (m k); simp only [m, ite_eq_right hk']; exact fun h0 => absurd h0 (lt_irrefl 0)
    rw [e] at key
    exact key.trans (le_of_eq ey.symm).absolutelyContinuous
  · intro k hk
    have hk1 : ¬ k < n := fun h => hk (Finset.mem_union_left _ (Finset.mem_range.2 h))
    cases h : σ k with
    | none => simp only [R, ν, h, Option.elim_none]; rw [Measure.map_const, measure_univ, one_smul]
    | some b =>
      have c := hc k b h
      have := c.prob; have := c.prob'
      simp only [R, ν, h, Option.elim_some]
      have e1 : (μ k).map (fun s => read e₀ V (inner k) (m k) (D k s)) = (endsOf (p k)).map (R' k) := by
        rw [← hp, Measure.map_map (mR' k) (hD k)]; rfl
      rw [e1]
      by_cases hi : inner k = true
      · rw [c.inner hi]
      · have hi : inner k = false := by simpa using hi
        have h0 : p k V = 0 := by_contra fun h0 => hk (Finset.mem_union_right _ (hf.mem_toFinset.2 ⟨by rw [h]; rfl,hi,h0⟩))
        obtain ⟨d,d0,-,hd⟩ := c.near
        have h0' : p' b V = 0 := by
          have := congrArg (fun μ : Measure E => μ V) hd
          simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_self, h0] at this
          exact (mul_eq_zero.1 this.symm).resolve_left d0
        simp only [R', m, hi, ite_eq_right hk1]
        rw [caller_none e₀ h0, caller_none e₀ h0']
  · intro k _
    cases h : σ k with
    | none =>
      simp only [R, ν, h, Option.elim_none]
      rw [Measure.map_const]; exact Measure.smul_absolutelyContinuous
    | some b =>
      have c := hc k b h
      have := c.prob; have := c.prob'
      simp only [R, ν, h, Option.elim_some]
      have e1 : ((μ k).restrict (D k ⁻¹' Clear G (m k))).map (fun s => read e₀ V (inner k) (m k) (D k s)) = ((endsOf (p k)).restrict (Clear G (m k))).map (R' k) := by
        rw [← hp, Measure.restrict_map (hD k) (mC _), Measure.map_map (mR' k) (hD k)]; rfl
      rw [e1]
      by_cases hi : inner k = true
      · rw [← c.inner hi]; exact Measure.absolutelyContinuous_of_le (Measure.map_mono Measure.restrict_le_self (mR' k))
      · have hi : inner k = false := by simpa using hi
        obtain ⟨d,d0,d1,hd⟩ := c.near
        simp only [R', hi]
        exact caller_ac e₀ hV hG d0 d1 hd c.far fun _ => c.off

end CriticalFK.P1990
#print axioms CriticalFK.P1990.row_ac
