import CriticalFK.P458Fam

/-! P458, part 9: the renumbered family is a recursive family with the same kernels: `Q12_canonical`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P458
open S42 S41

/-- Integrals which agree on the pieces of a countable partition. -/
theorem lint_split {Ω κ : Type} [MeasurableSpace Ω] [Countable κ] {J : Measure Ω} (d : Ω → κ) (hd : ∀ k, NullMeasurableSet {ω | d ω = k} J)
    {f g : Ω → ℝ≥0∞} (h : ∀ k, ∫⁻ ω in {ω | d ω = k}, f ω ∂J = ∫⁻ ω in {ω | d ω = k}, g ω ∂J) : ∫⁻ ω, f ω ∂J = ∫⁻ ω, g ω ∂J := by
  have e : (⋃ k, {ω | d ω = k}) = univ := by ext ω; simp
  have hdis : Pairwise (Function.onFun (AEDisjoint J) fun k => {ω | d ω = k}) := fun k k' hk => by
    refine Disjoint.aedisjoint (Set.disjoint_left.2 fun ω h1 h2 => hk ?_)
    exact (show d ω = k from h1).symm.trans h2
  rw [← setLIntegral_univ f, ← setLIntegral_univ g, ← e, lintegral_iUnion₀ hd hdis, lintegral_iUnion₀ hd hdis]
  exact tsum_congr h

variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {n1 n3 : ℝ → ℝ → ℝ≥0∞} {c : ℝ} {Q B : ℝ × ℝ → Measure OChain}
  {J : Measure Ω} {a : ι → Ω → ℝ} {T : Ω → ℝ} {N : ι → Ω → Nest}

/-- **The clause `step`** for the renumbered nests. -/
theorem ren_step (F : Family n1 Q B J a T N) (hg : ∀ᵐ ω ∂J, ∀ i, GoodNest (N i ω)) (n : ℕ) (S : Finset (ι × List ℕ))
    (hS : ∀ j ∈ S, j.2.length = n + 1) (f : ι × List ℕ → OChain → ℝ≥0∞) (G : Smp ι → ℝ≥0∞) (hf : ∀ j, Measurable (f j)) (hG : Measurable G) :
    ∫⁻ ω, G ((fun i => a i ω, T ω), fun i => (ren (N i ω)).upToLevel (n + 1)) *
        ∏ j ∈ S, (ren (N j.1 ω) j.2).elim 1 (fun _ => f j (Chain.mk ((ren (N j.1 ω)).row j.2))) ∂J =
      ∫⁻ ω, G ((fun i => a i ω, T ω), fun i => (ren (N i ω)).upToLevel (n + 1)) *
        ∏ j ∈ S, (ren (N j.1 ω) j.2).elim 1 (fun p => ∫⁻ y, f j y ∂B p.2) ∂J := by
  have mD : ∀ k : S → Option (List ℕ), MeasurableSet {x : Smp ι | ∀ j : S, adr (x.2 j.1.1) j.1.2 = k j} := fun k => by
    have : {x : Smp ι | ∀ j : S, adr (x.2 j.1.1) j.1.2 = k j} = ⋂ j : S, {x | adr (x.2 j.1.1) j.1.2 = k j} := by ext x; simp
    rw [this]
    exact MeasurableSet.iInter fun j => ((measurable_pi_apply (X := fun _ : ι => Nest) j.1.1).comp measurable_snd) (meas_adr j.1.2 (k j))
  have mD' : ∀ k : S → Option (List ℕ), NullMeasurableSet {ω | (fun j : S => adr (N j.1.1 ω) j.1.2) = k} J := fun k => by
    have := (fam_sm F).nullMeasurable (mD k)
    refine cast (congrArg (NullMeasurableSet · J) ?_) this
    ext ω; exact funext_iff.symm
  refine lint_split (fun ω => fun j : S => adr (N j.1.1 ω) j.1.2) mD' fun k => ?_
  by_cases hne : ∃ ω, (fun j : S => adr (N j.1.1 ω) j.1.2) = k
  swap
  · have : {ω | (fun j : S => adr (N j.1.1 ω) j.1.2) = k} = ∅ := eq_empty_iff_forall_notMem.2 fun ω hω => hne ⟨ω, hω⟩
    rw [this]; simp
  obtain ⟨ω₀, h₀⟩ := hne
  have h₀' : ∀ j : S, adr (N j.1.1 ω₀) j.1.2 = k j := fun j => congrFun h₀ j
  -- the old names of the nodes in `S`
  let S0 : Finset S := Finset.univ.filter fun j => (k j).isSome
  let g : S → ι × List ℕ := fun j => (j.1.1, (k j).getD [])
  have hk : ∀ j ∈ S0, k j = some (g j).2 := fun j hj => by
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 (Finset.mem_filter.1 hj).2
    simp [g, hτ]
  have hinj : Set.InjOn g S0 := fun j hj j' hj' h => by
    have h : g j = g j' := h
    have h1 : j.1.1 = j'.1.1 := by change (g j).1 = (g j').1; rw [h]
    have h2 := h₀' j
    have h3 := h₀' j'
    rw [hk j hj] at h2; rw [hk j' hj', ← h, ← h1] at h3
    exact Subtype.ext (Prod.ext h1 (adr_inj h2 h3))
  let f' : ι × List ℕ → OChain → ℝ≥0∞ := fun x => if h : ∃ j ∈ S0, g j = x then f h.choose.1 else fun _ => 1
  have hf' : ∀ j ∈ S0, f' (g j) = f j.1 := fun j hj => by
    have h : ∃ j' ∈ S0, g j' = g j := ⟨j, hj, rfl⟩
    have h2 : h.choose = j := hinj h.choose_spec.1 hj h.choose_spec.2
    simp only [f', dite_eq_left h, h2]
  have mf' : ∀ x, Measurable (f' x) := fun x => by
    simp only [f']; split_ifs
    · exact hf _
    · exact measurable_const
  let G' : Smp ι → ℝ≥0∞ := fun x => {x : Smp ι | ∀ j : S, adr (x.2 j.1.1) j.1.2 = k j}.indicator 1 x *
    G (x.1, fun i => (ren (x.2 i)).upToLevel (n + 1))
  have mG' : Measurable G' := by
    refine (measurable_one.indicator (mD k)).mul (hG.comp (measurable_fst.prodMk (measurable_pi_iff.2 fun i => ?_)))
    exact (meas_upLevel _).comp (meas_ren.comp ((measurable_pi_apply i).comp measurable_snd))
  have hst := F.step n (S0.image g) (fun x hx => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    have h2 := h₀' j
    rw [hk j hj] at h2
    rw [adr_length h2]; exact hS _ j.2) f' G' mf' mG'
  rw [← lintegral_indicator₀ (mD' k), ← lintegral_indicator₀ (mD' k)]
  -- a product over `S` in the old names
  have key : ∀ ω, (∀ i, GoodNest (N i ω)) → (fun j : S => adr (N j.1.1 ω) j.1.2) = k →
      ∀ (u v : ι × List ℕ → ℝ × (ℝ × ℝ) → ℝ≥0∞), (∀ j ∈ S0, ∀ p q : ℝ × (ℝ × ℝ), p.2 = q.2 → u j.1 p = v (g j) q) →
      ∏ j ∈ S, (ren (N j.1 ω) j.2).elim 1 (u j) = ∏ x ∈ S0.image g, (N x.1 ω x.2).elim 1 (v x) := by
    intro ω hω hc u v huv
    have hc' : ∀ j : S, adr (N j.1.1 ω) j.1.2 = k j := fun j => congrFun hc j
    rw [Finset.prod_image hinj, ← Finset.prod_attach, ← Finset.univ_eq_attach]
    refine (Finset.prod_subset (Finset.subset_univ S0) fun j _ hj => ?_).symm.trans (Finset.prod_congr rfl fun j hj => ?_)
    · have h1 : k j = none := by
        by_contra hn
        exact hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, Option.isSome_iff_ne_none.2 hn⟩)
      rw [ren_none ((hc' j).trans h1), Option.elim_none]
    · have h1 := (hc' j).trans (hk j hj)
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (adr_isSome (hω j.1.1).top_some h1)
      obtain ⟨t, ht⟩ := ren_some h1 hp
      have hp' : N (g j).1 ω (g j).2 = some p := hp
      rw [ht, hp', Option.elim_some, Option.elim_some]
      exact huv j hj _ _ rfl
  have G'eq : ∀ ω, G' ((fun i => a i ω, T ω), fun i => (N i ω).upToLevel (n + 1)) =
      {ω | (fun j : S => adr (N j.1.1 ω) j.1.2) = k}.indicator 1 ω * G ((fun i => a i ω, T ω), fun i => (ren (N i ω)).upToLevel (n + 1)) := fun ω => by
    have h1 : (((fun i => a i ω, T ω), fun i => (N i ω).upToLevel (n + 1)) : Smp ι) ∈ {x : Smp ι | ∀ j : S, adr (x.2 j.1.1) j.1.2 = k j} ↔
        ω ∈ {ω | (fun j : S => adr (N j.1.1 ω) j.1.2) = k} := by
      simp only [mem_ofPred_eq, funext_iff]
      refine forall_congr' fun j => ?_
      rw [adr_upTo (hS _ j.2).le]
    simp only [G', ren_upTo]
    congr 1
    by_cases h2 : ω ∈ {ω | (fun j : S => adr (N j.1.1 ω) j.1.2) = k}
    · rw [indicator_of_mem h2, indicator_of_mem (h1.2 h2)]; rfl
    · rw [indicator_of_notMem h2, indicator_of_notMem fun h => h2 (h1.1 h)]
  simp only [G'eq] at hst
  refine Eq.trans (lintegral_congr_ae ?_) (hst.trans (lintegral_congr_ae ?_))
  · filter_upwards [hg] with ω hω
    by_cases hc : ω ∈ {ω | (fun j : S => adr (N j.1.1 ω) j.1.2) = k}
    · rw [indicator_of_mem hc, indicator_of_mem hc, Pi.one_apply, one_mul]
      congr 1
      have hc' : ∀ j : S, adr (N j.1.1 ω) j.1.2 = k j := fun j => congrFun hc j
      refine key ω hω hc (fun j _ => f j (Chain.mk ((ren (N j.1 ω)).row j.2))) (fun x _ => f' x (Chain.mk ((N x.1 ω).row x.2))) fun j hj _ _ _ => ?_
      rw [hf' j hj, (hω j.1.1).mk_row ((hc' j).trans (hk j hj))]
    · rw [indicator_of_notMem hc, indicator_of_notMem hc, zero_mul, zero_mul]
  · filter_upwards [hg] with ω hω
    by_cases hc : ω ∈ {ω | (fun j : S => adr (N j.1.1 ω) j.1.2) = k}
    · rw [indicator_of_mem hc, indicator_of_mem hc, Pi.one_apply, one_mul]
      congr 1
      refine (key ω hω hc (fun j p => ∫⁻ y, f j y ∂B p.2) (fun x p => ∫⁻ y, f' x y ∂B p.2) fun j hj p q hpq => ?_).symm
      rw [hf' j hj, hpq]
    · rw [indicator_of_notMem hc, indicator_of_notMem hc, zero_mul, zero_mul]

theorem Q12_canonical_of : CriticalFK.S42.Q12_canonical := by
  intro ι Ω _ _ n1 n3 c Q B J a T N H hQ hB F
  have hg := family_good H hQ hB F
  refine ⟨fun i ω => ren (N i ω), ⟨?_, F.top, ?_, ?_, fun n S hS f G hf hG => ren_step F hg n S hS f G hf hG⟩, ?_⟩
  · have h1 : Measurable fun x : Smp ι => ((x.1, fun i => ren (x.2 i)) : Smp ι) :=
      measurable_fst.prodMk (measurable_pi_iff.2 fun i => meas_ren.comp ((measurable_pi_apply i).comp measurable_snd))
    exact h1.comp_aemeasurable (fam_sm F)
  · filter_upwards [hg] with ω hω i σ k h using (hω i).fills.closed σ k h
  · obtain ⟨k, h0, h1, hk⟩ := F.root
    refine ⟨k, h0, h1, fun G f hG hf => ?_⟩
    rw [← hk G f hG hf]
    refine lintegral_congr_ae (hg.mono fun ω hω => ?_)
    show _ * _ = _ * _
    congr 1
    exact Finset.prod_congr rfl fun i _ => congrArg (f i) ((hω i).mk_row (σ := []) (τ := []) rfl)
  · filter_upwards [hg] with ω hω i using ⟨(hω i).same, (hω i).canonical, (hω i).fills⟩

end CriticalFK.P458
