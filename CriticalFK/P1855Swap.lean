import Mathlib.Probability.Independence.InfinitePi

/-! P1855, measure theory 1: from an independent sequence one picks two independent sequences, if every member is used at most once. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Function
namespace CriticalFK.P1855

theorem comap_tuple {Ω F A : Type*} [MeasurableSpace F] (X : A → Ω → F) :
    MeasurableSpace.comap (fun ω a => X a ω) MeasurableSpace.pi = ⨆ a, MeasurableSpace.comap (X a) inferInstance := by
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  refine iSup_congr fun a => ?_
  rw [MeasurableSpace.comap_comp]; rfl

/-- **Picking two independent sequences.** -/
theorem pick_law {J E F A B : Type*} [MeasurableSpace E] [MeasurableSpace F] (μ : J → Measure E) [∀ j, IsProbabilityMeasure (μ j)]
    {ψ : A ⊕ B → J} (hψ : Injective ψ) {f : A ⊕ B → E → F} (hf : ∀ i, Measurable (f i)) {ν : A ⊕ B → Measure F}
    (hν : ∀ i, (μ (ψ i)).map (f i) = ν i) :
    (Measure.infinitePi μ).map (fun ω => ((fun a => f (.inl a) (ω (ψ (.inl a))) : A → F),(fun b => f (.inr b) (ω (ψ (.inr b))) : B → F))) =
      (Measure.infinitePi fun a => ν (.inl a)).prod (Measure.infinitePi fun b => ν (.inr b)) := by
  let X : A ⊕ B → (J → E) → F := fun i ω => f i (ω (ψ i))
  have hX : ∀ i, Measurable (X i) := fun i => (hf i).comp (measurable_pi_apply _)
  have h0 : iIndepFun (fun j (ω : J → E) => ω j) (Measure.infinitePi μ) := iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have hi : iIndepFun X (Measure.infinitePi μ) := (h0.precomp hψ).comp f hf
  have hl : ∀ i, (Measure.infinitePi μ).map (X i) = ν i := fun i => by
    rw [← hν i, ← Measure.infinitePi_map_eval μ (ψ i), Measure.map_map (hf i) (measurable_pi_apply _)]; rfl
  have ha := (hi.precomp Sum.inl_injective).map_fun_eq_infinitePi_map fun a => hX (.inl a)
  have hb := (hi.precomp Sum.inr_injective).map_fun_eq_infinitePi_map fun b => hX (.inr b)
  have hd : IndepFun (fun ω (a : A) => X (.inl a) ω) (fun ω (b : B) => X (.inr b) ω) (Measure.infinitePi μ) := by
    have hd : Disjoint (range (Sum.inl : A → A ⊕ B)) (range Sum.inr) := by
      rw [Set.disjoint_left]; rintro _ ⟨a,rfl⟩ ⟨b,h⟩; cases h
    have h := indep_iSup_of_disjoint (fun i => (hX i).comap_le) hi hd
    rw [iSup_range, iSup_range] at h
    rw [IndepFun_iff_Indep, comap_tuple, comap_tuple]
    exact h
  have hma : Measurable fun ω (a : A) => X (.inl a) ω := measurable_pi_iff.2 fun a => hX _
  have hmb : Measurable fun ω (b : B) => X (.inr b) ω := measurable_pi_iff.2 fun b => hX _
  have h := (indepFun_iff_map_prod_eq_prod_map_map hma.aemeasurable hmb.aemeasurable).1 hd
  refine h.trans ?_
  have ha' : (Measure.infinitePi μ).map (fun ω (a : A) => X (.inl a) ω) = Measure.infinitePi fun a => ν (.inl a) :=
    ha.trans (congrArg _ (funext fun a => hl _))
  have hb' : (Measure.infinitePi μ).map (fun ω (b : B) => X (.inr b) ω) = Measure.infinitePi fun b => ν (.inr b) :=
    hb.trans (congrArg _ (funext fun b => hl _))
  rw [ha', hb']

/-- **Two pairs of independent sequences with linked members.** The members S k (sources) and T i (targets) are linked by a relation R which is
one to one; a linked member of T is a function of its partner. Then S and T can be put on one space, both with independent members. -/
theorem couple {E A B C D : Type} [MeasurableSpace E] [Countable A] [Countable B] [Countable C] [Countable D]
    (L : C ⊕ D → Measure E) (M : A ⊕ B → Measure E)
    [∀ k, IsProbabilityMeasure (L k)] [∀ i, IsProbabilityMeasure (M i)] (R : A ⊕ B → C ⊕ D → Prop) (G : A ⊕ B → C ⊕ D → E → E → Prop)
    (h1 : ∀ i i' k, R i k → R i' k → i = i') (h2 : ∀ i k k', R i k → R i k' → k = k')
    (hf : ∀ i k, R i k → ∃ f : E → E, Measurable f ∧ (L k).map f = M i ∧ ∀ᵐ e ∂L k, G i k (f e) e) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (S : Ω → C ⊕ D → E) (T : Ω → A ⊕ B → E), IsProbabilityMeasure μ ∧ Measurable S ∧ Measurable T ∧
      μ.map (fun ω => ((fun a => S ω (.inl a)),(fun b => S ω (.inr b)))) =
        (Measure.infinitePi fun a => L (.inl a)).prod (Measure.infinitePi fun b => L (.inr b)) ∧
      μ.map (fun ω => ((fun a => T ω (.inl a)),(fun b => T ω (.inr b)))) =
        (Measure.infinitePi fun a => M (.inl a)).prod (Measure.infinitePi fun b => M (.inr b)) ∧
      ∀ᵐ ω ∂μ, ∀ i k, R i k → G i k (T ω i) (S ω k) := by
  classical
  let N : (C ⊕ D) ⊕ (A ⊕ B) → Measure E := Sum.elim L M
  have hN : ∀ j, IsProbabilityMeasure (N j) := by rintro (k | i) <;> (dsimp only [N, Sum.elim_inl, Sum.elim_inr]; infer_instance)
  let ψ : A ⊕ B → (C ⊕ D) ⊕ (A ⊕ B) := fun i => if h : ∃ k, R i k then .inl h.choose else .inr i
  have hψ : ∀ i k, R i k → ψ i = .inl k := fun i k h => by
    have h' : ∃ k, R i k := ⟨k,h⟩
    simp only [ψ, dite_eq_left h']
    rw [h2 i _ _ h'.choose_spec h]
  have hψ' : ∀ i, (¬∃ k, R i k) → ψ i = .inr i := fun i h => by simp only [ψ, dite_eq_right h]
  have hinj : Injective ψ := fun i i' h => by
    by_cases hi : ∃ k, R i k
    · obtain ⟨k,hk⟩ := hi
      rw [hψ i k hk] at h
      by_cases hi' : ∃ k, R i' k
      · obtain ⟨k',hk'⟩ := hi'
        rw [hψ i' k' hk'] at h
        cases h
        exact h1 _ _ _ hk hk'
      · rw [hψ' i' hi'] at h; cases h
    · rw [hψ' i hi] at h
      by_cases hi' : ∃ k, R i' k
      · obtain ⟨k',hk'⟩ := hi'
        rw [hψ i' k' hk'] at h
        cases h
      · rw [hψ' i' hi'] at h; cases h; rfl
  have hg : ∀ i, ∃ f : E → E, Measurable f ∧ (N (ψ i)).map f = M i ∧ ∀ k, R i k → ∀ᵐ e ∂L k, G i k (f e) e := fun i => by
    by_cases hi : ∃ k, R i k
    · obtain ⟨k,hk⟩ := hi
      obtain ⟨f,f1,f2,f3⟩ := hf i k hk
      refine ⟨f,f1,by rw [hψ i k hk]; exact f2,fun k' hk' => ?_⟩
      obtain rfl := h2 i _ _ hk hk'
      exact f3
    · exact ⟨id,measurable_id,by rw [hψ' i hi, Measure.map_id]; rfl,fun k hk => absurd ⟨k,hk⟩ hi⟩
  choose f f1 f2 f3 using hg
  refine ⟨((C ⊕ D) ⊕ (A ⊕ B)) → E,inferInstance,Measure.infinitePi N,fun ω k => ω (.inl k),fun ω i => f i (ω (ψ i)),inferInstance,
    measurable_pi_iff.2 fun k => measurable_pi_apply _,measurable_pi_iff.2 fun i => (f1 i).comp (measurable_pi_apply _),?_,?_,?_⟩
  · exact pick_law N (ψ := fun k => .inl k) Sum.inl_injective (f := fun _ => id) (fun _ => measurable_id) (ν := L) fun k => by
      rw [Measure.map_id]; rfl
  · exact pick_law N hinj f1 f2
  · refine ae_all_iff.2 fun i => ae_all_iff.2 fun k => ?_
    by_cases h : R i k
    · have h3 := f3 i k h
      have h4 : (Measure.infinitePi N).map (fun ω => ω (.inl k)) = L k := Measure.infinitePi_map_eval N (.inl k)
      rw [← h4] at h3
      filter_upwards [ae_of_ae_map (measurable_pi_apply _).aemeasurable h3] with ω hω _
      simp only [hψ i k h]
      exact hω
    · exact .of_forall fun ω h' => absurd h' h

end CriticalFK.P1855
#print axioms CriticalFK.P1855.couple
