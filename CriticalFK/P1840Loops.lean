import CriticalFK.P1830Plan
import CriticalFK.P659Loops

/-! P1840. Loops with random signs. If loops of a finite map are matched with loops of the label, a permutation of the coins gives partners
the same coin; then the loops with one sign are matched with the same tolerance. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1840
open ST3 P1830 I01 P704

/-- The collection D consists of the loops f k. -/
def Lists (D : LoopCollection) {κ : Type} (f : κ → NonconstantLoop) : Prop :=
  ∃ e : Occurrence D ≃ κ, ∀ i, i.val.1 = f (e i)

theorem lists_of_card {D : LoopCollection} {κ : Type} {f : κ → NonconstantLoop} (hf : ∀ a, Finite {k // f k = a})
    (h : ∀ a, D.multiplicity a = Nat.card {k // f k = a}) : Lists D f := by
  let A : Occurrence D ≃ Σ a, Fin (D.multiplicity a) :=
    { toFun := fun p => ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
      invFun := fun s => ⟨(s.1, s.2.1), s.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let B := fun a => (finCongr (h a)).trans (Finite.equivFin {k // f k = a}).symm
  refine ⟨A.trans ((Equiv.sigmaCongrRight B).trans (Equiv.sigmaFiberEquiv f)), fun i => ?_⟩
  exact (B i.1.1 ⟨i.1.2, i.2⟩).2.symm

theorem fiber_finite (Γ : LoopCollection) (a : NonconstantLoop) : Finite {i : Occurrence Γ // i.val.1 = a} :=
  Finite.of_injective (β := Fin (Γ.multiplicity a)) (fun i => ⟨i.1.val.2, by have := i.1.2; rwa [i.2] at this⟩) fun i j h =>
    Subtype.ext (Subtype.ext (Prod.ext (i.2.trans j.2.symm) (congrArg Fin.val h)))

theorem lists_thin (Γ : LoopCollection) (σ : ℕ → Bool) (s : Bool) :
    Lists (thin Γ σ s) fun i : {i : Occurrence Γ // σ (P493.occurrenceIndex i) = s} => i.1.val.1 := by
  have e (a : NonconstantLoop) : {k : {i : Occurrence Γ // σ (P493.occurrenceIndex i) = s} // k.1.val.1 = a} ≃
      {i : Occurrence Γ // i.val.1 = a ∧ σ (P493.occurrenceIndex i) = s} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun i : Occurrence Γ => σ (P493.occurrenceIndex i) = s) (fun i => i.val.1 = a)).trans
      (Equiv.subtypeEquivRight fun i => and_comm)
  refine lists_of_card (fun a => ?_) fun a => (Nat.card_congr (e a)).symm
  have := fiber_finite Γ a
  have h2 : Finite {i : Occurrence Γ // i.val.1 = a ∧ σ (P493.occurrenceIndex i) = s} :=
    Finite.of_injective (β := {i : Occurrence Γ // i.val.1 = a}) (fun i => ⟨i.1,i.2.1⟩) fun i j h =>
      Subtype.ext (congrArg (fun k => k.1) h)
  exact Finite.of_equiv _ (e a).symm

theorem lists_finite {ι : Type} [Fintype ι] (f : ι → NonconstantLoop) :
    Lists (finiteCollection ((Finset.univ : Finset ι).val.map f)) f := by
  obtain ⟨e, he⟩ := P266.occurrence_equiv f
  exact ⟨e, fun i => Subtype.ext (he i)⟩

/-- A matching of two lists of loops. -/
structure Match {κ κ' : Type} (f : κ → NonconstantLoop) (g : κ' → NonconstantLoop) (ε : ℝ) where
  source : Set κ
  target : Set κ'
  equiv : source ≃ target
  near : ∀ i : source, dLoop (f i.1).val (g (equiv i).1).val ≤ ε
  small : ∀ i, i ∉ source → (f i).val.diameter ≤ ε
  small' : ∀ i, i ∉ target → (g i).val.diameter ≤ ε

theorem match_of {D D' : LoopCollection} {κ κ' : Type} {f : κ → NonconstantLoop} {g : κ' → NonconstantLoop} {ε : ℝ}
    (hD : Lists D f) (hD' : Lists D' g) (h : EpsilonMatching ε D D') : Nonempty (Match f g ε) := by
  obtain ⟨E, hE⟩ := hD
  obtain ⟨E', hE'⟩ := hD'
  obtain ⟨M, h1, h2, h3⟩ := h
  have a1 (i) : (f i) = (E.symm i).val.1 := by rw [hE, E.apply_symm_apply]
  have a2 (i) : (g i) = (E'.symm i).val.1 := by rw [hE', E'.apply_symm_apply]
  refine ⟨⟨E.symm ⁻¹' M.source, E'.symm ⁻¹' M.target,
    ((E.symm.subtypeEquiv fun _ => Iff.rfl).trans M.equiv).trans (E'.symm.subtypeEquiv fun _ => Iff.rfl).symm, fun i => ?_, fun i hi => ?_,
    fun i hi => ?_⟩⟩
  · have := h1 ⟨E.symm i.1,i.2⟩
    rw [a1, a2]
    simpa [occurrenceLoop] using this
  · rw [a1]; exact h2 _ hi
  · rw [a2]; exact h3 _ hi

theorem of_match {D D' : LoopCollection} {κ κ' : Type} {f : κ → NonconstantLoop} {g : κ' → NonconstantLoop} {ε : ℝ}
    (hD : Lists D f) (hD' : Lists D' g) (M : Match f g ε) : EpsilonMatching ε D D' := by
  obtain ⟨E, hE⟩ := hD
  obtain ⟨E', hE'⟩ := hD'
  refine ⟨⟨E ⁻¹' M.source, E' ⁻¹' M.target,
    ((E.subtypeEquiv fun _ => Iff.rfl).trans M.equiv).trans (E'.subtypeEquiv fun _ => Iff.rfl).symm⟩, fun i => ?_, fun i hi => ?_,
    fun i hi => ?_⟩
  · have := M.near ⟨E i.1,i.2⟩
    change dLoop i.1.val.1.val _ ≤ ε
    unfold occurrenceLoop
    rw [hE, hE']
    simpa using this
  · unfold occurrenceLoop; rw [hE]; exact M.small _ hi
  · unfold occurrenceLoop; rw [hE']; exact M.small' _ hi

/-- Partners have the same coin: then the loops with coin s are matched. -/
def Match.sub {κ κ' : Type} {f : κ → NonconstantLoop} {g : κ' → NonconstantLoop} {ε : ℝ} (M : Match f g ε) (τ : κ → Bool) (τ' : κ' → Bool)
    (h : ∀ i, τ' (M.equiv i).1 = τ i.1) (s : Bool) :
    Match (fun i : {i // τ i = s} => f i.1) (fun i : {i // τ' i = s} => g i.1) ε where
  source := {i | i.1 ∈ M.source}
  target := {i | i.1 ∈ M.target}
  equiv :=
    { toFun := fun i => ⟨⟨(M.equiv ⟨i.1.1,i.2⟩).1, (h _).trans i.1.2⟩, (M.equiv ⟨i.1.1,i.2⟩).2⟩
      invFun := fun i => ⟨⟨(M.equiv.symm ⟨i.1.1,i.2⟩).1, by rw [← h, Equiv.apply_symm_apply]; exact i.1.2⟩, (M.equiv.symm ⟨i.1.1,i.2⟩).2⟩
      left_inv := fun i => by simp
      right_inv := fun i => by simp }
  near := fun i => M.near ⟨i.1.1,i.2⟩
  small := fun i hi => M.small i.1 hi
  small' := fun i hi => M.small' i.1 hi

/-- A matching gives a permutation of the coins. -/
theorem exists_perm {κ κ' : Type} {S : Set κ} {T : Set κ'} (e : S ≃ T) (hS : Finite S) {a : κ → ℕ} {b : κ' → ℕ}
    (ha : Function.Injective a) (hb : Function.Injective b) : ∃ π : ℕ ≃ ℕ, ∀ i : S, π (a i.1) = b (e i).1 := by
  let a' : S → ℕ := fun i => a i.1
  have ha' : Function.Injective a' := ha.comp Subtype.val_injective
  let A : S ≃ range a' := Equiv.ofInjective a' ha'
  let f : range a' ↪ ℕ := ⟨fun n => b (e (A.symm n)).1, hb.comp (Subtype.val_injective.comp (e.injective.comp A.symm.injective))⟩
  have hf : Finite (range a') := Finite.of_equiv _ A
  obtain ⟨π, hπ⟩ := Cardinal.extend_function_of_lt f (by rw [Cardinal.mk_nat]; exact Cardinal.lt_aleph0_of_finite _) ⟨Equiv.refl ℕ⟩
  refine ⟨π, fun i => ?_⟩
  have := hπ (A i)
  simpa [f, A, a'] using this

/-! The loops of a bare map. -/

/-- The loop i, as a nonconstant loop. -/
def ringLoopAt (b : Bare) (i : Loops b) : NonconstantLoop :=
  P266.ringLoop (ST1.representative b.2.1).1 (ST1.representative b.2.1).2 b.2.2 i

theorem ringLoopAt_val (b : Bare) (i : Loops b) : (ringLoopAt b i).val = ringAt b i := rfl

def keyAt (b : Bare) (i : Loops b) : ℕ := physicalLoopKey (ST1.representative b.2.1) i.out

theorem keyAt_injective (b : Bare) : Function.Injective (keyAt b) := fun i k h => by
  have := (P659.loopKey_iff _ _ _).1 h
  exact (Quot.out_eq i).symm.trans (this.trans (Quot.out_eq k))

theorem lists_loops (b : Bare) : Lists (loopsAt b) (ringLoopAt b) := by
  have h : loopsAt b = finiteCollection ((Finset.univ : Finset (Loops b)).val.map (ringLoopAt b)) := by
    unfold loopsAt ST4.loopCollection; rw [P266.finiteLoops_eq]; rfl
  rw [h]; exact lists_finite _

theorem signedAt_eq (b : Bare) (σ : ℕ → Bool) (s : Bool) :
    signedAt b σ s = P1861.withSign (ST1.representative b.2.1).1 (ST1.representative b.2.1).2 (fun i => σ (keyAt b i)) s b.2.2 := by
  have e : ((Finset.univ.filter fun a : Loops b => σ (physicalLoopKey (ST1.representative b.2.1) a.out) = s).val.filterMap
      fun a => simpleLoop (finiteTrace ((b.2,fun _ => 0) : FiniteSample b.1) a)) =
      (Finset.univ : Finset {a : Loops b // σ (keyAt b a) = s}).val.map fun a => ringLoopAt b a.1 := by
    have h1 : (fun a : Loops b => simpleLoop (finiteTrace ((b.2,fun _ => 0) : FiniteSample b.1) a)) = some ∘ ringLoopAt b :=
      funext fun a => P1861.simpleLoop_ring _ _ b.2.2 a
    rw [h1, Multiset.filterMap_eq_map]
    have h2 : (Finset.univ.filter fun a : Loops b => σ (physicalLoopKey (ST1.representative b.2.1) a.out) = s) =
        (Finset.univ : Finset {a : Loops b // σ (keyAt b a) = s}).map (Function.Embedding.subtype _) := by
      ext a
      refine ⟨fun h => Finset.mem_map.2 ⟨⟨a, (Finset.mem_filter.1 h).2⟩, Finset.mem_univ _, rfl⟩, fun h => ?_⟩
      obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 h
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, c.2⟩
    rw [h2, Finset.map_val, Multiset.map_map]
    rfl
  unfold signedAt P1861.withSign ST3.finiteCollection
  simp only [e]
  rfl

theorem lists_signed (b : Bare) (σ : ℕ → Bool) (s : Bool) :
    Lists (signedAt b σ s) fun i : {i : Loops b // σ (keyAt b i) = s} => ringLoopAt b i.1 := by
  rw [signedAt_eq]; exact lists_finite fun i : {i : Loops b // σ (keyAt b i) = s} => ringLoopAt b i.1

theorem lists_self (Γ : LoopCollection) : Lists Γ fun i : Occurrence Γ => i.val.1 := ⟨Equiv.refl _, fun _ => rfl⟩

/-- **One permutation of the coins for all loops**: after it the loops with sign s are as near to the thinned label as the loops are to the label. -/
theorem signed_near {b : Bare} {Γ : LoopCollection} {ε : ℝ} (hε : 0 ≤ ε) (M : Match (ringLoopAt b) (fun i : Occurrence Γ => i.val.1) ε) :
    ∃ π : ℕ ≃ ℕ, ∀ (σ : ℕ → Bool) (s : Bool), dist (signedAt b (σ ∘ π) s) (thin Γ σ s) ≤ ε := by
  obtain ⟨π, hπ⟩ := exists_perm M.equiv inferInstance (keyAt_injective b) (P493.occurrenceIndex_injective Γ)
  refine ⟨π, fun σ s => epsilonMatching_dist_le ε hε _ _ (of_match (lists_signed _ _ _) (lists_thin _ _ _) ?_)⟩
  exact M.sub (fun i => (σ ∘ π) (keyAt b i)) (fun i => σ (P493.occurrenceIndex i)) (fun i => by simp [hπ]) s

/-! The coins. -/

theorem coins_perm (π : ℕ ≃ ℕ) : ∃ T : (ℕ → Bool) ≃ᵐ (ℕ → Bool), (∀ σ, T σ = σ ∘ π) ∧ MeasurePreserving T coins coins := by
  have : IsProbabilityMeasure S08.fairSide := ⟨by simpa [S08.fairSide] using ENNReal.add_halves (1 : ℝ≥0∞)⟩
  refine ⟨MeasurableEquiv.piCongrLeft (fun _ => Bool) π.symm, fun σ => ?_, MeasurableEquiv.measurable _,
    Measure.infinitePi_map_piCongrLeft (fun _ : ℕ => S08.fairSide) π.symm⟩
  funext n
  simpa using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ℕ => Bool) π.symm σ (π n)

theorem coins_change (π : ℕ ≃ ℕ) (F : (ℕ → Bool) × Pool → ℝ) :
    ∫ p, F p ∂coins.prod poolLaw = ∫ p, F (p.1 ∘ π,p.2) ∂coins.prod poolLaw := by
  have := coins_probability
  obtain ⟨T, hT, hm⟩ := coins_perm π
  have h := (hm.prod (MeasurePreserving.id poolLaw)).integral_comp (T.measurableEmbedding.prodMap .id) F
  simpa [hT, Prod.map] using h.symm

end CriticalFK.P1840
