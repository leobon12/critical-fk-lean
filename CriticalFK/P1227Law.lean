import CriticalFK.P908Good
import CriticalFK.P908Agree

/-! P1227: two fans of one tree with the same start window have the same law of all nodes and all numbers together. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1227
open S48 P908

variable {Ω Z Z' : Type} [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace Z'] {T : TreeSpace Ω}

/-- All prefixes. -/
def prefixes (I : Finset (List ℕ)) : Finset (List ℕ) := I.biUnion fun a => a.inits.toFinset

theorem prefixes_closed (I : Finset (List ℕ)) : Closed (prefixes I) := fun a ha c hc => by
  simp only [prefixes, Finset.mem_biUnion, List.mem_toFinset, List.mem_inits] at ha ⊢
  obtain ⟨b, hb, h⟩ := ha
  exact ⟨b, hb, hc.trans h⟩

theorem measurable_all {Φ : FanSpace T Z} (h : IsFan Φ) : Measurable fun z => (Φ.node z, Φ.marks z) :=
  (Measurable.of_eval h.2.2.2.2.1).prodMk h.2.2.2.2.2.1

theorem law_eq [StandardBorelSpace Ω] {Φ : FanSpace T Z} {Ψ : FanSpace T Z'} (h : IsFan Φ) (h' : IsFan Ψ) (hs : Φ.start = Ψ.start) :
    Φ.law.map (fun z => (Φ.node z, Φ.marks z)) = Ψ.law.map fun z => (Ψ.node z, Ψ.marks z) := by
  have := h.1.1
  obtain ⟨ω0⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure T.law
  have p1 := h.2.2.2.1
  have p2 := h'.2.2.2.1
  have hz : ∀ᵐ z ∂Φ.law, (∀ a, Plain (Φ.path z a)) ∧ P660.Aims Φ z ∧ P660.Gives Φ z := (typical_ae h).mono fun z h => h.2
  have hz' : ∀ᵐ z ∂Ψ.law, (∀ a, Plain (Ψ.path z a)) ∧ P660.Aims Ψ z ∧ P660.Gives Ψ z := (typical_ae h').mono fun z h => h.2
  have key : ∀ I : Finset (List ℕ), Φ.law.map (readout Φ ω0 (prefixes I) (I.sup List.length + 1)) =
      Ψ.law.map (readout Ψ ω0 (prefixes I) (I.sup List.length + 1)) := fun I => by
    have e := agree h h' hz hz' ω0 (prefixes_closed I) (I.sup List.length + 1)
    have hu : Agree T (toCoord (startRim Φ.start)) (toCoord (startRim Ψ.start)) (prefixes I) (I.sup List.length + 1) = univ :=
      eq_univ_of_forall fun x a _ _ => by rw [hs]
    rwa [hu, Measure.restrict_univ, Measure.restrict_univ] at e
  have q1 : IsProbabilityMeasure (Φ.law.map fun z => (Φ.node z, Φ.marks z)) := (Measure.isProbabilityMeasure_map_iff (measurable_all h).aemeasurable).2 p1
  have q2 : IsProbabilityMeasure (Ψ.law.map fun z => (Ψ.node z, Ψ.marks z)) := (Measure.isProbabilityMeasure_map_iff (measurable_all h').aemeasurable).2 p2
  refine Measure.ext_prod fun {A B} hA hB => ?_
  have e1 : ∀ {W : Type} [MeasurableSpace W] {Θ : FanSpace T W}, IsFan Θ → ∀ {A : Set (List ℕ → Ω)}, MeasurableSet A →
      (Θ.law.map fun z => (Θ.node z, Θ.marks z)) (A ×ˢ B) = ((Θ.law.restrict (Θ.marks ⁻¹' B)).map Θ.node) A := by
    intro W _ Θ hΘ A hA
    have hn : Measurable Θ.node := Measurable.of_eval hΘ.2.2.2.2.1
    rw [Measure.map_apply (measurable_all hΘ) (hA.prod hB), Measure.map_apply hn hA, Measure.restrict_apply (hn hA)]
    rfl
  rw [e1 h hA, e1 h' hA]
  congr 1
  refine IsProjectiveLimit.unique (P := fun I : Finset (List ℕ) => ((Φ.law.restrict (Φ.marks ⁻¹' B)).map Φ.node).map I.restrict) (fun I => rfl) fun I => ?_
  refine Measure.ext fun S hS => ?_
  have mr : Measurable (I.restrict : (List ℕ → Ω) → _) := by fun_prop
  let G : Set (Data Ω) := {x | I.restrict x.1 ∈ S ∧ x.2.2 ∈ B}
  have mG : MeasurableSet G := ((mr.comp measurable_fst) hS).inter ((measurable_snd.comp measurable_snd) hB)
  have e2 : ∀ {W : Type} [MeasurableSpace W] {Θ : FanSpace T W}, IsFan Θ →
      (((Θ.law.restrict (Θ.marks ⁻¹' B)).map Θ.node).map I.restrict) S = (Θ.law.map (readout Θ ω0 (prefixes I) (I.sup List.length + 1))) G := by
    intro W _ Θ hΘ
    have hn : Measurable Θ.node := Measurable.of_eval hΘ.2.2.2.2.1
    rw [Measure.map_apply mr hS, Measure.map_apply hn (mr hS), Measure.restrict_apply (hn (mr hS)), Measure.map_apply (measurable_readout hΘ _ _ _) mG]
    congr 1
    ext z
    have e3 : I.restrict (readout Θ ω0 (prefixes I) (I.sup List.length + 1) z).1 = I.restrict (Θ.node z) := by
      funext a
      have h1 : a.1 ∈ prefixes I := by
        simp only [prefixes, Finset.mem_biUnion, List.mem_toFinset, List.mem_inits]
        exact ⟨a, a.2, List.prefix_rfl⟩
      have h2 : a.1.length < I.sup List.length + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := List.length) a.2)
      change (if _ then _ else _) = _
      rw [ite_eq_left ⟨h1, h2⟩]; rfl
    change (I.restrict (Θ.node z) ∈ S ∧ Θ.marks z ∈ B) ↔ (I.restrict (readout Θ ω0 (prefixes I) (I.sup List.length + 1) z).1 ∈ S ∧ Θ.marks z ∈ B)
    rw [e3]
  rw [e2 h, e2 h', key I]

end CriticalFK.P1227
#print axioms CriticalFK.P1227.law_eq
