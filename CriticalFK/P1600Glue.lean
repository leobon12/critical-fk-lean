import CriticalFK.P1600Couple
import CriticalFK.P599Couple

/-! P1600: countably many members are coupled along ONE subsequence and over ONE limit sample. The members are drawn
independently given the limit sample; the sample space Ω is arbitrary. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical unitInterval
namespace CriticalFK.P1600
open P1382

variable {Ω T E A B : Type} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace E] [MeasurableSpace A]
  [MeasurableSpace B] [StandardBorelSpace T] [StandardBorelSpace E] [StandardBorelSpace A] [StandardBorelSpace B]

/-- A further subsequence which keeps the first N places. -/
theorem exists_keep {m : Member Ω T E A B} {P : Measure Ω} [IsProbabilityMeasure P] (hm : m.Ok P) (N : ℕ)
    (φ : ℕ → ℕ) : ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ (∀ j < N, ρ j = j) ∧ Couples m P (φ ∘ ρ) := by
  obtain ⟨r, hr, X, _, μ, π, Z, hμ, h⟩ := exists_couples hm φ
  let ρ : ℕ → ℕ := fun j => if j < N then j else r j
  have h1 : ∀ j, N ≤ j → ρ j = r j := fun j hj => ite_eq_right (not_lt.2 hj)
  have h2 : ∀ j < N, ρ j = j := fun j hj => ite_eq_left hj
  refine ⟨ρ, fun i j hij => ?_, h2, ?_⟩
  · by_cases hj : j < N
    · rw [h2 i (hij.trans hj), h2 j hj]; exact hij
    · rw [h1 j (not_lt.1 hj)]
      by_cases hi : i < N
      · rw [h2 i hi]; exact hij.trans_le hr.le_apply
      · rw [h1 i (not_lt.1 hi)]; exact hr hij
  · obtain ⟨Z', h'⟩ := h.keep hm N (r' := φ ∘ ρ) fun j hj => congrArg φ (h1 j hj)
    exact ⟨_, _, _, _, Z', inferInstance, h'⟩

/-- One subsequence for all members. -/
theorem common_subsequence {m : ℕ → Member Ω T E A B} {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : ∀ e, (m e).Ok P) : ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ e, Couples (m e) P t := by
  choose ρ h1 h2 h3 using fun e φ => exists_keep (hm e) e φ
  let S : ℕ → ℕ → ℕ := fun e => Nat.rec id (fun e φ => φ ∘ ρ e φ) e
  have hS : ∀ e, S (e+1) = S e ∘ ρ e (S e) := fun e => rfl
  obtain ⟨t, ht, h4⟩ := P599.diagonal (S := S) (ρ := fun e => ρ e (S e)) strictMono_id (fun e => h1 e _)
    (fun e => h2 e _) hS
  refine ⟨t, ht, fun e => ?_⟩
  obtain ⟨s, hs, rfl⟩ := h4 e
  obtain ⟨X, _, μ, π, Z, hμ, h⟩ := h3 e (S e)
  exact ⟨X, _, μ, π, _, hμ, h.sub hs⟩

theorem measurableSet_eventually {X : Type} [MeasurableSpace X] {f : ℕ → X → Bool} (hf : ∀ j, Measurable (f j)) :
    MeasurableSet {p | ∀ᶠ j in atTop, f j p = true} := by
  simp only [eventually_atTop, ofPred_exists, ofPred_forall]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    hf j (measurableSet_singleton true)

/-- The coupling on Ω × (copies of the stages). -/
theorem Coupled.normal {m : Member Ω T E A B} {P : Measure Ω} {r : ℕ → ℕ} {X : Type} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {π : X → Ω} {Z : X → ℕ → A × Bits} (h : Coupled m P r μ π Z)
    (hm : m.Ok P) : Coupled m P r (μ.map fun x => (π x, Z x)) Prod.fst Prod.snd := by
  have hΨ : Measurable fun x => (π x, Z x) := h.mπ.prodMk h.mZ
  have hq := hm.q
  have ms : ∀ j, Measurable fun p : Ω × (ℕ → A × Bits) => p.2 j := fun j =>
    (measurable_pi_apply j).comp measurable_snd
  have mp : Measurable fun (p : Ω × (ℕ → A × Bits)) j => m.b (p.2 j).1 := measurable_pi_iff.2 fun j =>
    hm.b.comp (ms j).fst
  refine ⟨measurable_fst, measurable_snd, ?_, fun j => ?_, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hΨ]; exact h.base
  · rw [Measure.map_map (ms j) hΨ]; exact h.law j
  · have hM : MeasurableSet {p : Ω × (ℕ → A × Bits) | ∀ n, ∀ᶠ j in atTop, decide ((p.2 j).2 n = m.w p.1 n) = true} := by
      rw [ofPred_forall]
      refine MeasurableSet.iInter fun n => measurableSet_eventually fun j => ?_
      exact (measurable_of_countable fun u : Bool × Bool => decide (u.1 = u.2)).comp
        (((measurable_pi_apply n).comp (ms j).snd).prodMk ((measurable_pi_apply n).comp (hm.w.comp measurable_fst)))
    simp only [decide_eq_true_eq] at hM
    exact (ae_map_iff hΨ.aemeasurable hM).2 h.bits
  · have hM : MeasurableSet {p : Ω × (ℕ → A × Bits) | ∀ n, ∃ c : Bool, ∀ᶠ j in atTop,
        decide (m.v (r j) (p.2 j).1 n = c) = true} := by
      rw [ofPred_forall]
      refine MeasurableSet.iInter fun n => ?_
      rw [ofPred_exists]
      refine MeasurableSet.iUnion fun c => measurableSet_eventually fun j => ?_
      exact (measurable_of_countable fun u : Bool => decide (u = c)).comp
        ((measurable_pi_apply n).comp ((hm.v _).comp (ms j).fst))
    simp only [decide_eq_true_eq] at hM
    exact (ae_map_iff hΨ.aemeasurable hM).2 h.tests
  · have : IsProbabilityMeasure (μ.map fun x => (π x, Z x)) :=
      (Measure.isProbabilityMeasure_map_iff hΨ.aemeasurable).2 inferInstance
    refine (neut_iff (hm.t.comp measurable_fst) mp (hm.e.comp measurable_fst)).2 ?_
    rw [Measure.map_map (((hm.t.comp measurable_fst).prodMk mp).prodMk (hm.e.comp measurable_fst)) hΨ,
      Measure.map_map ((hm.t.comp measurable_fst).prodMk mp) hΨ]
    exact (neut_iff (hm.t.comp h.mπ) (h.past hm) (hm.e.comp h.mπ)).1 h.neut

/-- **The family**: all members over one limit sample, along one subsequence. -/
theorem family_coupling {m : ℕ → Member Ω T E A B} {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : ∀ e, (m e).Ok P) : ∃ t : ℕ → ℕ, StrictMono t ∧ ∃ μ : Measure (Ω × (ℕ → I)), IsProbabilityMeasure μ ∧
      (∀ S, μ (Prod.fst ⁻¹' S) = P S) ∧
      ∀ e, ∃ Z : Ω × (ℕ → I) → ℕ → A × Bits, Coupled (m e) P t μ Prod.fst Z := by
  obtain ⟨t, ht, h⟩ := common_subsequence hm
  let ν : Measure (ℕ → I) := Measure.infinitePi fun _ : ℕ => (volume : Measure I)
  refine ⟨t, ht, P.prod ν, inferInstance, fun S => ?_, fun e => ?_⟩
  · rw [← Measure.compProd_const]; exact compProd_fst_outer _ S
  obtain ⟨X, _, μ₀, π, Z, hμ, h1⟩ := h e
  have h2 := h1.normal (hm e)
  let Q := μ₀.map fun x => (π x, Z x)
  have hQ : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (h1.mπ.prodMk h1.mZ).aemeasurable).2 inferInstance
  have hneX : Nonempty X := nonempty_of_isProbabilityMeasure μ₀
  have : Nonempty (ℕ → A × Bits) := hneX.map Z
  obtain ⟨f, hf, hfl⟩ := Kernel.exists_measurable_map_eq_unitInterval (condDistrib Prod.snd Prod.fst Q)
  have h3 := law_lift (P := Q) (compProd_map_condDistrib (X := Prod.fst) (Y := Prod.snd) (μ := Q)
    measurable_fst.aemeasurable measurable_snd.aemeasurable).symm hf hfl (ν := P) (X' := id) measurable_id
    (by rw [Measure.map_id]; exact h2.base.symm)
  have hg : Measurable fun z : Ω × I => (z.1, f z.1 z.2) := measurable_fst.prodMk hf
  have hp : Measurable fun z : Ω × (ℕ → I) => (z.1, z.2 e) :=
    measurable_fst.prodMk ((measurable_pi_apply e).comp measurable_snd)
  have h4 : (P.prod ν).map (fun z => (z.1, f z.1 (z.2 e))) = Q := by
    have h5 : (P.prod volume).map (fun z : Ω × I => (z.1, f z.1 z.2)) = Q := h3.trans Measure.map_id
    rw [← h5, ← map_eval P e, Measure.map_map hg hp]; rfl
  exact ⟨_, h2.pull (hm e) (hg.comp hp) h4⟩

end CriticalFK.P1600
