import CriticalFK.P1231Tools
import CriticalFK.P1231Joint

/-! P1231: the limit root is drawn back from its record and from children which are read from the common noise. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical unitInterval
namespace CriticalFK.P1231
open S48 P658 P909

theorem limit_side (hL : LimitBranch) {Ω Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z]
    {T : TreeSpace Ω} {Φ : FanSpace T Z} (hΦ : IsFan Φ) {M : Master T} (hM : M.Good) :
    ∃ rec : Z → LimitRich, Measurable rec ∧ (∀ᵐ z ∂Φ.law, rec z = limitRich Φ z) ∧
      (∀ᵐ z ∂Φ.law, ∀ i, Valid (kidStart Φ.start (rec z).1 i)) ∧
      ∃ F : Z × ((ℕ → M.N) × I) → Z, Measurable F ∧
        (Φ.law.prod ((Measure.infinitePi fun _ : ℕ => M.law).prod (volume : Measure I))).map F = Φ.law ∧
        ∀ᵐ p ∂Φ.law.prod ((Measure.infinitePi fun _ : ℕ => M.law).prod (volume : Measure I)), limitRich Φ (F p) = rec p.1 ∧
          ∀ i, Sub Φ (F p) i (M.node (kidStart Φ.start (rec p.1).1 i) (p.2.1 i), M.marks (p.2.1 i)) := by
  have := hM.1
  have := hΦ.2.2.2.1
  obtain ⟨hr, hv, Q, hQ, q1, q2, q3⟩ := hL Ω Z T Φ hΦ M hM
  let rec' := hr.mk (limitRich Φ)
  have hrm : Measurable rec' := hr.measurable_mk
  have hre : ∀ᵐ z ∂Φ.law, rec' z = limitRich Φ z := hr.ae_eq_mk.mono fun z hz => hz.symm
  have hG : AEMeasurable (fun q : Z × (ℕ → (List ℕ → Ω) × Marks) => (limitRich Φ q.1, q.2)) Q := by
    have hr' := hr
    rw [← q1] at hr'
    exact (hr'.comp_measurable measurable_fst).prodMk measurable_snd.aemeasurable
  have i1 : StandardBorelSpace (List ℕ → Ω) := inferInstance
  have i2 : StandardBorelSpace (ℕ → ℝ) := inferInstance
  have i3 : StandardBorelSpace Marks := StandardBorelSpace.pi_countable
  have i4 : StandardBorelSpace ((List ℕ → Ω) × Marks) := StandardBorelSpace.prod
  have i5 : StandardBorelSpace (ℕ → (List ℕ → Ω) × Marks) := StandardBorelSpace.pi_countable
  have i6 : StandardBorelSpace (Z × (ℕ → (List ℕ → Ω) × Marks)) := StandardBorelSpace.prod
  have i7 : StandardBorelSpace LimitRich := inferInstance
  have i8 : StandardBorelSpace (LimitRich × (ℕ → (List ℕ → Ω) × Marks)) := StandardBorelSpace.prod
  obtain ⟨g, hg, g1, g2⟩ := redraw hG
  set ν := Measure.infinitePi fun _ : ℕ => M.law with hν
  have hK := measurable_readKids hM Φ.start
  have hL1 : MeasurePreserving (fun p : Z × (ℕ → M.N) => readKids M Φ.start (rec' p.1, p.2)) (Φ.law.prod ν)
      (Q.map fun q => (limitRich Φ q.1, q.2)) := by
    have a1 : MeasurePreserving (Prod.map rec' id) (Φ.law.prod ν) ((Φ.law.map (limitRich Φ)).prod ν) :=
      MeasurePreserving.prod ⟨hrm, Measure.map_congr hre⟩ (MeasurePreserving.id ν)
    exact (⟨hK, q2.symm⟩ : MeasurePreserving (readKids M Φ.start) _ _).comp a1
  have hA : MeasurePreserving (fun p : Z × ((ℕ → M.N) × I) => (readKids M Φ.start (rec' p.1, p.2.1), p.2.2))
      (Φ.law.prod (ν.prod (volume : Measure I))) ((Q.map fun q => (limitRich Φ q.1, q.2)).prod (volume : Measure I)) :=
    (hL1.prod (MeasurePreserving.id (volume : Measure I))).comp (measurePreserving_prodAssoc Φ.law ν (volume : Measure I)).symm
  have hB : MeasurePreserving (fun p : Z × ((ℕ → M.N) × I) => g (readKids M Φ.start (rec' p.1, p.2.1), p.2.2))
      (Φ.law.prod (ν.prod (volume : Measure I))) Q := (⟨hg, g1⟩ : MeasurePreserving g _ _).comp hA
  have hC := (⟨measurable_fst, q1⟩ : MeasurePreserving Prod.fst Q Φ.law).comp hB
  refine ⟨rec', hrm, hre, ?_, _, hC.measurable, hC.map_eq, ?_⟩
  · filter_upwards [hv, hre] with z h1 h2 i
    rw [h2]; exact h1 i
  · filter_upwards [hA.quasiMeasurePreserving.ae g2, hB.quasiMeasurePreserving.ae q3] with p a1 a2
    refine ⟨congrArg Prod.fst a1, fun i => ?_⟩
    have a3 := a2 i
    have a4 : (g (readKids M Φ.start (rec' p.1, p.2.1), p.2.2)).2 = (readKids M Φ.start (rec' p.1, p.2.1)).2 := congrArg Prod.snd a1
    rw [a4] at a3
    exact a3

end CriticalFK.P1231
#print axioms CriticalFK.P1231.limit_side
