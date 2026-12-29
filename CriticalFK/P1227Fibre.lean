import CriticalFK.P1227Thin

/-! P1227: for a fixed root (path, source number, list) the worlds of all children are independent worlds. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1227
open S48 P908 P652

/-! One child. -/

/-- A list with a source number in front. -/
def front (t : ℝ) (L : ℕ → ℝ) (k : ℕ) : ℝ := if k = 0 then t else L (k - 1)

theorem measurable_front : Measurable fun q : ℝ × (ℕ → ℝ) => front q.1 q.2 := by
  refine Measurable.of_eval fun k => ?_
  unfold front
  by_cases hk : k = 0
  · simp only [hk, ite_true]; exact measurable_fst
  · simp only [hk, ite_false]; fun_prop

/-- The numbers `M` with another list at the root. -/
def row (M : P660.Marks) (L : ℕ → ℝ) : P660.Marks := Function.update M [] (front (M [] 0) L)

theorem measurable_row : Measurable fun q : P660.Marks × (ℕ → ℝ) => row q.1 q.2 := by
  have h : Measurable fun q : P660.Marks × (ℕ → ℝ) => (q.1, front (q.1 [] 0) q.2) :=
    measurable_fst.prodMk (measurable_front.comp (Measurable.prodMk (by fun_prop) measurable_snd))
  exact (P660.measurable_update (X := ℕ → ℝ) ([] : List ℕ)).comp h

theorem front_law : MeasurePreserving (fun q : ℝ × (ℕ → ℝ) => front q.1 q.2) (I01.seedLaw.prod listLaw) (many ℕ I01.seedLaw) := by
  refine of_comp (many_split I01.seedLaw (0 : ℕ) Nat.succ_injective Nat.succ_ne_zero) measurable_front ?_
  convert MeasurePreserving.id (many ℕ I01.seedLaw) using 1
  funext x k
  cases k <;> simp [front]

theorem row_law : MeasurePreserving (fun q : P660.Marks × (ℕ → ℝ) => row q.1 q.2) (P660.marksLaw.prod listLaw) P660.marksLaw := by
  have hu : MeasurePreserving (fun p : P660.Marks × (ℕ → ℝ) => Function.update p.1 ([] : List ℕ) p.2) (P660.marksLaw.prod listLaw) P660.marksLaw :=
    ⟨P660.measurable_update _, P660.resample_one (many ℕ I01.seedLaw) ([] : List ℕ)⟩
  have h1 : MeasurePreserving (fun p : (P660.Marks × (ℕ → ℝ)) × (ℕ → ℝ) => (Function.update p.1.1 ([] : List ℕ) p.1.2, p.2))
      ((P660.marksLaw.prod listLaw).prod listLaw) (P660.marksLaw.prod listLaw) := hu.prod (MeasurePreserving.id listLaw)
  refine of_comp h1 measurable_row ?_
  have h2 : MeasurePreserving (fun r : (ℕ → ℝ) × (ℕ → ℝ) => front (r.1 0) r.2) (listLaw.prod listLaw) listLaw :=
    front_law.comp ((measurePreserving_eval_infinitePi (fun _ : ℕ => I01.seedLaw) 0).prod (MeasurePreserving.id listLaw))
  have h3 := (hu.comp ((MeasurePreserving.id P660.marksLaw).prod h2)).comp (measurePreserving_prodAssoc P660.marksLaw listLaw listLaw)
  convert h3 using 1
  funext p
  simp only [row, Function.update_self, Function.update_idem, Function.comp]
  rfl

variable {Ω : Type} [MeasurableSpace Ω] (T : TreeSpace Ω)

/-- The list of a child, from the kept numbers `s`. -/
def g1 (c : Coord) (q : (ℕ → ℝ) × (ℕ → ℝ)) : ℕ → ℝ := if c.1 = [] then mix (ownC c c.2.1) (ownC c c.2.2.1) q.1 q.2 else q.2
/-- The numbers of a child. -/
def g2 (c : Coord) (q : P660.Marks × (ℕ → ℝ)) : P660.Marks := if c.1 = [] then row q.1 q.2 else q.1
/-- Disk and numbers of a child. -/
def g3 (c : Coord) (q : Ω × P660.Marks) : LoopDisk × P660.Marks := (if c.1 = [] then T.disk q.1 else turn (q.2 [] 0) (T.disk q.1), q.2)

theorem g1_law {c : Coord} (h : c.1 = [] → 0 ≤ ownC c c.2.1 ∧ ownC c c.2.1 < ownC c c.2.2.1 ∧ ownC c c.2.2.1 ≤ 1) :
    MeasurePreserving (g1 c) (listLaw.prod listLaw) listLaw := by
  by_cases hc : c.1 = []
  · have e : g1 c = fun q => mix (ownC c c.2.1) (ownC c c.2.2.1) q.1 q.2 := funext fun q => by unfold g1; rw [ite_eq_left hc]
    rw [e]; exact mix_law (h hc).1 (h hc).2.1 (h hc).2.2
  · have e : g1 c = Prod.snd := funext fun q => by unfold g1; rw [ite_eq_right hc]
    rw [e]; exact measurePreserving_snd

theorem g2_law (c : Coord) : MeasurePreserving (g2 c) (P660.marksLaw.prod listLaw) P660.marksLaw := by
  by_cases hc : c.1 = []
  · have e : g2 c = fun q => row q.1 q.2 := funext fun q => by unfold g2; rw [ite_eq_left hc]
    rw [e]; exact row_law
  · have e : g2 c = Prod.fst := funext fun q => by unfold g2; rw [ite_eq_right hc]
    rw [e]; exact measurePreserving_fst

theorem measurable_g3 (hT : IsDiskTree T) : Measurable fun q : Coord × Ω × P660.Marks => g3 T q.1 q.2 := by
  have h1 : Measurable fun q : Coord × Ω × P660.Marks => T.disk q.2.1 := hT.2.1.comp measurable_snd.fst
  have h2 : Measurable fun q : Coord × Ω × P660.Marks => q.2.2 [] 0 := by fun_prop
  exact (Measurable.ite (measurable_fst.fst (measurableSet_singleton [])) h1 (P660.measurable_turn2.comp (h2.prodMk h1))).prodMk measurable_snd.snd

theorem g3_law (hT : IsDiskTree T) (c : Coord) : MeasurePreserving (g3 T c) (T.law.prod P660.marksLaw) (unitLaw.prod P660.marksLaw) := by
  have := hT.1
  have := P660.unit_prob hT
  have hd : MeasurePreserving T.disk T.law unitLaw := ⟨hT.2.1, hT.2.2.2.2.2.1⟩
  by_cases hc : c.1 = []
  · have e : g3 T c = Prod.map T.disk id := funext fun q => by unfold g3; rw [ite_eq_left hc]; rfl
    rw [e]; exact hd.prod (MeasurePreserving.id _)
  · have m : Measurable (Function.uncurry fun (M : P660.Marks) (ω : Ω) => turn (M [] 0) (T.disk ω)) :=
      P660.measurable_turn2.comp ((show Measurable fun q : P660.Marks × Ω => q.1 [] 0 by fun_prop).prodMk (hT.2.1.comp measurable_snd))
    have h1 : MeasurePreserving (fun p : P660.Marks × Ω => (p.1, turn (p.1 [] 0) (T.disk p.2))) (P660.marksLaw.prod T.law) (P660.marksLaw.prod unitLaw) :=
      (MeasurePreserving.id P660.marksLaw).skew_product m (Eventually.of_forall fun M => by
        change Measure.map (turn (M [] 0) ∘ T.disk) T.law = unitLaw
        rw [← Measure.map_map (P651.measurable_turn _) hT.2.1, hd.map_eq, P651.turn_law])
    convert (Measure.measurePreserving_swap.comp h1).comp Measure.measurePreserving_swap using 1
    funext q; simp only [g3, hc, ite_false, Function.comp]; rfl

/-! All children. -/

/-- Uniforms of the addresses. -/
abbrev noiseLaw : Measure (List ℕ → unitInterval) := many (List ℕ) volume

/-- Samples of the pieces; numbers below the children; numbers for the kept entries; lists for the places outside of the windows; uniforms. -/
abbrev Fib (Ω : Type) := ((ℕ → Ω) × ((ℕ → P660.Marks) × ((ℕ ⊕ (ℕ × ℕ) → ℝ) × (ℕ → ℕ → ℝ)))) × (ℕ → List ℕ → unitInterval)

def fibLaw (T : TreeSpace Ω) : Measure (Fib Ω) :=
  ((many ℕ T.law).prod ((many ℕ P660.marksLaw).prod ((many (ℕ ⊕ (ℕ × ℕ)) I01.seedLaw).prod (many ℕ listLaw)))).prod (many ℕ noiseLaw)

/-- The world of a child with the rim `c`: `ω` the sample of its piece, `x` the list of the root. -/
def childWorld (c : Coord) (x : ℕ → ℝ) (ω : Ω) (M : P660.Marks) (U : ℕ → ℝ) (V : List ℕ → unitInterval) : World :=
  (g3 T c (ω, g2 c (M, keep c x U)), V)

/-- Worlds of the children, from independent numbers `s` for the kept entries. -/
theorem fibre_core (hT : IsDiskTree T) {c : ℕ → Coord} {φ : ℕ × ℕ → ℕ ⊕ (ℕ × ℕ)} {r : ℕ → ℕ} (hφ : Function.Injective φ) (hr : Function.Injective r)
    (hc : ∀ i, (c i).1 = [] → 0 ≤ ownC (c i) (c i).2.1 ∧ ownC (c i) (c i).2.1 < ownC (c i) (c i).2.2.1 ∧ ownC (c i) (c i).2.2.1 ≤ 1) :
    MeasurePreserving (fun (q : Fib Ω) i => ((g3 T (c i) (q.1.1 (r i), g2 (c i) (q.1.2.1 i, g1 (c i) (fun n => q.1.2.2.1 (φ (i, n)), q.1.2.2.2 i))),
      q.2 i) : World)) (fibLaw T) (many ℕ worldLaw) := by
  have := hT.1
  have := P660.unit_prob hT
  have a1 : MeasurePreserving (fun (q : (ℕ ⊕ (ℕ × ℕ) → ℝ) × (ℕ → ℕ → ℝ)) i => g1 (c i) (fun n => q.1 (φ (i, n)), q.2 i))
      ((many (ℕ ⊕ (ℕ × ℕ)) I01.seedLaw).prod (many ℕ listLaw)) (many ℕ listLaw) :=
    ((many_map (ι := ℕ) fun i => g1_law (hc i)).comp (many_zip listLaw listLaw)).comp ((many_curry I01.seedLaw hφ).prod (MeasurePreserving.id _))
  have a2 : MeasurePreserving (fun (q : (ℕ → P660.Marks) × ((ℕ ⊕ (ℕ × ℕ) → ℝ) × (ℕ → ℕ → ℝ))) i =>
      g2 (c i) (q.1 i, g1 (c i) (fun n => q.2.1 (φ (i, n)), q.2.2 i)))
      ((many ℕ P660.marksLaw).prod ((many (ℕ ⊕ (ℕ × ℕ)) I01.seedLaw).prod (many ℕ listLaw))) (many ℕ P660.marksLaw) :=
    ((many_map (ι := ℕ) fun i => g2_law (c i)).comp (many_zip P660.marksLaw listLaw)).comp ((MeasurePreserving.id _).prod a1)
  have a3 := ((many_map (ι := ℕ) fun i => g3_law T hT (c i)).comp (many_zip T.law P660.marksLaw)).comp ((many_inj T.law hr).prod a2)
  exact (many_zip (ι := ℕ) (unitLaw.prod P660.marksLaw) noiseLaw).comp (a3.prod (MeasurePreserving.id _))

end CriticalFK.P1227
