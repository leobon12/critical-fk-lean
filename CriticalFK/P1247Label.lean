import CriticalFK.P1247Coin
import CriticalFK.P209SideId

/-! P1247: `LabelFlip` in every Dirichlet domain, from the fair signs. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1247
open S10

/-- Sets of the plane with the hitting sigma algebra. -/
def Hit : Type := Set ℂ
instance : MeasurableSpace Hit := planeHitting

/-- A layer from its closed set and its signs. -/
def mk (c : ℝ) (q : Hit × (ℕ → Bool)) : Layer :=
  ⟨⟨closure (show Set ℂ from q.1), isClosed_closure⟩, fun k => ht c (q.2 k)⟩

theorem measurable_mk (c : ℝ) : Measurable (mk c) := by
  refine measurable_iff_le_map.2 (sup_le ?_ ?_)
  · refine MeasurableSpace.comap_le_iff_le_map.2 ?_
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨O, hO, rfl⟩
    change MeasurableSet {q : Hit × (ℕ → Bool) | (closure (show Set ℂ from q.1) ∩ O).Nonempty}
    have e : {q : Hit × (ℕ → Bool) | (closure (show Set ℂ from q.1) ∩ O).Nonempty} =
        Prod.fst ⁻¹' {A : Hit | ((show Set ℂ from A) ∩ O).Nonempty} := by
      ext q; exact closure_inter_open_nonempty_iff hO
    have hh : MeasurableSet {A : Hit | ((show Set ℂ from A) ∩ O).Nonempty} :=
      MeasurableSpace.measurableSet_generateFrom ⟨O, hO, rfl⟩
    rw [e]
    exact measurable_fst hh
  · refine MeasurableSpace.comap_le_iff_le_map.2 ?_
    have : Measurable fun q : Hit × (ℕ → Bool) => fun k => ht c (q.2 k) :=
      measurable_pi_iff.2 fun k => (measurable_of_countable (ht c)).comp
        ((measurable_pi_apply k).comp measurable_snd)
    exact this.le_map

theorem mk_trace (c : ℝ) (A : Layer) (s : ℕ → Bool) : (mk c (A.trace, s)).trace = A.trace :=
  A.closed.isClosed.closure_eq

theorem measurable_hit : Measurable fun A : Layer => (show Hit from A.trace) :=
  Measurable.mono (comap_measurable (m := planeHitting) Layer.trace) le_sup_left le_rfl

theorem measurable_sg (U : Window) (c : ℝ) : Measurable (sg U c) :=
  measurable_pi_iff.2 fun k => measurable_to_bool (by
    have : (fun A => sg U c A k) ⁻¹' {true} = {A | CellIndex U A k} ∩ {A | A.label k = ht c true} := by
      ext A; simp [sg]
    rw [this]
    exact (measurable_index U k).inter (measurable_label_eq k _))

/-- Finite measures on a product with a sequence of signs agree when the cylinders do. -/
theorem ext_signs {X : Type*} [MeasurableSpace X] {μ ν : Measure (X × (ℕ → Bool))}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ C, MeasurableSet C → ∀ (F : Finset ℕ) (ε : ℕ → Bool),
      μ {q | q.1 ∈ C ∧ ∀ k ∈ F, q.2 k = ε k} = ν {q | q.1 ∈ C ∧ ∀ k ∈ F, q.2 k = ε k}) :
    μ = ν := by
  apply Measure.ext_prod
  intro C D hC hD
  let η : Measure (X × (ℕ → Bool)) → Measure (ℕ → Bool) := fun m =>
    (m.restrict (Prod.fst ⁻¹' C)).map Prod.snd
  have he : η μ = η ν := by
    apply IsProjectiveLimit.unique (P := fun s : Finset ℕ => (η ν).map s.restrict)
    swap; · exact fun _ => rfl
    intro s
    have hr : Measurable (s.restrict : (ℕ → Bool) → (s → Bool)) :=
      measurable_pi_iff.2 fun j => measurable_pi_apply (j : ℕ)
    apply Measure.ext_of_singleton
    intro ε
    have key : ∀ m : Measure (X × (ℕ → Bool)), (η m).map s.restrict {ε} =
        m {q | q.1 ∈ C ∧ ∀ k ∈ s, q.2 k = if hk : k ∈ s then ε ⟨k, hk⟩ else false} := by
      intro m
      rw [Measure.map_map hr measurable_snd,
        Measure.map_apply (hr.comp measurable_snd) (measurableSet_singleton _),
        Measure.restrict_apply ((hr.comp measurable_snd) (measurableSet_singleton _))]
      congr 1
      ext q
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h2, fun k hk => ?_⟩
        rw [dite_eq_left hk]
        exact congrFun h1 ⟨k, hk⟩
      · rintro ⟨h1, h2⟩
        refine ⟨funext fun k => ?_, h1⟩
        have := h2 k k.2
        rw [dite_eq_left k.2] at this
        exact this
    rw [key, key]
    exact h C hC s _
  have key : ∀ m : Measure (X × (ℕ → Bool)), m (C ×ˢ D) = η m D := by
    intro m
    rw [Measure.map_apply measurable_snd hD, Measure.restrict_apply (measurable_snd hD)]
    congr 1
    ext q; simp [and_comm]
  rw [key, key, he]

variable {U : Window} {c : ℝ}

/-- Layers in `B` with a cell at `i` which has the label `s`. -/
def At (U : Window) (c : ℝ) (B : Set Layer) (i : ℕ) (s : Bool) : Set Layer :=
  {A | A ∈ B ∧ CellIndex U A i ∧ A.label i = ht c s}

theorem measurable_at {B : Set Layer} (hB : MeasurableSet B) (i : ℕ) (s : Bool) :
    MeasurableSet (At U c B i s) :=
  hB.inter ((measurable_index U i).inter (measurable_label_eq i _))

/-- The closed set and the signs, with the sign at `i` erased. -/
def read (U : Window) (c : ℝ) (i : ℕ) (A : Layer) : Hit × (ℕ → Bool) :=
  (A.trace, Function.update (sg U c A) i false)

theorem measurable_read (i : ℕ) : Measurable (read U c i) := by
  refine measurable_hit.prodMk (measurable_pi_iff.2 fun k => ?_)
  by_cases hk : k = i
  · subst hk; simp only [Function.update_self]; exact measurable_const
  · simp only [Function.update_of_ne hk]
    exact (measurable_pi_apply k).comp (measurable_sg U c)

/-- The joint law of the closed set and of all other labels is the same for both labels at `i`. -/
theorem read_law [IsFiniteMeasure (S43.signedLayerLaw U c)] (hf : S43.FairLabels U c)
    (hl : ∀ᵐ A ∂S43.signedLayerLaw U c, ∀ n, CellIndex U A n →
      A.label n = ht c false ∨ A.label n = ht c true) {B : Set Layer} (hB : OnTrace B) (i : ℕ) :
    ((S43.signedLayerLaw U c).restrict (At U c B i true)).map (read U c i) =
      ((S43.signedLayerLaw U c).restrict (At U c B i false)).map (read U c i) := by
  refine ext_signs fun C hC F ε => ?_
  have hset : MeasurableSet {q : Hit × (ℕ → Bool) | q.1 ∈ C ∧ ∀ k ∈ F, q.2 k = ε k} := by
    refine (measurable_fst hC).inter ?_
    have e : {q : Hit × (ℕ → Bool) | ∀ k ∈ F, q.2 k = ε k} =
        ⋂ k, ⋂ (_ : k ∈ F), {q | q.2 k = ε k} := by ext q; simp
    change MeasurableSet {q : Hit × (ℕ → Bool) | ∀ k ∈ F, q.2 k = ε k}
    rw [e]
    exact .iInter fun k => .iInter fun _ =>
      measurableSet_eq_fun ((measurable_pi_apply k).comp measurable_snd) measurable_const
  have key : ∀ s, ((S43.signedLayerLaw U c).restrict (At U c B i s)).map (read U c i)
      {q | q.1 ∈ C ∧ ∀ k ∈ F, q.2 k = ε k} = if i ∈ F ∧ ε i = true then 0 else
        S43.signedLayerLaw U c {A | A ∈ (B ∩ {A | CellIndex U A i}) ∩ {A | (A.trace : Hit) ∈ C} ∧
          A.label i = ht c s ∧ (∀ k ∈ (∅ : Finset ℕ), A.label k = ht c (ε k)) ∧
          ∀ k ∈ F.erase i, sg U c A k = ε k} := by
    intro s
    rw [Measure.map_apply (measurable_read i) hset,
      Measure.restrict_apply ((measurable_read i) hset)]
    by_cases hi : i ∈ F ∧ ε i = true
    · rw [ite_eq_left hi]
      refine measure_mono_null (fun A hA => ?_) measure_empty
      have := hA.1.2 i hi.1
      simp [read, hi.2] at this
    · rw [ite_eq_right hi]
      congr 1
      ext A
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
        refine ⟨⟨⟨h3, h4⟩, h1⟩, h5, by simp, fun k hk => ?_⟩
        rw [← h2 k (Finset.mem_of_mem_erase hk)]
        exact (Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _).symm
      · rintro ⟨⟨⟨h3, h4⟩, h1⟩, h5, -, h2⟩
        refine ⟨⟨h1, fun k hk => ?_⟩, h3, h4, h5⟩
        by_cases hki : k = i
        · subst hki
          have : ε k = false := by simpa [hk] using hi
          rw [this]; exact Function.update_self _ _ _
        · rw [← h2 k (Finset.mem_erase.2 ⟨hki, hk⟩)]
          exact Function.update_of_ne hki _ _
  rw [key, key]
  split_ifs
  · rfl
  · exact flip_count hf hl ε (F.erase i) (Finset.notMem_erase _ _) ∅ (by simp) (by simp) _
      ((hB.inter (onTrace_index U i)).inter
        ⟨measurable_hit hC, fun A A' e => by
          change (A.trace : Hit) ∈ C ↔ (A'.trace : Hit) ∈ C
          rw [e]⟩)
      (fun A hA => ⟨hA.1.2, by simp⟩) true

end CriticalFK.P1247
