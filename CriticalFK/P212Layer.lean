import CriticalFK.P202Measurable
import CriticalFK.P201Window

/-! P212: the space of layers separates points by countably many Borel tests; almost sure statements
about the graph of a layer valued map do not need a measurable property. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P212
open S10

/-- Measurability into the space of layers. -/
theorem measurable_layer_of {X : Type*} [MeasurableSpace X] {g : X → Layer}
    (h1 : ∀ O : Set ℂ, IsOpen O → MeasurableSet {x | ((g x).trace ∩ O).Nonempty})
    (h2 : ∀ n, Measurable fun x => (g x).label n) : Measurable g := by
  refine Measurable.of_comap_le ?_
  show MeasurableSpace.comap g (MeasurableSpace.comap Layer.trace planeHitting ⊔
    MeasurableSpace.comap Layer.label inferInstance) ≤ _
  rw [MeasurableSpace.comap_sup, sup_le_iff, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
  constructor
  · rw [planeHitting, MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨_, ⟨O, hO, rfl⟩, rfl⟩
    exact h1 O hO
  · exact (measurable_pi_iff.2 h2).comap_le

/-- The countable code of a layer. -/
def code (A : Layer) : (ℕ → Prop) × (ℕ → ℝ) :=
  (fun n => (A.trace ∩ (P201.bl n : Set ℂ)).Nonempty, A.label)

theorem code_inj : Function.Injective code := by
  intro A B h
  have h1 := congrArg Prod.fst h
  have key : ∀ A B : Layer, (code A).1 = (code B).1 → A.trace ⊆ B.trace := fun A B h z hz => by
    by_contra hn
    obtain ⟨n, hn1, hn2⟩ := P201.exists_bl B.closed.isClosed.isOpen_compl hn
    have : (B.trace ∩ (P201.bl n : Set ℂ)).Nonempty := (congrFun h n).mp ⟨z, hz, hn1⟩
    obtain ⟨w, hw, hw2⟩ := this
    exact hn2 hw2 hw
  have h2 : A.closed = B.closed := TopologicalSpace.Closeds.ext
    ((key A B h1).antisymm (key B A h1.symm))
  have h3 : A.label = B.label := congrArg Prod.snd h
  cases A; cases B; simp only at h2 h3; subst h2; subst h3; rfl

theorem measurable_code : Measurable code := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun n => ?_) P202.measurable_label
  exact measurableSet_setOfPred.1 (P202.measurable_layer_hit (P201.bl n).isOpen)

/-- A sample of the graph law lies on the graph. -/
theorem ae_graph {X : Type*} [MeasurableSpace X] (μ : Measure X) {G : X → Layer}
    (hG : Measurable G) : ∀ᵐ x ∂μ.map (fun t => (t, G t)), x.2 = G x.1 := by
  have hs : MeasurableSet {x : X × Layer | x.2 = G x.1} := by
    have : {x : X × Layer | x.2 = G x.1} = {x | code x.2 = code (G x.1)} := by
      ext x; exact code_inj.eq_iff.symm
    rw [this]
    exact measurableSet_eq_fun (measurable_code.comp measurable_snd)
      (measurable_code.comp (hG.comp measurable_fst))
  exact (ae_map_iff (measurable_id.prodMk hG).aemeasurable hs).2 (ae_of_all _ fun _ => rfl)

/-- Almost sure statements pass to the graph law, for any property. -/
theorem ae_graph_of {X : Type*} [MeasurableSpace X] {μ : Measure X} {G : X → Layer}
    (hG : Measurable G) {p : X → Layer → Prop} (h : ∀ᵐ t ∂μ, p t (G t)) :
    ∀ᵐ x ∂μ.map (fun t => (t, G t)), p x.1 x.2 := by
  have hq : Measurable fun t => (t, G t) := measurable_id.prodMk hG
  have h1 : ∀ᵐ x ∂μ.map (fun t => (t, G t)), p x.1 (G x.1) := by
    refine ae_of_ae_map (μ := μ.map fun t => (t, G t)) (f := Prod.fst)
      measurable_fst.aemeasurable (p := fun t => p t (G t)) ?_
    rw [Measure.map_map measurable_fst hq]
    show ∀ᵐ t ∂μ.map id, _
    rwa [Measure.map_id]
  filter_upwards [h1, ae_graph μ hG] with x hx he
  rw [he]; exact hx

end CriticalFK.P212
