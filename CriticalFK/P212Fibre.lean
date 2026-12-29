import CriticalFK.P212Layer
import CriticalFK.P212Nodes
import CriticalFK.P202Fibre
import CriticalFK.P202Infinity

/-! P212: almost sure statements given the half-layer. `down` holds for every property, `up` for
Borel ones. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open scoped ENNReal Classical
namespace CriticalFK.P212
open S10

variable {V : Window}

section
variable (μ : Measure (Fld V)) [IsProbabilityMeasure μ] {F : Fld V → Layer} (hF : Measurable F)

/-- The joint law of the field and its layer. -/
def jnt (F : Fld V → Layer) : Measure (Fld V × Layer) := μ.map fun T => (T, F T)

include hF in
theorem jnt_prob : IsProbabilityMeasure (jnt μ F) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_id.prodMk hF).aemeasurable).2 inferInstance

/-- The conditional law of the field given the layer. -/
def fib (F : Fld V → Layer) (hF : Measurable F) : Kernel Layer (Fld V) :=
  have := jnt_prob μ hF
  P202.fibre V (jnt μ F)

instance : IsMarkovKernel (fib μ F hF) := by
  have := jnt_prob μ hF
  unfold fib; infer_instance

theorem fib_joint : (μ.map F) ⊗ₘ fib μ F hF = μ.map fun T => (F T, T) := by
  have := jnt_prob μ hF
  have h := P202.fibre_joint (U := V) (P := jnt μ F)
  have hq : Measurable fun T : Fld V => (T, F T) := measurable_id.prodMk hF
  rw [show (jnt μ F).map Prod.snd = μ.map F from Measure.map_map measurable_snd hq,
    show (jnt μ F).map Prod.swap = μ.map fun T => (F T, T) from
      Measure.map_map measurable_swap hq] at h
  exact h

theorem down {p : Layer → Fld V → Prop} (h : ∀ᵐ T ∂μ, p (F T) T) :
    ∀ᵐ S ∂μ, ∀ᵐ T ∂fib μ F hF (F S), p (F S) T := by
  have h1 := ae_graph_of hF (p := fun T A => p A T) h
  have hq : Measurable fun T : Fld V => (T, F T) := measurable_id.prodMk hF
  have h2 : ∀ᵐ q ∂(μ.map F) ⊗ₘ fib μ F hF, p q.1 q.2 := by
    rw [fib_joint, show (μ.map fun T => (F T, T)) = (μ.map fun T => (T, F T)).map
      MeasurableEquiv.prodComm from (Measure.map_map measurable_swap hq).symm,
      MeasurableEquiv.prodComm.measurableEmbedding.ae_map_iff]
    exact h1
  have : IsProbabilityMeasure (μ.map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  exact ae_of_ae_map hF.aemeasurable (Measure.ae_ae_of_ae_compProd h2)

theorem up {p : Layer → Fld V → Prop} (hp : MeasurableSet {q : Layer × Fld V | p q.1 q.2})
    (h : ∀ᵐ S ∂μ, ∀ᵐ T ∂fib μ F hF (F S), p (F S) T) : ∀ᵐ T ∂μ, p (F T) T := by
  have : IsProbabilityMeasure (μ.map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  have hs : MeasurableSet {A | ∀ᵐ T ∂fib μ F hF A, p A T} := by
    have := (Kernel.measurable_kernel_prodMk_left (κ := fib μ F hF) hp.compl) (measurableSet_singleton 0)
    exact this
  have h1 : ∀ᵐ A ∂μ.map F, ∀ᵐ T ∂fib μ F hF A, p A T := (ae_map_iff hF.aemeasurable hs).2 h
  have h2 : ∀ᵐ q ∂(μ.map F) ⊗ₘ fib μ F hF, p q.1 q.2 := (Measure.ae_compProd_iff hp).2 h1
  rw [fib_joint] at h2
  exact ae_of_ae_map (hF.prodMk measurable_id).aemeasurable h2
end

theorem isDirichlet_of_jordan {U : Window} (hU : IsJordanWindow U) : IsDirichletDomain U := by
  obtain ⟨f, hf, _⟩ := hU.1
  exact Or.inl ⟨⟨f, hf.1⟩, hU.2⟩

/-- What a two-valued map gives for almost every layer: the cells are Dirichlet domains which carry
fresh fields with the means of the labels. -/
theorem ae_cells (hV : IsDirichletDomain V) {m a b : ℝ} {F : Fld V → Layer}
    (hF : TwoValuedMap V m a b F) [IsProbabilityMeasure (gffLaw V fun _ => m)] :
    ∀ᵐ S ∂gffLaw V (fun _ => m), ∀ i, CellIndex V (F S) i →
      IsDirichletDomain (cell V (F S) i) ∧ ((F S).label i = m - a ∨ (F S).label i = m + b) ∧
      (fib (gffLaw V fun _ => m) F hF.1 (F S)).map (restrictField (cell V (F S) i)) =
        gffLaw (cell V (F S) i) fun _ => (F S).label i := by
  have hq : Measurable fun T : Fld V => (T, F T) := measurable_id.prodMk hF.1
  have := jnt_prob (gffLaw V fun _ => m) hF.1
  have h1 := P202.ae_bounded_trace hV hF.2
  have h2 := P202.fibre_cell (P202.admissible_of_dirichlet hV) (P := jnt (gffLaw V fun _ => m) F) hF.2
  filter_upwards [ae_of_ae_map hq.aemeasurable hF.2.2.2.1, ae_of_ae_map hq.aemeasurable h1,
    ae_of_ae_map hq.aemeasurable h2] with S ha hb hc i hi
  exact ⟨P202.dirichlet_cell hV ha.2.2.1 hb hi, ha.2.2.2 i hi, hc i hi⟩

end CriticalFK.P212
