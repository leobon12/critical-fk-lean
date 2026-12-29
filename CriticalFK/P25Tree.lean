import CriticalFK.P25Split
import CriticalFK.P25Meas
import IGBlueprint.Lib.N6_4Product

/-! P25, existence: the random tree of cells; every node has its own independent curve. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open QuantumZipper (zeroGFFTestCov)
open scoped ENNReal Classical
namespace CriticalFK.P25

/-- Nodes: the last step comes first. -/
abbrev Nd := List Ix
abbrev Om := Nd → Curve

/-- The data of a tree: a splitting for every node, and the values of the root. -/
structure Tr where
  S : Nd → Spl
  x0 : ℝ × ℝ

/-- Resampling of one coordinate of an infinite product. -/
theorem resample_gen {ι X : Type} [MeasurableSpace X] [d : DecidableEq ι] (μ : ι → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] (i₀ : ι) {g : (ι → X) → ℂ}
    (hg : Integrable g (Measure.infinitePi μ))
    (h0 : ∀ ω, ∫ c, g (Function.update ω i₀ c) ∂μ i₀ = 0) : ∫ ω, g ω ∂Measure.infinitePi μ = 0 := by
  obtain rfl : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have e := IGBlueprint.Lib.N6_4.infinitePi_eq_map_update μ μ i₀ fun _ _ => rfl
  have hm := IGBlueprint.Lib.N6_4.measurable_updateMap (X := X) i₀
  set Q := Measure.infinitePi μ with hQ
  have hP : IsProbabilityMeasure Q := by rw [hQ]; infer_instance
  clear_value Q
  have hg' := hg
  rw [e] at hg'
  have hi : Integrable (fun p : X × (ι → X) => g (Function.update p.2 i₀ p.1)) ((μ i₀).prod Q) :=
    (integrable_map_measure hg'.aestronglyMeasurable hm.aemeasurable).1 hg'
  rw [e, integral_map hm.aemeasurable hg'.aestronglyMeasurable, integral_prod_symm _ hi]
  exact integral_eq_zero_of_ae (ae_of_all _ h0)

namespace Tr
variable (T : Tr)

/-- The two boundary values of a node. -/
def vl : Nd → ℝ × ℝ
  | [] => T.x0
  | i :: ν => (T.S ν).lr i

/-- The chart of a node. -/
def ch : Nd → Om → SphereMap
  | [], _ => id
  | i :: ν, ω => ch ν ω ∘ (T.S ν).kid i (ω ν)

/-- The node exists. -/
def ex : Nd → Set Om
  | [] => univ
  | i :: ν => {ω | ω ∈ ex ν ∧ ω ν ∈ (T.S ν).ok i}

/-- All splittings have the properties. -/
def Ok (B : ℝ) : Prop := ∀ ν, (T.S ν).Ok (T.vl ν) B

def P : Measure Om := Measure.infinitePi fun ν => (T.S ν).law

variable {T} {B : ℝ}

theorem Ok.prob (h : T.Ok B) : IsProbabilityMeasure T.P := by
  have := fun ν => (h ν).prob
  unfold P; infer_instance

theorem Ok.gd (h : T.Ok B) (ν : Nd) (ω : Om) : Gd (T.ch ν ω) := by
  induction ν with
  | nil => exact gd_id
  | cons i ν ih => exact ih.comp ((h ν).gd i _)

theorem Ok.mch (h : T.Ok B) (ν : Nd) (z : ℂ) (hz : z ∈ H) :
    Measurable fun ω => T.ch ν ω (pt z) := by
  induction ν generalizing z with
  | nil => exact measurable_const
  | cons i ν ih =>
    have h1 := meas_joint (fun ω => h.gd ν ω) (fun z hz => ih z hz)
    have h2 : Measurable fun ω : Om => localCoord ((T.S ν).kid i (ω ν)) z :=
      Lib.N34_4.OfChordMeas.measurable_value.comp (((h ν).mkid i z).comp (measurable_pi_apply ν))
    have h3 : Measurable fun ω : Om => (⟨localCoord ((T.S ν).kid i (ω ν)) z,
        (((h ν).gd i (ω ν)).coe hz).1⟩ : H) := h2.subtype_mk
    have h4 := (OnePoint.continuous_coe (X := ℂ)).measurable.comp
      (h1.comp (measurable_id.prodMk h3))
    have e : (fun ω => T.ch (i :: ν) ω (pt z)) = fun ω => ((localCoord (T.ch ν ω)
        (localCoord ((T.S ν).kid i (ω ν)) z) : ℂ) : OnePoint ℂ) := by
      funext ω
      show T.ch ν ω ((T.S ν).kid i (ω ν) (pt z)) = _
      rw [(((h ν).gd i (ω ν)).coe hz).2, ((h.gd ν ω).coe (((h ν).gd i (ω ν)).coe hz).1).2]
      rfl
    rw [e]; exact h4

theorem Ok.mex (h : T.Ok B) (ν : Nd) : MeasurableSet (T.ex ν) := by
  induction ν with
  | nil => exact MeasurableSet.univ
  | cons i ν ih => exact ih.inter ((measurable_pi_apply ν) ((h ν).mok i))

/-- All proper ancestors of the node are in the set. -/
def tl (A : Set Nd) : Nd → Prop
  | [] => True
  | _ :: ν => tl A ν ∧ ν ∈ A

theorem tl_mono {A A' : Set Nd} (h : A ⊆ A') : ∀ {ν}, tl A ν → tl A' ν
  | [], _ => trivial
  | _ :: _, hν => ⟨tl_mono h hν.1, h hν.2⟩

/-- A node does not depend on the curves of other nodes than its ancestors. -/
theorem upd {A : Set Nd} {μ : Nd} (hμ : μ ∉ A) (ω : Om) (c : Curve) : ∀ {ν}, tl A ν →
    T.ch ν (Function.update ω μ c) = T.ch ν ω ∧
      (Function.update ω μ c ∈ T.ex ν ↔ ω ∈ T.ex ν)
  | [], _ => ⟨rfl, Iff.rfl⟩
  | i :: ν, hν => by
    obtain ⟨h1, h2⟩ := upd hμ ω c hν.1
    have h3 : Function.update ω μ c ν = ω ν :=
      Function.update_of_ne (fun h : ν = μ => hμ (h ▸ hν.2)) _ _
    refine ⟨?_, ?_⟩
    · show T.ch ν (Function.update ω μ c) ∘ (T.S ν).kid i (Function.update ω μ c ν) = _
      rw [h1, h3]; rfl
    · show (Function.update ω μ c ∈ T.ex ν ∧ Function.update ω μ c ν ∈ (T.S ν).ok i) ↔ _
      rw [h2, h3]; rfl

/-- **Resampling** of one coordinate. -/
theorem Ok.resample (h : T.Ok B) (μ : Nd) {g : Om → ℂ} (hg : Integrable g T.P)
    (h0 : ∀ ω, ∫ c, g (Function.update ω μ c) ∂(T.S μ).law = 0) : ∫ ω, g ω ∂T.P = 0 := by
  have := fun ν => (h ν).prob
  exact resample_gen (fun ν => (T.S ν).law) μ hg h0

end Tr
end CriticalFK.P25
