import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-! P615: a measurable readout which is determined by another one on a set of full measure is a measurable function of it. -/

set_option autoImplicit false
open MeasureTheory Set
namespace CriticalFK.P615

theorem factor {Ω Z Y : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [MeasurableSpace.CountablySeparated Z]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] {μ : Measure Ω} {f : Ω → Z} {g : Ω → Y}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) {E : Set Ω} (hE : ∀ᵐ ω ∂μ, ω ∈ E)
    (hd : ∀ ω ∈ E, ∀ ω' ∈ E, f ω = f ω' → g ω = g ω') : ∃ h : Z → Y, Measurable h ∧ ∀ᵐ ω ∂μ, g ω = h (f ω) := by
  obtain ⟨i, mi, ii⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated Z
  obtain ⟨j, mj, ij⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated Y
  have ej : MeasurableEmbedding j := mj.measurableEmbedding ij
  obtain ⟨N, hN, mN, zN⟩ := exists_measurable_superset_of_null (ae_iff.1 ((hE.and hf.ae_eq_mk).and hg.ae_eq_mk))
  have hB : ∀ ω ∈ Nᶜ, (ω ∈ E ∧ f ω = hf.mk f ω) ∧ g ω = hg.mk g ω := fun ω hω => by
    by_contra hn; exact hω (hN hn)
  have mf : Measurable fun ω => i (hf.mk f ω) := mi.comp hf.measurable_mk
  have mg : ∀ n, Measurable fun ω => j (hg.mk g ω) n := fun n => (measurable_pi_apply n).comp (mj.comp hg.measurable_mk)
  have hs : ∀ n, ∃ u : Set (ℕ → Bool), MeasurableSet u ∧ ∀ ω ∈ Nᶜ, (i (f ω) ∈ u ↔ j (g ω) n = true) := by
    intro n
    have mA : MeasurableSet (Nᶜ ∩ {ω | j (hg.mk g ω) n = true}) := mN.compl.inter (mg n (measurableSet_singleton true))
    have mA' : MeasurableSet (Nᶜ ∩ {ω | j (hg.mk g ω) n = true}ᶜ) := mN.compl.inter (mg n (measurableSet_singleton true)).compl
    have hdis : Disjoint ((fun ω => i (hf.mk f ω)) '' (Nᶜ ∩ {ω | j (hg.mk g ω) n = true}))
        ((fun ω => i (hf.mk f ω)) '' (Nᶜ ∩ {ω | j (hg.mk g ω) n = true}ᶜ)) := by
      refine disjoint_left.2 ?_
      rintro _ ⟨ω, ⟨h1, h2⟩, rfl⟩ ⟨ω', ⟨h3, h4⟩, he⟩
      have e1 := hB ω h1
      have e2 := hB ω' h3
      have : f ω' = f ω := by rw [e1.1.2, e2.1.2]; exact ii he
      have e3 := hd ω' e2.1.1 ω e1.1.1 this
      rw [e1.2, e2.2] at e3
      exact h4 (show j (hg.mk g ω') n = true by rw [e3]; exact h2)
    obtain ⟨u, h1, h2, mu⟩ := (mA.analyticSet_image mf).measurablySeparable (mA'.analyticSet_image mf) hdis
    refine ⟨u, mu, fun ω hω => ?_⟩
    have e1 := hB ω hω
    rw [e1.1.2, e1.2]
    constructor
    · intro hu
      by_contra hn
      exact disjoint_left.1 h2 (mem_image_of_mem _ ⟨hω, hn⟩) hu
    · exact fun hu => h1 (mem_image_of_mem (fun ω => i (hf.mk f ω)) ⟨hω, hu⟩)
  choose u mu hu using hs
  classical
  obtain ⟨k, mk, hk⟩ := ej.exists_measurable_extend measurable_id fun _ => inferInstance
  have mh : Measurable fun z : Z => fun n => decide (i z ∈ u n) :=
    measurable_pi_iff.2 fun n => (measurable_to_bool (by
      have : (fun z : Z => decide (i z ∈ u n)) ⁻¹' {true} = i ⁻¹' u n := by ext z; simp
      rw [this]; exact mi (mu n)))
  refine ⟨fun z => k fun n => decide (i z ∈ u n), mk.comp mh, ?_⟩
  have hae : ∀ᵐ ω ∂μ, ω ∈ Nᶜ := compl_mem_ae_iff.2 zN
  filter_upwards [hae] with ω hω
  have : (fun n => decide (i (f ω) ∈ u n)) = j (g ω) := by
    funext n
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact hu n ω hω
  rw [this]
  exact (congrFun hk (g ω)).symm

end CriticalFK.P615
