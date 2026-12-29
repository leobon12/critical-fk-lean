import CriticalFK.P609Plan
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! Interfaces and null-set correction for the bead-loop reader. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P990
open ST3 (LoopCollection Occurrence occurrenceLoop)
open S44 (Duo Node bead cell duoLaw)
open P609 (Seen Sm L)

local instance : PolishSpace LoopCollection := ST3.collection_polish

/-- A reader before correction on inputs which never occur as actual beads. -/
def RawBeads : Prop := ∃ B : Side → ℕ → Duo → LoopCollection,
  (∀ s n, Measurable (B s n)) ∧
  ∀ᵐ x ∂duoLaw, ∀ s σ v, σ ≠ [] → bead s x σ = some v →
    Seen v.chart (L x.2) (B s σ.length v.duo)

/-- Evaluate a raw reader on the measurable bead coordinates; missing beads
and the root contribute the empty collection. -/
def atBead (B : Side → ℕ → Duo → LoopCollection) (s : Side)
    (σ : List ℕ) (x : Duo) : LoopCollection :=
  if σ = [] then ST3.emptyCollection else
    (P467.mb s σ x).elim ST3.emptyCollection (fun p => B s σ.length p.2)

theorem measurable_atBead {B : Side → ℕ → Duo → LoopCollection}
    (hB : ∀ s n, Measurable (B s n)) (s : Side) (σ : List ℕ) :
    Measurable (atBead B s σ) := by
  unfold atBead
  by_cases hσ : σ = []
  · simp only [hσ, ite_true]; exact measurable_const
  · simp only [hσ, ite_false]
    exact P467.meas_elim (P467.measurable_mb s σ) measurable_const
      ((hB s σ.length).comp measurable_fst.snd)

theorem seen_simple {f : SphereMap} {Γ Δ : LoopCollection}
    (h : Seen f Γ Δ) : Sm Δ := fun i => (h.choose_spec i).1

/-- The global simplicity requirement costs only a Borel null-set correction.
The dominating measure includes every side and every nonempty address, so
one correction works simultaneously for all beads and all levels. -/
theorem beads_of_raw (c2 : S41.C2) (h : RawBeads) : P609.Beads := by
  obtain ⟨B, mB, hB⟩ := h
  obtain ⟨w, mw, hw, hf⟩ := P467.exists_w
  let ν := duoLaw.withDensity (fun x => w (S41.sideLens 2 x.1))
  haveI : IsFiniteMeasure ν := isFiniteMeasure_withDensity hf.ne
  have mν : Measurable fun x : Duo => w (S41.sideLens 2 x.1) :=
    mw.comp (P467.measurable_sl.comp measurable_fst)
  have hν : ν ≪ duoLaw := withDensity_absolutelyContinuous _ _
  have hν' : duoLaw ≪ ν := withDensity_absolutelyContinuous' mν.aemeasurable
    (Eventually.of_forall fun x => (hw _).1)
  let μ : Measure LoopCollection := Measure.sum fun j : Side × List ℕ =>
    ν.map (atBead B j.1 j.2)
  have hs : ∀ᵐ Γ ∂μ, Sm Γ := by
    apply Measure.ae_sum_iff.2
    intro j
    apply P25.ae_map_of_ae (measurable_atBead mB j.1 j.2)
    apply hν.ae_le
    filter_upwards [P467.tree_ok P467.c1_holds c2, hB] with x hx hBx
    by_cases hσ : j.2 = []
    · simp only [atBead, hσ, ite_true]; exact P609.sm_empty
    · simp only [atBead, hσ, ite_false]
      rw [← P467.bead_mb hx j.1 j.2]
      cases hv : bead j.1 x j.2 with
      | none => exact P609.sm_empty
      | some v => exact seen_simple (hBx j.1 j.2 v hσ hv)
  let N := toMeasurable μ {Γ | ¬ Sm Γ}
  have mN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN : μ N = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 hs
  let clean : LoopCollection → LoopCollection := fun Γ =>
    if Γ ∈ N then ST3.emptyCollection else Γ
  have mc : Measurable clean := measurable_const.ite mN measurable_id
  have sc : ∀ Γ, Sm (clean Γ) := by
    intro Γ
    dsimp [clean]
    split_ifs with hΓ
    · exact P609.sm_empty
    · by_contra hn
      exact hΓ (subset_toMeasurable μ _ hn)
  have hc : ∀ᵐ Γ ∂μ, clean Γ = Γ := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with Γ hΓ
    exact ite_eq_right hΓ
  have he : ∀ᵐ x ∂duoLaw, ∀ j : Side × List ℕ,
      clean (atBead B j.1 j.2 x) = atBead B j.1 j.2 x := by
    apply ae_all_iff.2
    intro j
    exact hν'.ae_le (ae_of_ae_map (measurable_atBead mB j.1 j.2).aemeasurable
      ((Measure.ae_sum_iff.1 hc) j))
  refine ⟨fun s n y => clean (B s n y), fun s n => mc.comp (mB s n),
    fun s n y => sc _, ?_⟩
  filter_upwards [P467.tree_ok P467.c1_holds c2, hB, he] with x hx hBx hex
  intro s σ v hσ hv
  have e := hex (s, σ)
  have ev : P467.mb s σ x = some (P467.nd v) := by
    rw [← P467.bead_mb hx s σ, hv]; rfl
  simp only [atBead, hσ, ite_false, ev, Option.elim_some, P467.nd] at e
  rw [e]
  exact hBx s σ v hσ hv

end CriticalFK.P990
