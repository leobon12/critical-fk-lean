import CriticalFK.P1065Defs
import CriticalFK.P208Campbell

/-! Selection of the marked wall in a window `F` of marked samples. If almost
every sample has at most one marked wall in `F`, the law of the selection is
exactly the counting measure restricted to `F`. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1207
open S10

local instance : StandardBorelSpace S10.Wall := P206.wall_standardBorel

/-- Slot `n` carries a marked wall in the window. -/
def Hit (F : Set PalmSample) (n : ℕ) : Set WallSample :=
  {x | (x.2 n).isSome ∧ (x, selectedWall x.2 n) ∈ F}

def hitSet (F : Set PalmSample) : Set WallSample := ⋃ n, Hit F n

def pick (F : Set PalmSample) (x : WallSample) : S10.Wall :=
  if h : ∃ n, x ∈ Hit F n then selectedWall x.2 (Nat.find h) else defaultWall

def mark (F : Set PalmSample) (x : WallSample) : PalmSample := (x, pick F x)

variable {F : Set PalmSample}

theorem measurable_slot (n : ℕ) :
    Measurable fun x : WallSample => ((x, selectedWall x.2 n) : PalmSample) :=
  measurable_id.prodMk ((P203.measurable_selectedWall n).comp measurable_snd)

theorem measurableSet_hit (hF : MeasurableSet F) (n : ℕ) : MeasurableSet (Hit F n) :=
  (measurable_snd (P203.measurableSet_wallSlot n)).inter (measurable_slot n hF)

theorem measurableSet_hitSet (hF : MeasurableSet F) : MeasurableSet (hitSet F) :=
  MeasurableSet.iUnion (measurableSet_hit hF)

theorem measurable_pick (hF : MeasurableSet F) : Measurable (pick F) := by
  intro A hA
  have e : pick F ⁻¹' A =
      (⋃ n, (Hit F n ∩ ⋂ m, ⋂ (_ : m < n), (Hit F m)ᶜ) ∩
        {x : WallSample | selectedWall x.2 n ∈ A}) ∪
      ((hitSet F)ᶜ ∩ {_x : WallSample | defaultWall ∈ A}) := by
    ext x
    by_cases h : ∃ n, x ∈ Hit F n
    · have hx : x ∈ hitSet F := mem_iUnion.2 h
      have hp : pick F x = selectedWall x.2 (Nat.find h) := dif_pos h
      simp only [mem_preimage, hp, mem_union, mem_iUnion, mem_inter_iff, mem_iInter,
        mem_compl_iff, hx, not_true, false_and, or_false, mem_ofPred_eq]
      refine ⟨fun hA => ⟨Nat.find h, ⟨Nat.find_spec h, fun m hm => Nat.find_min h hm⟩, hA⟩, ?_⟩
      rintro ⟨n, ⟨h1, h2⟩, h3⟩
      have : Nat.find h = n := (Nat.find_eq_iff h).2 ⟨h1, fun m hm => h2 m hm⟩
      rwa [this]
    · have hx : x ∉ hitSet F := fun hc => h (mem_iUnion.1 hc)
      have hp : pick F x = defaultWall := dif_neg h
      simp only [mem_preimage, hp, mem_union, mem_iUnion, mem_inter_iff, mem_iInter,
        mem_compl_iff, hx, not_false_eq_true, true_and, mem_ofPred_eq]
      exact ⟨Or.inr, fun hc => hc.elim (fun ⟨n, hn, _⟩ => (h ⟨n, hn.1⟩).elim) id⟩
  rw [e]
  refine (MeasurableSet.iUnion fun n => ((measurableSet_hit hF n).inter
    (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
      (measurableSet_hit hF m).compl)).inter ?_).union
    ((measurableSet_hitSet hF).compl.inter (MeasurableSet.const _))
  exact ((P203.measurable_selectedWall n).comp measurable_snd) hA

theorem mark_embedding (hF : MeasurableSet F) : MeasurableEmbedding (mark F) :=
  P204.measurableEmbedding_graph (measurable_pick hF)

theorem mem_mark (hd : ∀ x : WallSample, (x, defaultWall) ∉ F) (x : WallSample) :
    mark F x ∈ F ↔ x ∈ hitSet F := by
  by_cases h : ∃ n, x ∈ Hit F n
  · have hp : pick F x = selectedWall x.2 (Nat.find h) := dif_pos h
    simp only [mark, hp]
    exact ⟨fun _ => mem_iUnion.2 h, fun _ => (Nat.find_spec h).2⟩
  · have hp : pick F x = defaultWall := dif_neg h
    simp only [mark, hp]
    exact ⟨fun hc => (hd x hc).elim, fun hc => (h (mem_iUnion.1 hc)).elim⟩

theorem occurs_pick {x : WallSample} (hx : x ∈ hitSet F) : Occurs x.2 (pick F x) := by
  have h := mem_iUnion.1 hx
  have hp : pick F x = selectedWall x.2 (Nat.find h) := dif_pos h
  rw [hp]
  exact ⟨_, P203.occupied_selectedWall (Nat.find_spec h).1⟩

theorem pick_eq {x : WallSample} (hu : ∀ n m, x ∈ Hit F n → x ∈ Hit F m → n = m)
    {n : ℕ} (hn : x ∈ Hit F n) : pick F x = selectedWall x.2 n := by
  have h : ∃ n, x ∈ Hit F n := ⟨n, hn⟩
  have hp : pick F x = selectedWall x.2 (Nat.find h) := dif_pos h
  rw [hp, hu _ _ (Nat.find_spec h) hn]

/-- The law of the selection. -/
theorem mark_law {ρ : Measure WallSample} (hF : MeasurableSet F)
    (hu : ∀ᵐ x ∂ρ, ∀ n m, x ∈ Hit F n → x ∈ Hit F m → n = m) :
    (ρ.restrict (hitSet F)).map (mark F) = (wallCampbell ρ).restrict F := by
  ext A hA
  have hm : Measurable (mark F) := (mark_embedding hF).measurable
  let T : ℕ → Set WallSample := fun n => Hit F n ∩ {x | (x, selectedWall x.2 n) ∈ A}
  have hT : ∀ n, MeasurableSet (T n) := fun n =>
    (measurableSet_hit hF n).inter (measurable_slot n hA)
  rw [Measure.map_apply hm hA, Measure.restrict_apply (hm hA), Measure.restrict_apply hA,
    wallCampbell, Measure.sum_apply _ (hA.inter hF)]
  have h1 : ∀ n, ((ρ.restrict {x : WallSample | (x.2 n).isSome}).map
      (fun x => (x, selectedWall x.2 n))) (A ∩ F) = ρ (T n) := fun n => by
    rw [Measure.map_apply (measurable_slot n) (hA.inter hF),
      Measure.restrict_apply (measurable_slot n (hA.inter hF))]
    congr 1
    ext x
    simp only [T, Hit, mem_inter_iff, mem_preimage, mem_ofPred_eq]
    tauto
  simp only [h1]
  rw [← measure_iUnion₀ (fun n m hnm => ?_) fun n => (hT n).nullMeasurableSet]
  · refine measure_congr ?_
    filter_upwards [hu] with x hx
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.1 h.2
      refine mem_iUnion.2 ⟨n, hn, ?_⟩
      have h2 : (x, pick F x) ∈ A := h.1
      rwa [pick_eq hx hn] at h2
    · obtain ⟨n, hn, h2⟩ := mem_iUnion.1 h
      refine ⟨?_, mem_iUnion.2 ⟨n, hn⟩⟩
      show (x, pick F x) ∈ A
      rwa [pick_eq hx hn]
  · refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hu] with x hx h
    exact hnm (hx n m h.1.1 h.2.1)

/-- Integrals of arbitrary functions over recorded events. -/
theorem integral_mark {ρ : Measure WallSample} (hF : MeasurableSet F)
    (hu : ∀ᵐ x ∂ρ, ∀ n m, x ∈ Hit F n → x ∈ Hit F m → n = m)
    {E : Set PalmSample} (hE : MeasurableSet E) (f : PalmSample → ℂ) :
    ∫ x in mark F ⁻¹' E ∩ hitSet F, f (mark F x) ∂ρ = ∫ y in E ∩ F, f y ∂wallCampbell ρ := by
  have hm := mark_embedding hF
  rw [← Measure.restrict_restrict (hm.measurable hE), ← Measure.restrict_restrict hE,
    ← mark_law hF hu, hm.setIntegral_map]

theorem mass_le {ρ : Measure WallSample} [IsProbabilityMeasure ρ] (hF : MeasurableSet F)
    (hu : ∀ᵐ x ∂ρ, ∀ n m, x ∈ Hit F n → x ∈ Hit F m → n = m) : wallCampbell ρ F < ∞ := by
  rw [← Measure.restrict_apply_univ, ← mark_law hF hu]
  exact measure_lt_top _ _

end CriticalFK.P1207
