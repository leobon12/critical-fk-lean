import CriticalFK.P1491Mass
import CriticalFK.P1491Average
import CriticalFK.P1491Defs

/-! P1491, law of the disk in use, sixth part: given the disk in use, its inner exploration is a targeted exploration of this disk. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1491
open I01 S03 P579 P503 P578 P1498 H19

/-- All samples with this main disk, target and coins lie in `S`. -/
def Whole (S : Set TargetedSample) (T : S08.Filling) (t : ℕ) (c : List Bool) : Prop :=
  ∀ y' : TargetedSample, y'.main = T → y'.coins = c → y'.target = t → y' ∈ S

/-- The same for the disk `K` seen from its slot `s`. -/
def Rooted (S : Set TargetedSample) (K : S08.Filling) (s t : ℕ) (c : List Bool) : Prop :=
  ∀ E, reroot K.2 s = some E → Whole S ⟨K.1, E⟩ t c

theorem core_iff {e : PassageCase} {r : ℝ} {S : Set TargetedSample} {y : TargetedSample} :
    (∀ y', IsCore e r y y' → y' ∈ S) ↔ Rooted S (y.offspring e r) y.source y.innerTarget y.innerCoins :=
  ⟨fun h E hE y' h1 h2 h3 => h y' ⟨E, hE, h1, h2, h3⟩, fun h y' ⟨E, hE, h1, h2, h3⟩ => h E hE y' h1 h2 h3⟩

/-- Probability of `Rooted` for a disk `K`: uniform source and target, fair coins. -/
def share' (S : Set TargetedSample) (K : S08.Filling) : ℝ≥0∞ :=
  ∫⁻ s, ∫⁻ t, tape (diskLoops K.2) {c | Rooted S K s (t+1) c} ∂uniformBelow (K.1-1) ∂uniformBelow K.1

theorem inner_core (e : PassageCase) (r : ℝ) (S : Set TargetedSample) (y : TargetedSample) :
    targetedInner e r y {y₁ | ∀ y', IsCore e r y₁ y' → y' ∈ S} ≤ share' S (y.offspring e r) := by
  set K := y.offspring e r with hK
  have p1 := uniformBelow_probability K.1
  have p2 := uniformBelow_probability (K.1-1)
  have h := H19.inner_probability e r y
  unfold targetedInner at h ⊢
  dsimp only at h ⊢
  rw [← hK] at h ⊢
  set ν := S08.rawWordLaw S03.cStar S03.f S03.gTilde (F14.segmentBudget K.1) with hν
  rw [Measure.map_apply Measurable.of_discrete .of_discrete]
  have hsub : (fun w : (ℕ × ℕ) × ((Fin (diskLoops K.2) → Bool) × (Fin (F14.segmentBudget K.1) → S08.RawMove)) =>
      ({ y with source := w.1.1, innerTarget := w.1.2+1, innerCoins := List.ofFn w.2.1, tail := List.ofFn w.2.2 } : TargetedSample)) ⁻¹'
        {y₁ | ∀ y', IsCore e r y₁ y' → y' ∈ S} ⊆ {w | Rooted S K w.1.1 (w.1.2+1) (List.ofFn w.2.1)} := fun w hw => core_iff.1 hw
  refine (measure_mono hsub).trans ?_
  have hν1 : ν univ = 1 := by
    have h1 := h.measure_univ
    rw [Measure.map_apply Measurable.of_discrete .univ, preimage_univ, ← univ_prod_univ, Measure.prod_prod, ← univ_prod_univ (α := Fin _ → Bool),
      Measure.prod_prod, measure_univ, measure_univ, one_mul, one_mul] at h1
    exact h1
  have hνp : IsProbabilityMeasure ν := ⟨hν1⟩
  rw [Measure.prod_apply .of_discrete, lintegral_prod _ (Measurable.of_discrete).aemeasurable]
  refine lintegral_mono fun s => lintegral_mono fun t => ?_
  have e1 : (Prod.mk (s,t) ⁻¹' {w : (ℕ × ℕ) × ((Fin (diskLoops K.2) → Bool) × (Fin (F14.segmentBudget K.1) → S08.RawMove)) |
      Rooted S K w.1.1 (w.1.2+1) (List.ofFn w.2.1)}) = {c : Fin (diskLoops K.2) → Bool | Rooted S K s (t+1) (List.ofFn c)} ×ˢ univ := by
    ext w; simp
  rw [e1, Measure.prod_prod, hν1, mul_one, tape, Measure.map_apply Measurable.of_discrete .of_discrete]
  exact le_rfl

/-- The critical disk seen from another slot. -/
theorem reroot_upper {p i : ℕ} (F G : Disk p → ℝ≥0∞) (h : ∀ D E, IsReroot D E i → F D ≤ G E) :
    ∫⁻ D, F D ∂criticalDisk p ≤ ∫⁻ E, G E ∂criticalDisk p := by
  choose π hπ using fun D : Disk p => isReroot_exists D i
  have hinj : Function.Injective π := fun D D' hh => reroot_source_unique (hπ D) (hh ▸ hπ D')
  rw [lintegral_countable', lintegral_countable']
  refine le_trans (ENNReal.tsum_le_tsum fun D => ?_) (ENNReal.tsum_comp_le_tsum_of_injective hinj fun E => G E * criticalDisk p {E})
  have hs := P503.reroot_stats (hπ D)
  have hm : criticalDisk p {π D} = criticalDisk p {D} := by
    simp only [criticalDisk, P71.boltzmann_atom, diskWeight, hs.1, hs.2.1]
  rw [hm]
  exact mul_le_mul_left (h _ _ (hπ D)) _

/-- `Whole` for the targeted law. -/
theorem whole_inner (e : PassageCase) (δ : TargetedDesign) (r : ℝ) (S : Set TargetedSample) (T : S08.Filling) :
    ∫⁻ t, tape (diskLoops T.2) {c | Whole S T (t+1) c} ∂uniformBelow (T.1-1) ≤ H19.inner e δ r T S := by
  have p2 := uniformBelow_probability (T.1-1)
  unfold H19.inner exploreMain
  rw [Measure.bind_apply .of_discrete (Measurable.of_discrete).aemeasurable, lintegral_map .of_discrete .of_discrete]
  have h1 : ∀ w : (Fin (diskLoops T.2) → Bool) × ℕ, ({w | Whole S T (w.2+1) (List.ofFn w.1)} : Set _).indicator (fun _ => (1:ℝ≥0∞)) w ≤
      targetedInner e r ⟨T, List.ofFn w.1, w.2+1, ⌊(δ.time : ℝ)*r⌋₊, 0, 0, [], []⟩ S := by
    intro w
    by_cases hw : Whole S T (w.2+1) (List.ofFn w.1)
    · refine (indicator_le_self' (fun _ _ => zero_le) w).trans ?_
      have h2 := H19.inner_probability e r ⟨T, List.ofFn w.1, w.2+1, ⌊(δ.time : ℝ)*r⌋₊, 0, 0, [], []⟩
      rw [show (1:ℝ≥0∞) = _ from h2.measure_univ.symm]
      unfold targetedInner
      rw [Measure.map_apply Measurable.of_discrete .univ, Measure.map_apply Measurable.of_discrete .of_discrete]
      exact measure_mono fun u _ => hw _ rfl rfl rfl
    · refine (le_of_eq (indicator_of_notMem ?_ _)).trans zero_le
      exact hw
  refine le_trans (le_of_eq ?_) (lintegral_mono h1)
  rw [lintegral_indicator .of_discrete, lintegral_const, Measure.restrict_apply .univ, univ_inter, one_mul, Measure.prod_apply_symm .of_discrete]
  refine lintegral_congr fun t => ?_
  rw [tape, Measure.map_apply Measurable.of_discrete .of_discrete]
  rfl

/-- **The inner exploration of a critical disk is a targeted exploration.** -/
theorem share_le (e : PassageCase) (δ : TargetedDesign) (r : ℝ) (S : Set TargetedSample) (k : ℕ) :
    ∫⁻ D, share' S ⟨k,D⟩ ∂criticalDisk k ≤ ∫⁻ D, H19.inner e δ r ⟨k,D⟩ S ∂criticalDisk k := by
  have p0 := uniformBelow_probability k
  have p1 := uniformBelow_probability (k-1)
  have p2 : IsProbabilityMeasure (criticalDisk k) := P397.disk_probability k
  unfold share'
  dsimp only
  rw [lintegral_lintegral_swap (Measurable.of_discrete).aemeasurable]
  calc _ ≤ ∫⁻ _s, ∫⁻ D, H19.inner e δ r ⟨k,D⟩ S ∂criticalDisk k ∂uniformBelow k := by
        refine lintegral_mono fun s => ?_
        refine (reroot_upper (i := s) _ (fun E => ∫⁻ t, tape (diskLoops E) {c | Whole S ⟨k,E⟩ (t+1) c} ∂uniformBelow (k-1)) fun D E hE => ?_).trans
          (lintegral_mono fun E => whole_inner e δ r S ⟨k,E⟩)
        refine lintegral_mono fun t => ?_
        rw [(P503.reroot_stats hE).2.1]
        exact measure_mono fun c hc => hc E (P578.reroot_of_is hE)
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

end CriticalFK.P1491
