import CriticalFK.P1855Ball
import CriticalFK.P1853Seen
import CriticalFK.P1758Moved
import CriticalFK.P1827Good

/-! P1855: the directions of the loops are fair under the painted kernel (`painted_fair`): the coupling which is a limit of disks and the preliminary
law have the walls of the field, the companion kernel is the preliminary law given its loops, and the paint moves levels only. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1855.Fair
open S10 P38 P203 P1243 I01

/-! ### The same system -/
section Same
variable {p : Bool} {S T : WallSystem} (h : SameSystem S T) (A B : Set ST3.Loop)
include h

theorem same_loops : loopsIn A S = loopsIn A T := by
  ext L
  refine and_congr_right fun hL => ⟨fun ⟨W, h1, h2⟩ => ?_, fun ⟨W, h1, h2⟩ => ?_⟩
  · obtain ⟨V, hV, e⟩ := h.1 W h1; exact ⟨V, hV, e.1.symm.trans h2⟩
  · obtain ⟨V, hV, e⟩ := h.2 W h1; exact ⟨V, hV, e.1.trans h2⟩

theorem same_obeys : Obeys A B S ↔ Obeys A B T := by
  constructor
  · intro ho W hW
    obtain ⟨V, hV, e⟩ := h.2 W hW
    have h1 := ho V hV
    unfold Up at h1 ⊢
    rwa [e.1, e.2.1] at h1
  · intro ho W hW
    obtain ⟨V, hV, e⟩ := h.1 W hW
    have h1 := ho V hV
    unfold Up at h1 ⊢
    rwa [← e.1, ← e.2.1] at h1

theorem same_unmarked (hS : ValidSystem p S) (hT : ValidSystem p T) : unmarked S = unmarked T := by
  refine unmarked_eq_of_enumerates fun L => ?_
  rw [← valid_enumerates_unmarked hS L, multiplicity_eq hT, multiplicity_eq hS]
  congr 1
  refine ite_congr (propext ⟨fun ⟨W, h1, h2⟩ => ?_, fun ⟨W, h1, h2⟩ => ?_⟩) (fun _ => rfl) fun _ => rfl
  · obtain ⟨V, hV, e⟩ := h.2 W h1; exact ⟨V, hV, e.1.trans h2⟩
  · obtain ⟨V, hV, e⟩ := h.1 W h1; exact ⟨V, hV, e.1.symm.trans h2⟩
end Same

/-- k loops in A ∪ B; and they have the directions A, B. -/
def E0 (A B : Set ST3.Loop) (k : ℕ) : Set WallSystem := {S | (hits (A ∪ B) S).encard = k}
def E1 (A B : Set ST3.Loop) (k : ℕ) : Set WallSystem := {S | (hits (A ∪ B) S).encard = k ∧ Obeys A B S}

theorem up_measurable : MeasurableSet {W : S10.Wall | Up W} := by
  let := P12.loop_secondCountable
  have hm : Measurable fun W : S10.Wall => (W.loop, W.leftPoint, pole) :=
    P206.measurable_wallCode.fst.prodMk (P206.measurable_wallCode.snd.fst.prodMk measurable_const)
  exact hm P205.isOpen_component.measurableSet

variable {A B : Set ST3.Loop}

theorem obeys_measurable (hA : MeasurableSet A) (hB : MeasurableSet B) : MeasurableSet {S | Obeys A B S} := by
  have e : {S | Obeys A B S} = ⋂ n, {S : WallSystem | (S n).isSome → selectedWall S n ∈ {W | (W.loop ∈ A → Up W) ∧ (W.loop ∈ B → ¬Up W)}} := by
    ext S
    simp only [mem_iInter]
    constructor
    · intro h n hn
      obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 hn
      have : selectedWall S n = W := by simp [selectedWall, hW]
      rw [this]; exact h W ⟨n, hW⟩
    · rintro h W ⟨n, hW⟩
      have h1 := h n (by rw [hW]; rfl)
      have : selectedWall S n = W := by simp [selectedWall, hW]
      rwa [this] at h1
  rw [e]
  have hl : Measurable fun W : S10.Wall => W.loop := P206.measurable_wallCode.fst
  have m : MeasurableSet {W : S10.Wall | (W.loop ∈ A → Up W) ∧ (W.loop ∈ B → ¬Up W)} :=
    ((hl hA).imp up_measurable).inter ((hl hB).imp up_measurable.compl)
  exact MeasurableSet.iInter fun n => (measurableSet_wallSlot n).imp (measurable_selectedWall n m)

theorem E0_measurable (hA : MeasurableSet A) (hB : MeasurableSet B) (k : ℕ) : MeasurableSet (E0 A B k) := encard_measurable (hA.union hB) k
theorem E1_measurable (hA : MeasurableSet A) (hB : MeasurableSet B) (k : ℕ) : MeasurableSet (E1 A B k) :=
  (E0_measurable hA hB k).inter (obeys_measurable hA hB)

/-! ### From one coupling to the other -/

theorem coupled_same (H : P1761.WallInputs) {Q : Measure WallSample} (hQ : PreliminaryCoupling false Q) {C : Set ST3.LoopCollection} (hC : MeasurableSet C)
    {E : Set WallSystem} (hE : MeasurableSet E) (hs : ∀ S T, ValidSystem false S → ValidSystem false T → SameSystem S T → (S ∈ E ↔ T ∈ E)) :
    Q {x | unmarked x.2 ∈ C ∧ x.2 ∈ E} = auxiliaryLaw {J | unmarked (walls false J) ∈ C ∧ walls false J ∈ E} := by
  have mw : Measurable (walls false) := (H.six.2.1 false).1.1
  have m : MeasurableSet {J | unmarked (walls false J) ∈ C ∧ walls false J ∈ E} := ((measurable_unmarked.comp mw) hC).inter (mw hE)
  rw [← hQ.2.1, Measure.map_apply measurable_fst m]
  refine measure_congr ((P1827.coupled_good H hQ).mono fun w hw => propext ?_)
  have hv := hw.nice.valid false
  exact and_congr (by rw [same_unmarked hw.same hw.valid hv]) (hs _ _ hw.valid hv hw.same)

theorem E0_same (A B : Set ST3.Loop) (k : ℕ) {S T : WallSystem} (hS : ValidSystem false S) (hT : ValidSystem false T) (h : SameSystem S T) :
    S ∈ E0 A B k ↔ T ∈ E0 A B k := by
  change (hits _ S).encard = k ↔ (hits _ T).encard = k
  rw [hits_encard hS, hits_encard hT, same_loops h]

theorem prelim_fair (H : P1761.WallInputs) (M : P1758.MapInputs) {n : ℕ} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B)
    (wA : Within n A) (wB : Within n B) {C : Set ST3.LoopCollection} (hC : MeasurableSet C) (k : ℕ) :
    preliminaryLaw false {x | unmarked x.2 ∈ C ∧ x.2 ∈ E1 A B k} = (1 / 2 : ℝ≥0∞) ^ k * preliminaryLaw false {x | unmarked x.2 ∈ C ∧ x.2 ∈ E0 A B k} := by
  obtain ⟨Q, hg, hl, hQ⟩ := P1758.exists_coupling H M
  have hF := H.signs
  have hd := P1240.diskSignFactorization hF H.two
  have h := all_fair hF hd hg hl hA hB hAB wA wB hC k
  have hP := (H.six.1 false).1
  have s1 : ∀ S T, ValidSystem false S → ValidSystem false T → SameSystem S T → (S ∈ E1 A B k ↔ T ∈ E1 A B k) := fun S T a b c =>
    and_congr (E0_same A B k a b c) (same_obeys c A B)
  rw [coupled_same H hP hC (E1_measurable hA hB k) s1, coupled_same H hP hC (E0_measurable hA hB k) fun S T => E0_same A B k,
    ← coupled_same H hQ hC (E1_measurable hA hB k) s1, ← coupled_same H hQ hC (E0_measurable hA hB k) fun S T => E0_same A B k]
  exact h

/-! ### The companion kernel -/

theorem companion_fair (H : P1761.WallInputs) (M : P1758.MapInputs) {n : ℕ} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B)
    (wA : Within n A) (wB : Within n B) (k : ℕ) :
    ∀ᵐ t ∂P705.baseLaw, fieldCompanionKernel t {w | w.2 ∈ E1 A B k} = (1 / 2 : ℝ≥0∞) ^ k * fieldCompanionKernel t {w | w.2 ∈ E0 A B k} := by
  have hf := P513.FieldCompanionExtension_of H.cle H.six.1
  have : IsMarkovKernel fieldCompanionKernel := hf.1
  have : IsProbabilityMeasure (preliminaryLaw false) := (H.six.1 false).1.1
  have hs := hf.2
  change P705.baseLaw ⊗ₘ fieldCompanionKernel = _ at hs
  have iB : IsProbabilityMeasure P705.baseLaw := by unfold P705.baseLaw; infer_instance
  have m1 : MeasurableSet {w : WallSample | w.2 ∈ E1 A B k} := measurable_snd (E1_measurable hA hB k)
  have m0 : MeasurableSet {w : WallSample | w.2 ∈ E0 A B k} := measurable_snd (E0_measurable hA hB k)
  have mz : Measurable fun z : ST2.State × WallSample => ((z.1, unmarked z.2.2), z.2) :=
    (measurable_fst.prodMk (measurable_unmarked.comp measurable_snd.snd)).prodMk measurable_snd
  have ht : (1 / 2 : ℝ≥0∞) ^ k ≠ ⊤ := ENNReal.pow_ne_top (by simp)
  have calcE : ∀ {E : Set WallSample} (_ : MeasurableSet E) {a : Set ST2.State} {C : Set ST3.LoopCollection}, MeasurableSet a → MeasurableSet C →
      ∫⁻ t in a ×ˢ C, fieldCompanionKernel t E ∂P705.baseLaw = (ST2.Pcrit : Measure ST2.State) a * preliminaryLaw false {w | unmarked w.2 ∈ C ∧ w ∈ E} :=
    fun {E} hE {a C} ha hC => by
      rw [← Measure.compProd_apply_prod (ha.prod hC) hE, hs, Measure.map_apply mz ((ha.prod hC).prod hE), ← Measure.prod_prod]
      refine congrArg _ (ext fun z => ?_)
      simp only [mem_preimage, mem_prod, mem_ofPred_eq]
      tauto
  let f : ST2.State × ST3.LoopCollection → ℝ≥0∞ := fun t => fieldCompanionKernel t {w | w.2 ∈ E1 A B k}
  let g : ST2.State × ST3.LoopCollection → ℝ≥0∞ := fun t => (1 / 2 : ℝ≥0∞) ^ k * fieldCompanionKernel t {w | w.2 ∈ E0 A B k}
  have mf : Measurable f := Kernel.measurable_coe _ m1
  have mg : Measurable g := (Kernel.measurable_coe _ m0).const_mul _
  have ff : IsFiniteMeasure (P705.baseLaw.withDensity f) := isFiniteMeasure_withDensity (((lintegral_mono fun t => prob_le_one).trans_lt (by simp)).ne)
  have key : P705.baseLaw.withDensity f = P705.baseLaw.withDensity g := by
    refine Measure.ext_prod fun {a C} ha hC => ?_
    rw [withDensity_apply _ (ha.prod hC), withDensity_apply _ (ha.prod hC), calcE m1 ha hC, lintegral_const_mul _ (Kernel.measurable_coe _ m0), calcE m0 ha hC]
    have h := prelim_fair H M hA hB hAB wA wB hC k
    change (ST2.Pcrit : Measure ST2.State) a * preliminaryLaw false {x | unmarked x.2 ∈ C ∧ x.2 ∈ E1 A B k} = _
    rw [h]
    change _ = _ * (_ * preliminaryLaw false {x | unmarked x.2 ∈ C ∧ x.2 ∈ E0 A B k})
    ring
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite mf mg fun D hD _ => ?_
  rw [← withDensity_apply _ hD, ← withDensity_apply _ hD, key]

/-! ### The paint -/

theorem flip_slot (w : WallSample) (n : ℕ) : (flipSample w).2 n = (w.2 n).map P1827.flipWall := by
  unfold flipSample
  dsimp only
  cases h : w.2 n with
  | none => simp
  | some W => simp [selectedWall, h, P1827.flipWall]

theorem flip_E0 (k : ℕ) (w : WallSample) : (flipSample w).2 ∈ E0 A B k ↔ w.2 ∈ E0 A B k := by
  have : hits (A ∪ B) (flipSample w).2 = hits (A ∪ B) w.2 := by
    ext n
    rw [mem_hits, mem_hits, flip_slot]
    cases w.2 n <;> simp [P1827.flipWall]
  change (hits _ _).encard = _ ↔ _
  rw [this]; rfl

theorem flip_obeys (w : WallSample) : Obeys A B (flipSample w).2 ↔ Obeys A B w.2 := by
  constructor
  · rintro h W ⟨n, hn⟩
    exact h (P1827.flipWall W) ⟨n, by rw [flip_slot, hn]; rfl⟩
  · rintro h W ⟨n, hn⟩
    rw [flip_slot] at hn
    obtain ⟨V, hV, rfl⟩ := Option.map_eq_some_iff.1 hn
    exact h V ⟨n, hV⟩

theorem painted_pair (H : P1761.WallInputs) (M : P1758.MapInputs) {n : ℕ} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B)
    (wA : Within n A) (wB : Within n B) (k : ℕ) :
    ∀ᵐ s ∂S09.sphereMarkedLaw, P705.paintedKernel .marks s {w | w.2 ∈ E1 A B k} = (1 / 2 : ℝ≥0∞) ^ k * P705.paintedKernel .marks s {w | w.2 ∈ E0 A B k} := by
  have hf := P513.FieldCompanionExtension_of H.cle H.six.1
  have : IsMarkovKernel fieldCompanionKernel := hf.1
  filter_upwards [P1827.gauge_ae H.cle .marks (companion_fair H M hA hB hAB wA wB k)] with s hs
  have hp : Measurable (paintSample (gaugeMap .marks s.1) s) :=
    (P589.Colours.paintSample_measurable .marks).comp (f := fun w : WallSample => (s, w)) measurable_prodMk_left
  have m1 : MeasurableSet {w : WallSample | w.2 ∈ E1 A B k} := measurable_snd (E1_measurable hA hB k)
  have m0 : MeasurableSet {w : WallSample | w.2 ∈ E0 A B k} := measurable_snd (E0_measurable hA hB k)
  rw [P705.paintedKernel_apply, Measure.map_apply hp m1, Measure.map_apply hp m0]
  have e0 : paintSample (gaugeMap .marks s.1) s ⁻¹' {w | w.2 ∈ E0 A B k} = {w | w.2 ∈ E0 A B k} := by
    ext w
    simp only [mem_preimage, mem_ofPred_eq, paintSample]
    split_ifs
    exacts [Iff.rfl, flip_E0 k w]
  have e1 : paintSample (gaugeMap .marks s.1) s ⁻¹' {w | w.2 ∈ E1 A B k} = {w | w.2 ∈ E1 A B k} := by
    ext w
    simp only [mem_preimage, mem_ofPred_eq, paintSample]
    split_ifs
    exacts [Iff.rfl, and_congr (flip_E0 k w) (flip_obeys w)]
  rw [e0, e1]; exact hs

end CriticalFK.P1855.Fair
