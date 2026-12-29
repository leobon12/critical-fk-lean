import CriticalFK.P1166Plan

/-! P1244: windows of loops, and integrals of functions of the unsigned loops over them. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1244
open S10 P38 P203 P1084 P1166

theorem window_empty (p : Bool) : DiskWindow p ∅ :=
  ⟨MeasurableSet.empty, ⟨0, fun _ h => h.elim⟩, 0, ENNReal.zero_lt_top, fun R => by simp⟩

theorem window_union {p : Bool} {A B : Set S10.Wall} (hA : DiskWindow p A)
    (hB : DiskWindow p B) : DiskWindow p (A ∪ B) := by
  refine ⟨hA.measurable.union hB.measurable, ?_, ?_⟩
  · obtain ⟨n, hn⟩ := hA.bounded
    obtain ⟨m, hm⟩ := hB.bounded
    refine ⟨max n m, fun W hW => hW.elim (fun h => ?_) fun h => ?_⟩
    · exact (hn W h).trans (P1166.disk_mono (le_max_left _ _))
    · exact (hm W h).trans (P1166.disk_mono (le_max_right _ _))
  · obtain ⟨C, hC, h1⟩ := hA.moment
    obtain ⟨D, hD, h2⟩ := hB.moment
    refine ⟨4 * (C + D), ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.2 ⟨hC, hD⟩),
      fun R => ?_⟩
    have hm {E : Set S10.Wall} (hE : MeasurableSet E) :
        Measurable fun x : Fld (fieldBall R) × WallSystem => (wallCounting x.2 E) ^ 2 :=
      (((Measure.measurable_coe hE).comp measurable_wallCounting).comp measurable_snd).pow_const 2
    have hsq (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2) := by
      have h3 : a + b ≤ 2 * max a b := by
        rw [two_mul]
        exact add_le_add (le_max_left _ _) (le_max_right _ _)
      calc (a + b) ^ 2 ≤ (2 * max a b) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
        _ = 4 * (max a b) ^ 2 := by rw [mul_pow]; norm_num
        _ ≤ 4 * (a ^ 2 + b ^ 2) := by
          gcongr
          rcases le_total a b with h | h
          · rw [max_eq_right h]; exact le_add_self
          · rw [max_eq_left h]; exact le_self_add
    calc _ ≤ ∫⁻ x, 4 * ((wallCounting x.2 A) ^ 2 + (wallCounting x.2 B) ^ 2)
          ∂mixedDiskSamples p R := lintegral_mono fun x =>
            (pow_le_pow_left₀ (by positivity) (measure_union_le A B) 2).trans (hsq _ _)
      _ = 4 * (∫⁻ x, (wallCounting x.2 A) ^ 2 ∂mixedDiskSamples p R +
          ∫⁻ x, (wallCounting x.2 B) ^ 2 ∂mixedDiskSamples p R) := by
        rw [← lintegral_add_left (hm hA.measurable)]
        exact lintegral_const_mul _ ((hm hA.measurable).add (hm hB.measurable))
      _ ≤ _ := by gcongr; exacts [h1 R, h2 R]

theorem window_biUnion {p : Bool} {B : ℕ → Set S10.Wall} (hB : ∀ j, DiskWindow p (B j))
    (m : ℕ) : DiskWindow p (⋃ j ∈ Finset.range m, B j) := by
  induction m with
  | zero => simpa using window_empty p
  | succ m ih =>
    rw [Finset.range_add_one, Finset.set_biUnion_insert]
    exact window_union (hB m) ih

/-- Loops all of whose labelled walls are in one of the first windows. -/
def loopWindow (p : Bool) (B : ℕ → Set S10.Wall) (m : ℕ) : Set ST3.Loop :=
  {L | ∀ e k : Bool, labelled p e k L ∈ ⋃ j ∈ Finset.range m, B j}

/-- The labelled walls of a set of loops. -/
def labWindow (p : Bool) (C : Set ST3.Loop) : Set S10.Wall :=
  {W | W.loop ∈ C ∧ ∃ e k : Bool, W = labelled p e k W.loop}

theorem measurableSet_loopWindow {p : Bool} {B : ℕ → Set S10.Wall}
    (hB : ∀ j, DiskWindow p (B j)) (m : ℕ) : MeasurableSet (loopWindow p B m) := by
  unfold loopWindow
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun e => MeasurableSet.iInter fun k =>
    measurable_labelled p e k (window_biUnion hB m).measurable

theorem measurableSet_labWindow (p : Bool) {C : Set ST3.Loop} (hC : MeasurableSet C) :
    MeasurableSet (labWindow p C) := by
  let := P206.wall_standardBorel
  have h : MeasurableSet {W : S10.Wall | ∃ e k : Bool, W = labelled p e k W.loop} := by
    simp only [ofPred_exists]
    exact MeasurableSet.iUnion fun e => MeasurableSet.iUnion fun k =>
      measurableSet_eq_fun measurable_id
        ((measurable_labelled p e k).comp P206.measurable_wallCode.fst)
  exact (P206.measurable_wallCode.fst hC).inter h

theorem window_labWindow {p : Bool} {B : ℕ → Set S10.Wall} (hB : ∀ j, DiskWindow p (B j))
    (m : ℕ) : DiskWindow p (labWindow p (loopWindow p B m)) := by
  refine (window_biUnion hB m).mono (measurableSet_labWindow p (measurableSet_loopWindow hB m)) ?_
  rintro W ⟨h1, e, k, h2⟩
  rw [h2]
  exact h1 e k

section Integrals
variable {Ω : Type*} [MeasurableSpace Ω] {M : Measure ((Ω × WallSystem) × S10.Wall)} {p : Bool}
  {C : Set ST3.Loop} {g : ST3.LoopCollection × ST3.Loop → ℂ}

theorem labWindow_ae (hM : ∀ᵐ x ∂M, ∃ e k : Bool, x.2 = labelled p e k x.2.loop) :
    ((fun x : (Ω × WallSystem) × S10.Wall => (unmarked x.1.2, x.2.loop)) ⁻¹' (Prod.snd ⁻¹' C) :
      Set _) =ᵐ[M] Prod.snd ⁻¹' labWindow p C := by
  filter_upwards [hM] with x hx
  exact propext ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩

theorem window_integral (hM : ∀ᵐ x ∂M, ∃ e k : Bool, x.2 = labelled p e k x.2.loop)
    (hC : MeasurableSet C) (hg : Measurable g) :
    ∫ x in Prod.snd ⁻¹' labWindow p C, g (unmarked x.1.2, x.2.loop) ∂M =
      ∫ y in Prod.snd ⁻¹' C, g y ∂M.map fun x => (unmarked x.1.2, x.2.loop) := by
  rw [setIntegral_map (hC.preimage measurable_snd) hg.aestronglyMeasurable
    measurable_unsign.aemeasurable]
  exact setIntegral_congr_set (labWindow_ae hM).symm

theorem window_integral_label (hM : ∀ᵐ x ∂M, ∃ e k : Bool, x.2 = labelled p e k x.2.loop)
    (hC : MeasurableSet C) (hg : Measurable g) {T : Set S10.Wall} (hT : MeasurableSet T) :
    ∫ x in Prod.snd ⁻¹' labWindow p C,
        (if x.2 ∈ T then g (unmarked x.1.2, x.2.loop) else 0) ∂M =
      ∫ y in Prod.snd ⁻¹' C, g y ∂(M.restrict {x | x.2 ∈ T}).map
        fun x => (unmarked x.1.2, x.2.loop) := by
  have hT' : MeasurableSet {x : (Ω × WallSystem) × S10.Wall | x.2 ∈ T} := measurable_snd hT
  have hC' : MeasurableSet (Prod.snd ⁻¹' C : Set (ST3.LoopCollection × ST3.Loop)) :=
    hC.preimage measurable_snd
  rw [setIntegral_map hC' hg.aestronglyMeasurable measurable_unsign.aemeasurable,
    Measure.restrict_restrict (measurable_unsign hC')]
  have h1 : (fun x : (Ω × WallSystem) × S10.Wall =>
      if x.2 ∈ T then g (unmarked x.1.2, x.2.loop) else 0) =
      {x : (Ω × WallSystem) × S10.Wall | x.2 ∈ T}.indicator
        fun x => g (unmarked x.1.2, x.2.loop) := by
    funext x
    simp only [indicator_apply, mem_ofPred_eq]
  rw [h1, setIntegral_indicator hT']
  exact setIntegral_congr_set ((labWindow_ae hM).symm.inter (ae_eq_refl _))

end Integrals

end CriticalFK.P1244
