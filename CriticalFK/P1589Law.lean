import CriticalFK.P1228
import CriticalFK.P960Main
import CriticalFK.P955
import CriticalFK.P959

/-! P1589: word, fillings and raw tapes at the root with ONE eligible slot. The split is then fixed, the word is a peeling,
the fillings are independent given the word, and the tapes are fresh. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1589
open I01 S48 P657 P842

/-- The word (without the split) and the fillings. -/
def shows (w : Window) (x : FanInput) : List F14.Step × P800.Fillings := ((rootRecord w x).2.1, fillings w x)

theorem shows_measurable (w : Window) : Measurable (shows w) :=
  ((P800.rootRecord_measurable w).snd.fst).prodMk (P800.fillings_measurable w)

theorem shows_trace (w : Window) {D : S08.Filling} {J : JoinedDisk D.1 D.2} (hJ : joinedDisk D.2 = some J) {u v : Seeds}
    (h : P955.trace J w u = P955.trace J w v) : shows w (D, u) = shows w (D, v) := by
  simp only [P955.trace] at h
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp only [shows, rootRecord, hJ, callerSteps, h]
  · simp only [shows, fillings, hJ, h]

/-- The raw tapes are fresh given word and fillings (as `P955.Gap1_of`, with these readings). -/
theorem shows_fresh {k : ℕ} (hk : 2 ≤ k) {w : Window} (hw : ValidWindow k w) :
    ((fanLaw k).prod tapesLaw).map (fun v => (shows w v.1, rawTapes w v)) = ((fanLaw k).map (shows w)).prod tapesLaw := by
  have hc : CapGeometry := P804.Gap7_of
  have hE := shows_measurable w
  have hR := P955.rawTapes_measurable w
  have hj : Measurable (fun v : FanInput × Tapes => (shows w v.1, rawTapes w v)) := (hE.comp measurable_fst).prodMk hR
  have : IsProbabilityMeasure ((fanLaw k).map (shows w)) :=
    (Measure.isProbabilityMeasure_map_iff hE.aemeasurable).2 inferInstance
  symm
  refine Measure.prod_eq fun A B hA hB => ?_
  have hS : MeasurableSet {v : FanInput × Tapes | shows w v.1 ∈ A ∧ rawTapes w v ∈ B} := hj (hA.prod hB)
  have hEA : MeasurableSet (shows w ⁻¹' A) := hE hA
  rw [Measure.map_apply hj (hA.prod hB), Measure.map_apply hE hA]
  change (((P480.crit k).prod seedsLaw).prod tapesLaw) {v : FanInput × Tapes | shows w v.1 ∈ A ∧ rawTapes w v ∈ B} =
    ((P480.crit k).prod seedsLaw) (shows w ⁻¹' A) * tapesLaw B
  rw [Measure.prod_apply hS, lintegral_prod _ (measurable_measure_prodMk_left hS).aemeasurable,
    Measure.prod_apply hEA, ← lintegral_mul_const _ (measurable_measure_prodMk_left hEA)]
  apply lintegral_congr_ae
  filter_upwards [P955.crit_per k] with D hD
  have hm : Measurable (fun p : Seeds × Tapes => (((D, p.1), p.2) : FanInput × Tapes)) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have h : (seedsLaw.prod tapesLaw) {p | shows w (D, p.1) ∈ A ∧ rawTapes w ((D, p.1), p.2) ∈ B} =
      seedsLaw {u | shows w (D, u) ∈ A} * tapesLaw B := by
    have hk' : 2 ≤ D.1 := hD ▸ hk
    have hw' : ValidWindow D.1 w := hD ▸ hw
    obtain ⟨J, hJ, -⟩ := joinedDisk_spec D.2 (P481.CapSphere_of D (by omega)).1
    have h := P955.adaptive (P955.trace J w) (P955.trace_fibre w) (P955.trace_range w) P955.keyOf
      (E := fun u => shows w (D, u)) (hE.comp measurable_prodMk_left)
      (P955.keyOf_injective w hc hk' hw' hJ) (fun u v huv => by
        obtain ⟨h1, -⟩ := P955.stable w hc hk' hw' hJ u v huv
        exact ⟨h1, shows_trace w hJ h1⟩) hA hB
    simp only [P955.rawTapes_eq w hJ]
    exact h
  have hp := Measure.prod_apply (μ := seedsLaw) (ν := tapesLaw) (hm hS)
  exact hp.symm.trans h

theorem attach (μ : Measure Word) :
    ((μ.bind (P800.markedKernel id)).prod tapesLaw).map (fun p => (p.1.1, zipInputs (p.1.2, p.2))) =
      μ.bind fun q => (Measure.infinitePi fun i => fanLaw (P909.sizeAt q i)).map (Prod.mk q) := by
  have hm1 : Measurable (P800.markedKernel (id : Word → Word)) := P800.markedKernel_measurable measurable_id
  have hm2 : Measurable fun q : Word =>
      (Measure.infinitePi fun i => fanLaw (P909.sizeAt q i)).map (Prod.mk q) := measurable_of_countable _
  have hΦ : Measurable fun p : (Word × (ℕ → S08.Filling)) × Tapes => (p.1.1, zipInputs (p.1.2, p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk (zipInputs_measurable.comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  ext S hS
  have hg := measurable_measure_prodMk_left (ν := tapesLaw) (hΦ hS)
  rw [Measure.map_apply hΦ hS, Measure.prod_apply (hΦ hS),
    Measure.lintegral_bind hm1.aemeasurable hg.aemeasurable,
    Measure.bind_apply hS hm2.aemeasurable]
  refine lintegral_congr fun q => ?_
  have hq : MeasurableSet (Prod.mk q ⁻¹' S : Set (ℕ → FanInput)) := measurable_prodMk_left hS
  have hz : ((P800.childLaw q).prod tapesLaw).map zipInputs =
      Measure.infinitePi fun i => fanLaw (P909.sizeAt q i) :=
    zipInputs_law (q.1, q.2, 0, fun _ => 0)
  rw [P800.markedKernel, lintegral_map hg measurable_prodMk_left,
    Measure.map_apply measurable_prodMk_left hS,
    ← hz, Measure.map_apply zipInputs_measurable hq,
    Measure.prod_apply (zipInputs_measurable hq)]
  rfl

variable {k a : ℕ}

theorem one_valid (ha : 0 < a) (hak : a < k) : ValidWindow k (some (a, a+1)) := by
  rintro p hp; cases hp; exact ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩

theorem one_split (hak : a < k) (ha : 0 < a) : P800.canonicalSplit k 0 a = ⟨a - 1, k - a - 1⟩ := by
  simp only [P800.canonicalSplit, frameAt, S08.SlotFrame.lengths, List.length_reverse, List.length_drop,
    List.length_take, List.length_rotate, List.length_range]
  rw [Nat.mod_eq_of_lt hak, Nat.mod_eq_of_lt (by omega : 0 + k - a < k)]
  congr 1 <;> omega

/-- The numbers of the root play no role: the target is the only eligible slot. -/
theorem one_mixed (hk : 2 ≤ k) (ha : 0 < a) (hak : a < k) : P960.mixed k (some (a, a+1)) =
    P798.numbersLaw.bind (P960.cell ⟨a - 1, k - a - 1⟩) := by
  unfold P960.mixed
  refine Measure.bind_congr_right ?_
  filter_upwards [P960.good_ae hk (one_valid ha hak)] with z hz
  have h1 : P798.firstSlot k (some (a, a+1)) z = a := by
    have h2 := hz.2.1
    unfold P798.firstSlot at h2 ⊢
    split_ifs at h2 ⊢ with h
    · have := (Nat.find_spec h).2
      simp only [Option.getD_some] at this
      omega
    · exact absurd h2 (by simp)
  have h3 : P960.targetSlot k (some (a, a+1)) z = a := by
    unfold P960.targetSlot
    rw [h1]
    exact Nat.mod_eq_of_lt hak
  rw [h3]
  change P960.cell (P800.canonicalSplit k 0 a) z = _
  rw [one_split hak ha]

/-- Word and fillings. -/
theorem one_word (hk : 2 ≤ k) (ha : 0 < a) (hak : a < k) :
    (fanLaw k).map (fun x => (P800.wordOf (rootRecord (some (a, a+1)) x), fillings (some (a, a+1)) x)) =
      ((P480.stopLaw ⟨a - 1, k - a - 1⟩).map (Prod.mk ⟨a - 1, k - a - 1⟩)).bind (P800.markedKernel id) := by
  set w : Window := some (a, a+1)
  set b : S08.SideLengths := ⟨a - 1, k - a - 1⟩
  have hw := one_valid ha hak
  have hl := P960.Gap2_of P959.Gap1_of k hk w hw
  have hj := P960.joint_law P959.Gap1_of hk hw
  have ho := P800.observation_measurable w
  have hd := P800.fillings_measurable w
  have h1 := P800.transport (fanLaw k) ho hd measurable_fst measurable_fst (wt := id) measurable_id (fun _ => rfl) hl
  refine h1.trans ?_
  congr 1
  have hkm := P800.markedKernel_measurable (R := P800.Observation) (word := Prod.fst) measurable_fst
  have hm := P960.cell_measurable b
  ext A hA
  have h2 := congrArg (fun μ => μ ((fun p : P800.Observation × P800.Fillings => p.1.1) ⁻¹' A)) hj
  have hA' : MeasurableSet ((fun p : P800.Observation × P800.Fillings => p.1.1) ⁻¹' A) := measurable_fst.fst hA
  have hod : Measurable fun x => (P800.observation (some (a, a+1)) x, fillings (some (a, a+1)) x) := ho.prodMk hd
  rw [Measure.map_apply hod hA', Measure.bind_apply hA' hkm.aemeasurable] at h2
  have hob : Measurable fun x => (P800.observation w x).1 := measurable_fst.comp ho
  rw [Measure.map_apply hob hA]
  refine h2.trans ?_
  have h3 : ∀ q : P800.Observation, P800.markedKernel Prod.fst q ((fun p : P800.Observation × P800.Fillings => p.1.1) ⁻¹' A) =
      A.indicator 1 q.1 := by
    intro q
    rw [P800.markedKernel, Measure.map_apply measurable_prodMk_left hA']
    by_cases hq : q.1 ∈ A
    · rw [indicator_of_mem hq]
      convert measure_univ (μ := P800.childLaw q.1)
      · ext; simp [hq]
      · rfl
    · rw [indicator_of_notMem hq]
      convert measure_empty (μ := P800.childLaw q.1)
      ext; simp [hq]
  have hind : Measurable (fun q : P800.Observation => A.indicator (1 : Word → ℝ≥0∞) q.1) :=
    (measurable_one.indicator hA).comp measurable_fst
  rw [lintegral_congr h3, one_mixed hk ha hak, Measure.lintegral_bind hm.aemeasurable hind.aemeasurable]
  have h4 : ∀ z, ∫⁻ q, A.indicator (1 : Word → ℝ≥0∞) q.1 ∂P960.cell b z = (P480.stopLaw b).map (Prod.mk b) A := by
    intro z
    rw [P960.cell, lintegral_map hind (measurable_of_countable _),
      Measure.map_apply (measurable_of_countable _) hA, ← lintegral_indicator_one ((measurable_of_countable _) hA)]
    rfl
  rw [lintegral_congr h4, lintegral_const, measure_univ, mul_one]

/-- **The law of the first step.** -/
theorem one_law (hk : 2 ≤ k) (ha : 0 < a) (hak : a < k) :
    ((fanLaw k).prod tapesLaw).map (fun v => (P800.wordOf (rootRecord (some (a, a+1)) v.1),
      zipInputs (fillings (some (a, a+1)) v.1, rawTapes (some (a, a+1)) v))) =
      ((P480.stopLaw ⟨a - 1, k - a - 1⟩).map (Prod.mk ⟨a - 1, k - a - 1⟩)).bind fun q =>
        (Measure.infinitePi fun i => fanLaw (P909.sizeAt q i)).map (Prod.mk q) := by
  set w : Window := some (a, a+1)
  set b : S08.SideLengths := ⟨a - 1, k - a - 1⟩
  have hw := one_valid ha hak
  have hE := shows_measurable w
  have hR := P955.rawTapes_measurable w
  have hl := shows_fresh hk hw
  have hW : Measurable fun x => P800.wordOf (rootRecord w x) := measurable_fst.comp (P800.observation_measurable w)
  have hd := P800.fillings_measurable w
  have hsplit : ∀ᵐ x ∂fanLaw k, (rootRecord w x).1 = b := by
    have h1 := congrArg (fun μ => μ {p : Word × P800.Fillings | p.1.1 = b}ᶜ) (one_word hk ha hak)
    have hS : MeasurableSet {p : Word × P800.Fillings | p.1.1 = b}ᶜ :=
      ((measurable_fst.comp measurable_fst) (measurableSet_singleton b)).compl
    rw [Measure.map_apply (hW.prodMk hd) hS, Measure.bind_apply hS (measurable_of_countable _).aemeasurable,
      lintegral_map (measurable_of_countable _) (measurable_of_countable _)] at h1
    rw [ae_iff]
    refine h1.trans ?_
    rw [lintegral_eq_zero_iff (measurable_of_countable _)]
    refine .of_forall fun l => ?_
    change P800.markedKernel id (b, l) _ = 0
    rw [P800.markedKernel, Measure.map_apply measurable_prodMk_left hS]
    have he : Prod.mk (b, l) ⁻¹' {p : Word × P800.Fillings | p.1.1 = b}ᶜ = ∅ :=
      Set.eq_empty_of_forall_notMem fun f hf => hf rfl
    rw [he, measure_empty]
  let F : List F14.Step × P800.Fillings → Word × P800.Fillings := fun e => ((b, e.1), e.2)
  have hF : Measurable F := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have hae : (fun x => (P800.wordOf (rootRecord w x), fillings w x)) =ᵐ[fanLaw k] fun x => F (shows w x) := by
    filter_upwards [hsplit] with x hx
    exact Prod.ext (Prod.ext hx rfl) rfl
  have hΦ : Measurable fun p : (Word × (ℕ → S08.Filling)) × Tapes => (p.1.1, zipInputs (p.1.2, p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk (zipInputs_measurable.comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have h2 : ((fanLaw k).prod tapesLaw).map (fun v => ((P800.wordOf (rootRecord w v.1), fillings w v.1), rawTapes w v)) =
      ((fanLaw k).map fun x => (P800.wordOf (rootRecord w x), fillings w x)).prod tapesLaw := by
    have h3 : (fun v : FanInput × Tapes => ((P800.wordOf (rootRecord w v.1), fillings w v.1), rawTapes w v)) =ᵐ[(fanLaw k).prod tapesLaw]
        (Prod.map F id) ∘ fun v => (shows w v.1, rawTapes w v) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae] with v hv
      exact Prod.ext hv rfl
    have hER : Measurable fun v : FanInput × Tapes => (shows w v.1, rawTapes w v) := (hE.comp measurable_fst).prodMk hR
    rw [Measure.map_congr h3, ← Measure.map_map (hF.prodMap measurable_id) hER, hl,
      Measure.map_congr hae, ← Measure.map_prod_map _ _ hF measurable_id, Measure.map_id, Measure.map_map hF hE]
    rfl
  have hWR : Measurable fun v : FanInput × Tapes => ((P800.wordOf (rootRecord w v.1), fillings w v.1), rawTapes w v) :=
    ((hW.comp measurable_fst).prodMk (hd.comp measurable_fst)).prodMk hR
  rw [← attach, ← one_word hk ha hak, ← h2, Measure.map_map hΦ hWR]
  rfl

end CriticalFK.P1589
