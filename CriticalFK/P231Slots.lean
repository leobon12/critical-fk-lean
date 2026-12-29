import CriticalFK.P231Mean
import CriticalFK.P231Inputs
import CriticalFK.P231Intrinsic
import CriticalFK.P220Experiments
import CriticalFK.P220Conditional
import CriticalFK.P208Traces
import CriticalFK.P205Integer
import CriticalFK.P214Measurable
import IGBlueprint.Lib.N43_3FinMirFld
import IGBlueprint.Lib.N30_2FinA2Law

/-! P231, part (2): what holds almost surely for the slots of the comparison experiment.
The scalar field of a slot is a real lift read in the chart; the reading exists (also across
infinity) since the default value of the choice has probability zero; its boundary mean is
the recorded one; the boundary measure is the intrinsic one. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory IGBlueprint IGBlueprint.Lib
open scoped ENNReal NNReal Classical
namespace CriticalFK.P231
open S11 S10

variable {d : DepthReader} {K : Set ℂ} {U : Window} {p q : Sph} {P : Measure ComparisonBase}

theorem measurable_scalar : Measurable ComparisonBase.scalar := by
  have h : Measurable fun b : ComparisonBase => (b.scalar, b.liouville, b.roots, b.quantum) :=
    comap_measurable _
  exact h.fst

theorem ae_array (hP : ComparisonLaw d K U p q P) {S : Set ExtensionArray} (hS : MeasurableSet S)
    (h : ∀ κ : Kernel (LocalAuxiliaryField U) ExtensionArray, ConditionalMarginals U κ →
      ∀ᵐ x ∂auxiliaryLaw.map (localField U), ∀ᵐ a ∂κ x, a ∉ S) : ∀ᵐ b ∂P, b.scalar ∉ S := by
  obtain ⟨κ, hκ, hm⟩ := hP.2.2.1
  have h1 : P.map ComparisonBase.scalar S = 0 := by
    rw [hm]
    exact bind_null κ.measurable hS ((h κ hκ).mono fun x hx =>
      measure_eq_zero_iff_ae_notMem.2 hx)
  exact ae_of_ae_map measurable_scalar.aemeasurable (measure_eq_zero_iff_ae_notMem.1 h1)

/-- Every scalar copy has the null sets of the auxiliary field. -/
theorem ae_scalar (hP : ComparisonLaw d K U p q P) {R : AuxiliaryField → Prop}
    (hR : ∀ᵐ J ∂auxiliaryLaw, R J) : ∀ᵐ b ∂P, ∀ s, R (b.scalar s) := by
  let N := toMeasurable auxiliaryLaw {J | ¬ R J}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have h0 : ∀ᵐ J ∂auxiliaryLaw, J ∉ N := by
    refine measure_eq_zero_iff_ae_notMem.1 ?_
    rw [measure_toMeasurable]; exact ae_iff.1 hR
  have hS : MeasurableSet {a : ExtensionArray | ∃ s, a s ∈ N} := by
    simp only [ofPred_exists]
    exact MeasurableSet.iUnion fun s => measurable_pi_apply s hN
  refine (ae_array hP hS fun κ hκ => ?_).mono fun b hb s => ?_
  · filter_upwards [P220.ae_conditional_copies U κ hκ _ h0] with x hx
    exact hx.mono fun a ha hs => hs.elim fun s hs => ha s hs
  · by_contra hn
    exact hb ⟨s, subset_toMeasurable _ _ hn⟩

/-- All scalar copies agree in the common window. -/
theorem ae_common (hP : ComparisonLaw d K U p q P) :
    ∀ᵐ b ∂P, ∀ s r, localField U (b.scalar s) = localField U (b.scalar r) := by
  let := P220.localAuxiliary_standardBorel U
  have hS : MeasurableSet {a : ExtensionArray | ∀ s r, localField U (a s) = localField U (a r)}ᶜ := by
    refine MeasurableSet.compl ?_
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun r => measurableSet_eq_fun
      ((P200.Aux.measurable_part U).comp (measurable_pi_apply s))
      ((P200.Aux.measurable_part U).comp (measurable_pi_apply r))
  refine (ae_array hP hS fun κ hκ => ?_).mono fun b hb => not_not.1 hb
  filter_upwards [P220.conditional_localField U κ hκ] with x hx
  exact hx.mono fun a ha => not_not.2 fun s r => (ha s).trans (ha r).symm

/-- Two real lifts of fields which agree in `U` differ in `U` by whole periods. -/
theorem lifts_on {D : Window} (hD : D ≤ U) {J J' : AuxiliaryField}
    (e : localField U J = localField U J') {h h' : PlaneField} (hh : IsRealLift J h)
    (hh' : IsRealLift J' h') :
    ∃ k : ℤ, restrictField D h' = shift (restrictField D h) (k * commonPeriod) := by
  have e1 : ∀ {J : AuxiliaryField} {h : PlaneField}, IsRealLift J h →
      localField U J = reduceField commonPeriod (restrictField U h) := fun {J h} hh => by
    show J.part U = _
    rw [← hh]; exact N43_3Fin.Mir.part_red commonPeriod_pos h U
  rw [e1 hh, e1 hh'] at e
  obtain ⟨k, hk⟩ := N21_2.reduce_eq_iff_window.1 e
  refine ⟨k, ?_⟩
  rw [← MoT.S03S2.rest_rest hD le_top h', hk, N21_2.restrict_shift hD,
    MoT.S03S2.rest_rest hD le_top h]

/-- The field of a present slot is a restricted real lift. -/
theorem slot_lift {b : ComparisonBase} {s n : ℕ}
    (hw : ∀ p W, Occurs (walls p (b.scalar s)) W → LiftAtWall (b.scalar s) W (liftAtWall (b.scalar s) W))
    (hp : Present d b s n) : ∃ h : PlaneField, IsRealLift (b.scalar s) h ∧
      (slotCaller d b s n).node.field = restrictField (slotCaller d b s n).node.domain h := by
  obtain ⟨n', σ, a, W, hW, -, -, hC, -⟩ := hp.1
  rw [hC]
  have e : selectedWall (comparisonWalls (b.scalar s)) n' = W := by
    unfold selectedWall; rw [hW]; rfl
  have ho : ∃ p, Occurs (walls p (b.scalar s)) W := by
    unfold comparisonWalls at hW
    split_ifs at hW
    · exact ⟨true, _, hW⟩
    · exact ⟨false, _, hW⟩
  obtain ⟨p, ho⟩ := ho
  refine ⟨liftAtWall (b.scalar s) W, (hw p W ho).1, ?_⟩
  subst e
  exact (P214.sweepNode_field_eq_restrict _ _ _ a).trans
    (MoT.S03S2.rest_rest (P214.sweepNode_domain_subset_root _ _ _ a) le_top _)

theorem ae_lifts (hP : ComparisonLaw d K U p q P) (hb : S10.U6_1b) (hh : S10.U6_1h) :
    ∀ᵐ b ∂P, ∀ s n, Present d b s n → ∃ h : PlaneField, IsRealLift (b.scalar s) h ∧
      (slotCaller d b s n).node.field = restrictField (slotCaller d b s n).node.domain h := by
  filter_upwards [ae_scalar hP (P208.selected_liftAtWall_of hb hh true),
    ae_scalar hP (P208.selected_liftAtWall_of hb hh false)] with b h1 h2 s n hp
  refine slot_lift (fun p W hW => ?_) hp
  cases p
  · exact h2 s W hW
  · exact h1 s W hW

/-! ### The Gaussian marginal -/

theorem eps_default {α : Sort*} [h : Nonempty α] {R : α → Prop} (hn : ¬ ∃ x, R x) :
    Classical.epsilon R = Classical.choice h := by
  unfold Classical.epsilon Classical.strongIndefiniteDescription
  rw [dite_eq_right hn]

/-- A Gaussian field has no atoms; measurable form. -/
theorem exists_atom_cover (f : Fld dWin) : ∃ S : Set (Fld dWin), MeasurableSet S ∧ f ∈ S ∧
    ∀ c : ℝ, gffLaw dWin (fun _ => c) S = 0 := by
  have hne : (points dWin).Nonempty := ⟨0, P88.mem_disk.2 (by simp)⟩
  obtain ⟨φ, hφ⟩ := N25_2Pin.exists_mass_one (V := dWin) hne
  have hv := N30_2FinA2.cov_ne_zero adm_disk hne hφ
  have h2 : Measurable fun k : Fld dWin => k φ := LQGMetric.measurable_distOn_apply φ
  refine ⟨{k | k φ = f φ}, h2 (measurableSet_singleton _), rfl, fun c => ?_⟩
  have h1 : (gffLaw dWin (fun _ => c)).map (fun k : Fld dWin => k φ) =
      gaussianReal (∫ z, c * φ z) (greenCov (points dWin) φ φ).toNNReal :=
    N26_1Fin.gff_law (N25_2.gff_gffLaw adm_disk
      (continuousOn_const.locallyIntegrableOn dWin.isOpen.measurableSet)) φ
  have h0 : (greenCov (points dWin) φ φ).toNNReal ≠ 0 := by
    have h3 : 0 ≤ greenCov (points dWin) φ φ := N26_1Fin.greenCov_nonneg adm_disk le_rfl φ
    exact (Real.toNNReal_pos.2 (lt_of_le_of_ne h3 hv.symm)).ne'
  have := nullSingletonClass_gaussianReal (μ := ∫ z, c * φ z) h0
  have h4 := measure_singleton (μ := gaussianReal (∫ z, c * φ z)
    (greenCov (points dWin) φ φ).toNNReal) (f φ)
  rw [← h1, Measure.map_apply h2 (measurableSet_singleton _)] at h4
  exact h4

theorem ae_tr_const (c : ℝ) : ∀ᵐ h ∂gffLaw dWin (fun _ => c), Tr (shift h (-c)) := by
  have hm : Measurable fun h : Fld dWin => shift h (-c) :=
    N25_2.measurable_shiftMap.comp (measurable_id.prodMk measurable_const)
  have hS : MeasurableSet {h : Fld dWin | Tr (shift h (-c))}ᶜ := (hm measurableSet_tr).compl
  suffices h0 : gffLaw dWin (fun _ => c) {h : Fld dWin | Tr (shift h (-c))}ᶜ = 0 from
    (measure_eq_zero_iff_ae_notMem.1 h0).mono fun h hh => not_not.1 hh
  rw [P205.gffLaw_const adm_disk c hS]
  refine measure_mono_null (fun g hg => ?_) (ae_iff.1 ae_tr)
  intro hT
  refine hg ?_
  show Tr (shift (shift g c) (-c))
  rw [N25_2Pin.shift_shift, add_neg_cancel, N25_2Pin.shift_zero]; exact hT

/-- **The reading exists, and its mean is the recorded one.** -/
theorem ae_reading {s n : ℕ} (hP : CallerBirthMarginal d P s n) :
    ∀ᵐ b ∂P.restrict {b | Present d b s n},
      (b.quantum s n).Pulls 0 (slotCaller d b s n).node.field (unitScalar d b s n) ∧
      Tr (shift (unitScalar d b s n) (-(callerMetadata d b s n).2)) := by
  obtain ⟨hm, hu, -, h2⟩ := hP
  set M := P.restrict {b | Present d b s n}
  have hq : Measurable fun b : ComparisonBase => b.quantum s n := P227.measurable_quantum s n
  obtain ⟨S, mS, fS, nS⟩ := exists_atom_cover (Classical.choice ⟨0⟩)
  have hsh : Measurable fun y : (CallerMetadata × QuantumChart) × Fld dWin =>
      shift y.2 (-y.1.1.2) :=
    N25_2.measurable_shiftMap.comp (measurable_snd.prodMk measurable_fst.fst.snd.neg)
  let Z : Set ((CallerMetadata × QuantumChart) × Fld dWin) :=
    {y | y.2 ∈ S} ∪ {y | Tr (shift y.2 (-y.1.1.2))}ᶜ
  have hZ : MeasurableSet Z := (measurable_snd mS).union (hsh measurableSet_tr).compl
  have w3 : M.map (fun b => ((callerMetadata d b s n, b.quantum s n), unitScalar d b s n)) Z = 0 := by
    refine h2 (bind_null (measurable_pair (measurable_gff.comp measurable_fst.snd)
      fun x => gff_prob _) hZ (ae_of_all _ fun x => ?_))
    rw [Measure.map_apply measurable_prodMk_left hZ]
    refine measure_union_null (nS _) ?_
    exact measure_eq_zero_iff_ae_notMem.2 ((ae_tr_const x.1.2).mono fun h hh hn => hn hh)
  refine (ae_of_ae_map ((hm.prodMk hq.aemeasurable).prodMk hu)
    (measure_eq_zero_iff_ae_notMem.1 w3)).mono fun b hb => ⟨?_, ?_⟩
  · by_contra hn
    have hne : ¬ ∃ k, (b.quantum s n).Pulls 0 (slotCaller d b s n).node.field k := fun hk =>
      hn (Classical.epsilon_spec hk)
    refine hb (Or.inl ?_)
    show unitScalar d b s n ∈ S
    unfold unitScalar QuantumChart.pull
    rw [eps_default hne]; exact fS
  · by_contra hn
    exact hb (Or.inr hn)

/-- **The boundary measure of a slot is the intrinsic one.** -/
theorem ae_slot_intr (hL : S04.L4_4_limit) (hI : S04.U4_3_intrinsic_version) {s n : ℕ}
    (hP : CallerBirthMarginal d P s n) :
    ∀ᵐ b ∂P.restrict {b | Present d b s n}, Intr (b.quantum s n).disk := by
  obtain ⟨hm, -, h1, -⟩ := hP
  set M := P.restrict {b | Present d b s n}
  have hq : Measurable fun b : ComparisonBase => b.quantum s n := P227.measurable_quantum s n
  let W : Set (CallerMetadata × S04.DiskState) :=
    {y | y.1.1 = ((y.2.2.2 : Measure ℂ) univ).toReal ∧ ¬ Intr y.2}
  have hW : MeasurableSet W :=
    (measurableSet_eq_fun measurable_fst.fst
      (P91.measurable_mass.comp measurable_snd.snd.snd).ennreal_toReal).inter
      (measurable_snd measurableSet_intr).compl
  have w1 : M.map (fun b => (callerMetadata d b s n, (b.quantum s n).disk)) W = 0 := by
    refine h1 (bind_null (measurable_pair ((P101.measurable_diskLaw (Or.inr rfl)).comp
      measurable_fst) fun m => P101.disk_prob (Or.inr rfl) _) hW (ae_of_all _ fun m => ?_))
    rw [Measure.map_apply measurable_prodMk_left hW]
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    rcases lt_trichotomy m.1 0 with hl | hl | hl
    · exact ae_of_all _ fun D hD => absurd (hD.1 ▸ hl) (not_lt.2 ENNReal.toReal_nonneg)
    · show ∀ᵐ D ∂S04.criticalDisk m.1, _
      rw [hl]
      exact (zero_disk hL).mono fun D hD hDW => hD (hDW.1.symm.trans hl)
    · exact (ae_intr hL hI hl).mono fun D hD hDW => hDW.2 hD
  have hae : AEMeasurable (fun b => (callerMetadata d b s n, (b.quantum s n).disk)) M :=
    hm.prodMk (measurable_disk.comp hq).aemeasurable
  refine (ae_of_ae_map hae (measure_eq_zero_iff_ae_notMem.1 w1)).mono fun b hb => ?_
  by_contra hn
  exact hb ⟨rfl, hn⟩

end CriticalFK.P231
