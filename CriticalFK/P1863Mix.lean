import CriticalFK.P1863Cut
import CriticalFK.P1863Law
import CriticalFK.P231Slots
import CriticalFK.P231Mixture
import CriticalFK.P227Perimeter
import CriticalFK.P475Fresh
import CriticalFK.P463Transport

/-! P1863, part 4: what holds for almost every critical cut of a random length holds for the branches of a caller, for almost every base and
almost every choice of source and targets. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1863
open K13
open S04 (DiskState)
open S07 (CutSample cutReadout branchPath freshMarked signedSample)
open S44 (cutLaw cutMix SplitLaw critLaw levelLaw)
open P475 (un mkd)

/-- The cuts of a random length. -/
def cutsOf (ρ : Measure ℝ) : Measure CutSample := (mkd (ρ.bind (S05.K 2))).prod critLaw

/-- The disk with source and target number k. -/
def markedOf (D : DiskState) (e : S11.CallerEndpoints) (k : ℕ) : S05.MarkedD := ((D,e.1),e.2 k)

theorem ends_ae {l : ℝ} (hl : 0 < l) {H : Set S05.MarkedD} (hH : MeasurableSet H)
    (h : ∀ᵐ d ∂S05.K 2 l, ∀ᵐ u ∂un, freshMarked d u ∈ H) (k : ℕ) :
    ∀ᵐ D ∂S04.criticalDisk l, ∀ᵐ e ∂P227.endpointLaw 0 (D.2.2 : Measure ℂ), markedOf D e k ∈ H := by
  have hd := P101.disk_good P158.l44 (γ := 2) (Or.inr rfl) hl
  have h6 : ∀ᵐ D ∂S04.diskLaw 2 l, ∀ᵐ x ∂S04.lengthProbability (D.2.2 : Measure ℂ), ∀ᵐ u ∂un, freshMarked (D,x) u ∈ H := by
    have h1 : ∀ᵐ d ∂S04.sampledRootLaw 2 l, ∀ᵐ u ∂un, freshMarked d u ∈ H := h
    rw [P91.sampled_eq] at h1
    have hk : Measurable fun p : DiskState => (P91.lenOf id measurable_id p).map (Prod.mk p) := P91.measurable_graph _
    have h7 := Measure.ae_ae_of_ae_bind (m := S04.diskLaw 2 l) hk.aemeasurable h1
    exact h7.mono fun D hD => ae_of_ae_map measurable_prodMk_left.aemeasurable hD
  show ∀ᵐ D ∂S04.diskLaw 2 l, _
  filter_upwards [h6, hd] with D h8 h9
  have hpos : 0 < (D.2.2 : Measure ℂ) univ := by rw [h9.2.1]; exact ENNReal.ofReal_pos.2 hl
  have hs : S11.seedLaw 0 (D.2.2 : Measure ℂ) = S04.lengthProbability (D.2.2 : Measure ℂ) := by
    unfold S11.seedLaw; exact ite_eq_left ⟨hpos, measure_lt_top _ _⟩
  have hp : IsProbabilityMeasure (S04.lengthProbability (D.2.2 : Measure ℂ)) := P91.lengthProbability_prob hl h9
  have hB : MeasurableSet {q : ℂ × ℂ | ((D, q.1), q.2) ∈ H} :=
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd) hH
  have h10 : ∀ᵐ q ∂(S11.seedLaw 0 (D.2.2 : Measure ℂ)).prod (S11.seedLaw 0 (D.2.2 : Measure ℂ)), ((D, q.1), q.2) ∈ H := by
    refine (Measure.ae_prod_iff_ae_ae hB).2 ?_
    rw [hs]
    filter_upwards [h8, P91.lengthProbability_circle h9] with x a1 a2
    filter_upwards [P231.ae_frac (d := (D,x)) hl h9 a2 a1, P91.lengthProbability_circle h9] with y b1 b2
    have e : freshMarked (D,x) (P231.frac ((D,x),y)) = ((D,x),y) := by
      show ((D,x),S04.boundaryLabel (D.2.2 : Measure ℂ) x (S04.lengthTurn (D.2.2 : Measure ℂ) x y)) = ((D,x),y)
      rw [P468.label_coord hl h9 a2 b2]
    rwa [e] at b1
  rw [← P231.map_ends _ k] at h10
  exact ae_of_ae_map (P231.measurable_ends k).aemeasurable h10

/-- The callers which a tree can visit. -/
def metSet (n : ℕ) : Set S11.ComparisonBase := {b | S11.Present depth b 0 n ∧ (S11.slotCaller depth b 0 n).kind ≠ 1}

/-- Disk and constant, read from the base. -/
abbrev metaOf (n : ℕ) (b : S11.ComparisonBase) : S11.CallerMetadata := S11.callerMetadata depth b 0 n

variable {P : Measure S11.ComparisonBase} {n : ℕ}

/-- The law of the lengths of the caller n. -/
def lenLaw (P : Measure S11.ComparisonBase) (n : ℕ) : Measure ℝ := (P.restrict (metSet n)).map fun b => (metaOf n b).1

theorem disk_null (hP : BirthMarginal P n) {W : Set (S11.CallerMetadata × DiskState)} (hW : MeasurableSet W)
    (h : ∀ᵐ m ∂((P.restrict (metSet n)).map (metaOf n)), ∀ᵐ D ∂S04.criticalDisk m.1, (m,D) ∉ W) :
    ∀ᵐ b ∂P.restrict (metSet n), (metaOf n b,(b.quantum 0 n).disk) ∉ W := by
  obtain ⟨hm, -, h1, -⟩ := hP
  have hq : Measurable fun b : S11.ComparisonBase => b.quantum 0 n := P227.measurable_quantum 0 n
  have w1 := h1 (P231.bind_null (P231.measurable_pair ((P101.measurable_diskLaw (Or.inr rfl)).comp
      measurable_fst) fun m => P101.disk_prob (Or.inr rfl) _) hW (h.mono fun m hm => by
        rw [Measure.map_apply measurable_prodMk_left hW]
        exact measure_eq_zero_iff_ae_notMem.2 hm))
  exact ae_of_ae_map (hm.prodMk (P231.measurable_disk.comp hq).aemeasurable) (measure_eq_zero_iff_ae_notMem.1 w1)

theorem len_pos (hP : BirthMarginal P n) : ∀ᵐ b ∂P.restrict (metSet n), 0 < (metaOf n b).1 := by
  let W : Set (S11.CallerMetadata × DiskState) := {y | y.1.1 = ((y.2.2.2 : Measure ℂ) univ).toReal ∧ y.1.1 = 0}
  have hW : MeasurableSet W :=
    (measurableSet_eq_fun measurable_fst.fst (P91.measurable_mass.comp measurable_snd.snd.snd).ennreal_toReal).inter
      (measurable_fst.fst (measurableSet_singleton 0))
  refine (disk_null hP hW (ae_of_all _ fun m => ?_)).mono fun b hb => ?_
  · by_cases hl : m.1 = 0
    · rw [hl]
      exact (P231.zero_disk P158.l44).mono fun D hD hDW => hD (hDW.1.symm.trans hl)
    · exact ae_of_all _ fun D hD => hl hD.2
  · exact lt_of_le_of_ne ENNReal.toReal_nonneg fun h0 => hb ⟨rfl, h0.symm⟩

theorem lenLaw_pos (hP : BirthMarginal P n) : ∀ᵐ l ∂lenLaw P n, 0 < l :=
  (ae_map_iff (measurable_fst.comp_aemeasurable hP.1) measurableSet_Ioi).2 (len_pos hP)

instance lenLaw_fin [IsFiniteMeasure P] : IsFiniteMeasure (lenLaw P n) := by unfold lenLaw; infer_instance

/-- The critical cut which the caller n shows towards its target k. -/
def cutAt (k : ℕ) (m : S11.CallerMetadata) (Q : S11.QuantumChart) (J : Fld dWin) (e : S11.CallerEndpoints) : CutSample :=
  signedSample m.2 (markedOf Q.disk e k,J)

theorem measurable_cutAt (k : ℕ) : Measurable fun x : ((S11.CallerMetadata × S11.QuantumChart) × Fld dWin) × S11.CallerEndpoints =>
    cutAt k x.1.1.1 x.1.1.2 x.1.2 x.2 := by
  have mG : Measurable fun r : S07.SignedRecord => r.geometry := (comap_measurable _).fst
  have h1 : Measurable fun x : ((S11.CallerMetadata × S11.QuantumChart) × Fld dWin) × S11.CallerEndpoints => x.2.2 k :=
    (measurable_pi_apply k).comp measurable_snd.snd
  have h2 : Measurable fun x : ((S11.CallerMetadata × S11.QuantumChart) × Fld dWin) × S11.CallerEndpoints => markedOf x.1.1.2.disk x.2 k :=
    ((P231.measurable_disk.comp measurable_fst.fst.snd).prodMk measurable_snd.fst).prodMk h1
  exact h2.prodMk (mG.comp (P463.measurable_family.comp (measurable_fst.fst.fst.snd.prodMk (measurable_snd.fst.prodMk (h1.prodMk measurable_fst.snd)))))

/-- Disks for which almost all ends have almost surely no cut in N. -/
def quietSet (k : ℕ) (N : Set CutSample) : Set DiskState :=
  {D | P227.endpointLaw 0 (D.2.2 : Measure ℂ) {e | critLaw (Prod.mk (markedOf D e k) ⁻¹' N) = 0 ∧ P112.Marks (markedOf D e k)}ᶜ = 0}

theorem measurable_quietMarks {N : Set CutSample} (hN : MeasurableSet N) :
    MeasurableSet {d : S05.MarkedD | critLaw (Prod.mk d ⁻¹' N) = 0 ∧ P112.Marks d} := by
  have := S44.critLaw_prob
  exact ((measurable_measure_prodMk_left hN) (measurableSet_singleton 0)).inter P474.measurableSet_marks

theorem measurable_quietSet (k : ℕ) {N : Set CutSample} (hN : MeasurableSet N) : MeasurableSet (quietSet k N) := by
  let κ : Kernel DiskState S11.CallerEndpoints := ⟨fun D => P227.endpointLaw 0 (D.2.2 : Measure ℂ),
    P227.measurable_endpointLaw 0 (measurable_subtype_coe.comp measurable_snd.snd)⟩
  have : IsMarkovKernel κ := ⟨fun D => P227.endpointLaw_prob 0 _⟩
  have hm : Measurable fun x : DiskState × S11.CallerEndpoints => markedOf x.1 x.2 k :=
    (measurable_fst.prodMk measurable_snd.fst).prodMk ((measurable_pi_apply k).comp measurable_snd.snd)
  exact (Kernel.measurable_kernel_prodMk_left (κ := κ) (hm (measurable_quietMarks hN)).compl) (measurableSet_singleton 0)

theorem disk_quiet [IsFiniteMeasure P] (hP : BirthMarginal P n) (k : ℕ) {N : Set CutSample} (hN : MeasurableSet N)
    (h : cutsOf (lenLaw P n) N = 0) : ∀ᵐ b ∂P.restrict (metSet n), (b.quantum 0 n).disk ∈ quietSet k N := by
  have := S44.critLaw_prob
  have hρ := lenLaw_pos hP
  have h1 : ∀ᵐ d ∂mkd ((lenLaw P n).bind (S05.K 2)), critLaw (Prod.mk d ⁻¹' N) = 0 ∧ P112.Marks d :=
    ((Measure.measure_prod_null hN).1 h).and (P475.mkd_marks (P475.ae_OK_bind hρ))
  have h2 := Measure.ae_ae_of_ae_prod (ae_of_ae_map P229.measurable_fresh.aemeasurable h1)
  have h3 := Measure.ae_ae_of_ae_bind P475.meas_K.aemeasurable h2
  have h4 : ∀ᵐ l ∂lenLaw P n, ∀ᵐ D ∂S04.criticalDisk l, D ∈ quietSet k N := by
    filter_upwards [h3, hρ] with l a hl
    exact ends_ae hl (measurable_quietMarks hN) a k
  have e : lenLaw P n = ((P.restrict (metSet n)).map (metaOf n)).map Prod.fst :=
    (AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hP.1).symm
  rw [e] at h4
  have h5 := ae_of_ae_map measurable_fst.aemeasurable h4
  exact (disk_null hP (W := {y | y.2 ∈ quietSet k N}ᶜ) (measurable_snd (measurable_quietSet k hN)).compl
    (h5.mono fun m hm => hm.mono fun D hD hn => hn hD)).mono fun b hb => not_not.1 hb

/-- The probability that the ends give a cut in N. -/
def badMass (k : ℕ) (N : Set CutSample) (x : (S11.CallerMetadata × S11.QuantumChart) × Fld dWin) : ℝ≥0∞ :=
  P227.endpointLaw 0 (x.1.2.disk.2.2 : Measure ℂ) {e | cutAt k x.1.1 x.1.2 x.2 e ∈ N}

theorem measurable_badMass (k : ℕ) {N : Set CutSample} (hN : MeasurableSet N) : Measurable (badMass k N) := by
  let κ : Kernel ((S11.CallerMetadata × S11.QuantumChart) × Fld dWin) S11.CallerEndpoints :=
    ⟨fun x => P227.endpointLaw 0 (x.1.2.disk.2.2 : Measure ℂ),
    P227.measurable_endpointLaw 0 (measurable_subtype_coe.comp (P231.measurable_disk.comp measurable_fst.snd).snd.snd)⟩
  have : IsMarkovKernel κ := ⟨fun D => P227.endpointLaw_prob 0 _⟩
  exact Kernel.measurable_kernel_prodMk_left (κ := κ) ((measurable_cutAt k) hN)

/-- **Transfer.** A null set of the cuts of the lengths of the caller n is null for the caller, for all targets. -/
theorem ae_cut [IsFiniteMeasure P] (hP : BirthMarginal P n) (k : ℕ) {N : Set CutSample} (hN : MeasurableSet N)
    (h : cutsOf (lenLaw P n) N = 0) :
    ∀ᵐ b ∂P.restrict (metSet n), badMass k N ((metaOf n b,b.quantum 0 n),S11.unitScalar depth b 0 n) = 0 := by
  have hD := disk_quiet hP k hN h
  obtain ⟨hm, hu, -, h2⟩ := hP
  have hq : Measurable fun b : S11.ComparisonBase => b.quantum 0 n := P227.measurable_quantum 0 n
  have hmq : AEMeasurable (fun b => (metaOf n b,b.quantum 0 n)) (P.restrict (metSet n)) := hm.prodMk hq.aemeasurable
  let W : Set ((S11.CallerMetadata × S11.QuantumChart) × Fld dWin) := {x | badMass k N x = 0}ᶜ
  have hW : MeasurableSet W := ((measurable_badMass k hN) (measurableSet_singleton 0)).compl
  have hE : ∀ᵐ y ∂(P.restrict (metSet n)).map (fun b => (metaOf n b,b.quantum 0 n)), y.2.disk ∈ quietSet k N :=
    (ae_map_iff hmq ((P231.measurable_disk.comp measurable_snd) (measurable_quietSet k hN))).2 hD
  have w := h2 (P231.bind_null P227.measurable_fresh hW (hE.mono fun y hy => by
    rw [Measure.map_apply measurable_prodMk_left hW]
    have := P475.level_prob y.1.2
    have hp : IsProbabilityMeasure (P227.endpointLaw (0 : ℂ) (y.2.disk.2.2 : Measure ℂ)) := P227.endpointLaw_prob _ _
    have mN : MeasurableSet {z : S11.CallerEndpoints × Fld dWin | cutAt k y.1 y.2 z.2 z.1 ∉ N} :=
      (((measurable_cutAt k).comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)) hN).compl
    have k1 : ∀ᵐ e ∂P227.endpointLaw 0 (y.2.disk.2.2 : Measure ℂ), ∀ᵐ J ∂levelLaw y.1.2, cutAt k y.1 y.2 J e ∉ N := by
      have hy' : ∀ᵐ e ∂P227.endpointLaw 0 (y.2.disk.2.2 : Measure ℂ), critLaw (Prod.mk (markedOf y.2.disk e k) ⁻¹' N) = 0 ∧
          P112.Marks (markedOf y.2.disk e k) := hy
      filter_upwards [hy'] with e he
      obtain ⟨a, b⟩ := P475.geo_law P463.Q13_transport_of y.1.2 (x := e.1) (y := e.2 k) he.2
      have h3 := he.1
      rw [← b, Measure.map_apply a (measurable_prodMk_left hN)] at h3
      exact measure_eq_zero_iff_ae_notMem.1 h3
    have k2 := (Measure.ae_ae_comm mN).1 k1
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    show ∀ᵐ J ∂levelLaw y.1.2, _
    filter_upwards [k2] with J hJ hn
    exact hn (measure_eq_zero_iff_ae_notMem.2 hJ)))
  exact (ae_of_ae_map (hmq.prodMk hu) (measure_eq_zero_iff_ae_notMem.1 w)).mono fun b hb => not_not.1 hb

end CriticalFK.P1863
