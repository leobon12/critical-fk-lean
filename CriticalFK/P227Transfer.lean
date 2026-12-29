import CriticalFK.P227FanLaw
import CriticalFK.P228Circle
import CriticalFK.P101DiskLaw

/-! Transfer of the facts of one fan to the comparison experiment: given the disk
and the chart, the field of the caller is absolutely continuous to a fresh one. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P227
open S11

theorem disc_greenian : Greenian dWin :=
  ⟨⟨0, show (0 : ℂ) ∈ points dWin by rw [S10.points_dWin]; exact Metric.mem_ball_self one_pos⟩,
    disc_admissible⟩

theorem gff_const (c : ℝ) : gffLaw dWin (fun _ => c) =
    (gffLaw dWin (fun _ => 0)).map (fun h => shift h c) := by
  rw [N29_8Prop.gffLaw_shift disc_greenian continuousOn_const]; simp

theorem measurable_shift_const (c : ℝ) : Measurable (fun h : Fld dWin => shift h c) :=
  N25_2.measurable_shiftMap.comp (measurable_id.prodMk measurable_const)

theorem shift_back (h : Fld dWin) (c : ℝ) : shift (shift h c) (-c) = h := by
  refine N25_2.fld_ext fun φ => ?_
  rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply]; ring

abbrev MetaChart := CallerMetadata × QuantumChart

/-- The fresh field with a random constant mean. -/
theorem measurable_fresh : Measurable fun x : MetaChart =>
    (gffLaw dWin (fun _ => x.1.2)).map (fun z => (x, z)) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have hm : Measurable fun p : MetaChart × Fld dWin => (p.1, shift p.2 p.1.1.2) :=
    measurable_fst.prodMk (N25_2.measurable_shiftMap.comp
      (measurable_snd.prodMk measurable_fst.fst.snd))
  have he : (fun x : MetaChart => (gffLaw dWin (fun _ => x.1.2)).map (fun z => (x, z)) B) =
      fun x => gffLaw dWin (fun _ => 0) (Prod.mk x ⁻¹'
        ((fun p : MetaChart × Fld dWin => (p.1, shift p.2 p.1.1.2)) ⁻¹' B)) := by
    funext x
    rw [Measure.map_apply measurable_prodMk_left hB, gff_const,
      Measure.map_apply (measurable_shift_const _) (measurable_prodMk_left hB)]
    rfl
  rw [he]
  exact measurable_measure_prodMk_left (hm hB)

/-- **A null event of chart and fresh centred field is null for the caller.** -/
theorem ae_center {M : Measure ComparisonBase} {m : ComparisonBase → CallerMetadata}
    {q : ComparisonBase → QuantumChart} {u : ComparisonBase → Fld dWin}
    (hm : AEMeasurable m M) (hq : Measurable q) (hu : AEMeasurable u M)
    (hac : M.map (fun b => ((m b, q b), u b)) ≪
      (M.map (fun b => (m b, q b))).bind (fun x =>
        (gffLaw dWin (fun _ => x.1.2)).map (fun z => (x, z))))
    {Z : Set (QuantumChart × Fld dWin)} (hZ : MeasurableSet Z)
    (h : ∀ᵐ b ∂M, gffLaw dWin (fun _ => 0) (Prod.mk (q b) ⁻¹' Z) = 0) :
    ∀ᵐ b ∂M, (q b, shift (u b) (-(m b).2)) ∉ Z := by
  have hmq : AEMeasurable (fun b => (m b, q b)) M := hm.prodMk hq.aemeasurable
  have hj : AEMeasurable (fun b => ((m b, q b), u b)) M := hmq.prodMk hu
  have hs : Measurable fun p : MetaChart × Fld dWin => (p.1.2, shift p.2 (-p.1.1.2)) :=
    measurable_fst.snd.prodMk (N25_2.measurable_shiftMap.comp
      (measurable_snd.prodMk measurable_fst.fst.snd.neg))
  let Z' : Set (MetaChart × Fld dWin) := (fun p => (p.1.2, shift p.2 (-p.1.1.2))) ⁻¹' Z
  have hZ' : MeasurableSet Z' := hs hZ
  have hval : ∀ x : MetaChart, (gffLaw dWin (fun _ => x.1.2)).map (fun z => (x, z)) Z' =
      gffLaw dWin (fun _ => 0) (Prod.mk x.2 ⁻¹' Z) := by
    intro x
    rw [Measure.map_apply measurable_prodMk_left hZ', gff_const,
      Measure.map_apply (measurable_shift_const _) (measurable_prodMk_left hZ')]
    congr 1
    ext k
    show (x.2, shift (shift k x.1.2) (-x.1.2)) ∈ Z ↔ (x.2, k) ∈ Z
    rw [shift_back]
  have hf : Measurable fun x : MetaChart => gffLaw dWin (fun _ => 0) (Prod.mk x.2 ⁻¹' Z) :=
    (measurable_measure_prodMk_left hZ).comp measurable_snd
  have h0 : (M.map (fun b => (m b, q b))).bind (fun x =>
      (gffLaw dWin (fun _ => x.1.2)).map (fun z => (x, z))) Z' = 0 := by
    rw [Measure.bind_apply hZ' measurable_fresh.aemeasurable]
    simp only [hval]
    rw [lintegral_eq_zero_iff hf]
    exact (ae_map_iff hmq (hf (measurableSet_singleton 0))).2 h
  have h1 := measure_eq_zero_iff_ae_notMem.1 (hac h0)
  exact ae_of_ae_map hj h1

/-- The branch at level c is the centred branch of the shifted field. -/
theorem branch_shift {x y : ℂ} (h : Ends (x, y)) (c : ℝ) (k : Fld dWin) :
    S10.branch dWin c (pt x) (pt y) k =
      S10.branch dWin 0 (pt x) (pt y) (shift k (-(c * S10.heightGap))) := by
  have h1 : S10.chordChart dWin (pt x) (pt y) = discChord x y := S10.chordChart_disc h.1 h.2.1
  have hd : (disc : Set Sph) = pt '' points dWin := S10.onSphere_dWin.symm
  have hc := Hydro.isConformalBijection_localCoord
    (hd ▸ (discChord_chart h.1 h.2.1 h.2.2).1.1)
  have he := N27_1.TotalField.pullAdd_add_regular (U := dWin) (V := hWin)
    hc.1 hc.2.injOn hc.2.mapsTo
    (continuousOn_const (c := (0 : ℝ)))
    (continuousOn_const (c := -(c * S10.heightGap)))
    (continuousOn_const.locallyIntegrableOn dWin.isOpen.measurableSet) k
  unfold S10.branch
  simp only [h1, zero_mul, neg_zero]
  simpa only [shift, zero_add] using
    (congrArg (fun z : HField => (graphPath 4 (Word.adjacent (-1) (-1)) z).map
      (discChord x y)) he).symm

/-- The centred field of a caller. -/
def field0 (d : DepthReader) (b : ComparisonBase) (s n : ℕ) : Fld dWin :=
  shift (unitScalar d b s n) (-(callerMetadata d b s n).2)

theorem measurable_push {A Ω E : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    [MeasurableSpace E] (σ : Measure Ω) [SFinite σ] {g : A × Ω → E} (hg : Measurable g) :
    Measurable fun a => (σ.map (fun ω => g (a, ω))).map (fun e => (a, e)) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have he : (fun a => (σ.map (fun ω => g (a, ω))).map (fun e => (a, e)) B) =
      fun a => σ (Prod.mk a ⁻¹' ((fun p : A × Ω => (p.1, g p)) ⁻¹' B)) := by
    funext a
    rw [Measure.map_apply measurable_prodMk_left hB,
      Measure.map_apply (show Measurable (fun ω => g (a, ω)) from
        hg.comp measurable_prodMk_left) (measurable_prodMk_left hB)]
    rfl
  rw [he]
  exact measurable_measure_prodMk_left ((measurable_fst.prodMk hg) hB)

/-- The critical disk is a measurable function of its length. -/
theorem measurable_diskLaw : Measurable fun m : CallerMetadata =>
    (S04.criticalDisk m.1).map (fun D => (m, D)) := by
  have hφ : Measurable fun p : CallerMetadata × S04.StripNoise => (p.1.1, p.2) :=
    measurable_fst.fst.prodMk measurable_snd
  have hj := (P101.measurable_state 2).comp hφ
  have hp : IsProbabilityMeasure S04.stripNoiseLaw := by
    unfold S04.stripNoiseLaw; infer_instance
  have h := measurable_push S04.stripNoiseLaw hj
  have he : ∀ s, S04.criticalDisk s =
      S04.stripNoiseLaw.map (fun ω => S04.diskState 2 (S04.diskField 2 s ω)) := fun s => by
    unfold S04.criticalDisk S04.diskLaw S04.shapeLaw
    rw [ite_eq_left rfl]
  simp only [he]
  exact h

/-- The boundary measure of a caller is good as soon as it is not zero. -/
theorem ae_rim_good (h44 : S04.L4_4_limit) {M : Measure ComparisonBase}
    {m : ComparisonBase → CallerMetadata} {q : ComparisonBase → QuantumChart}
    (hm : AEMeasurable m M) (hq : Measurable q)
    (hv : ∀ b, (m b).1 = (rim (q b) univ).toReal)
    (hac : M.map (fun b => (m b, (q b).disk)) ≪
      (M.map m).bind (fun m => (S04.criticalDisk m.1).map (fun D => (m, D)))) :
    ∀ᵐ b ∂M, rim (q b) univ ≠ 0 → P228.CircleGood (rim (q b)) := by
  let Z : Set (CallerMetadata × S04.DiskState) :=
    {x | 0 < x.1.1} ∩ {x | P228.CircleGood (x.2.2.2 : Measure ℂ)}ᶜ
  have hZ : MeasurableSet Z :=
    (measurableSet_lt measurable_const measurable_fst.fst).inter
      ((measurable_snd.snd.snd) P228.measurableSet_circleGood).compl
  have h0 : (M.map m).bind (fun m => (S04.criticalDisk m.1).map (fun D => (m, D))) Z = 0 := by
    rw [Measure.bind_apply hZ measurable_diskLaw.aemeasurable]
    refine (lintegral_congr fun x => ?_).trans lintegral_zero
    rw [Measure.map_apply measurable_prodMk_left hZ]
    by_cases hx : 0 < x.1
    · refine measure_eq_zero_iff_ae_notMem.2 (((h44 x.1 hx).2.1).mono fun D hD hh => ?_)
      exact hh.2 (P228.circleGood_of_length hD.1)
    · have : Prod.mk x ⁻¹' Z = ∅ := eq_empty_of_forall_notMem fun D hD => hx hD.1
      rw [this, measure_empty]
  have h1 := ae_of_ae_map (hm.prodMk (measurable_disk.comp hq).aemeasurable)
    (measure_eq_zero_iff_ae_notMem.1 (hac h0))
  filter_upwards [h1] with b hb hbA
  by_contra hn
  refine hb ⟨?_, hn⟩
  show 0 < (m b).1
  rw [hv]
  exact ENNReal.toReal_pos hbA (measure_ne_top ((q b).disk.2.2 : Measure ℂ) _)

/-- An ordinary dense list of the circle. -/
def DenseList (e : CallerEndpoints) : Prop := GoodList e ∧
  ∀ O : Set ℂ, IsOpen O → (O ∩ S04.boundaryCircle).Nonempty → ∃ n, e.2 n ∈ O

theorem measurable_denseList : MeasurableSet {e | DenseList e} := by
  have hy : ∀ n, Measurable fun e : CallerEndpoints => e.2 n := fun n =>
    (measurable_pi_apply n).comp measurable_snd
  have h1 : MeasurableSet {e : CallerEndpoints | ‖e.1‖ = 1} :=
    measurableSet_eq_fun measurable_fst.norm measurable_const
  have h2 : MeasurableSet {e : CallerEndpoints | ∀ i j, e.2 i = e.2 j → i = j} := by
    simp only [ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · have hc := (measurableSet_eq_fun (hy i) (hy j)).compl
      convert hc using 1
      ext e; simp [hij]
  have h3 : MeasurableSet {e : CallerEndpoints | ∀ n, ‖e.2 n‖ = 1 ∧ e.2 n ≠ e.1} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun n => (measurableSet_eq_fun (hy n).norm measurable_const).inter
      (measurableSet_eq_fun (hy n) measurable_fst).compl
  have h4 : MeasurableSet {e : CallerEndpoints | ∀ O ∈ TopologicalSpace.countableBasis ℂ,
      (O ∩ S04.boundaryCircle).Nonempty → ∃ n, e.2 n ∈ O} := by
    have he : {e : CallerEndpoints | ∀ O ∈ TopologicalSpace.countableBasis ℂ,
        (O ∩ S04.boundaryCircle).Nonempty → ∃ n, e.2 n ∈ O} =
        ⋂ O ∈ TopologicalSpace.countableBasis ℂ, {e | (O ∩ S04.boundaryCircle).Nonempty → ∃ n, e.2 n ∈ O} := by
      ext e; simp only [mem_ofPred_eq, mem_iInter]
    rw [he]
    refine MeasurableSet.biInter (TopologicalSpace.countable_countableBasis ℂ) fun O hO => ?_
    by_cases hc : (O ∩ S04.boundaryCircle).Nonempty
    · simp only [hc, true_imp_iff, ofPred_exists]
      exact MeasurableSet.iUnion fun n => hy n (TopologicalSpace.isOpen_of_mem_countableBasis hO).measurableSet
    · simp [hc]
  convert (h1.inter (h2.inter h3)).inter h4 using 1
  ext e
  constructor
  · rintro ⟨⟨a, b, c⟩, d⟩
    exact ⟨⟨a, fun i j h => b h, c⟩, fun O hO => d O (TopologicalSpace.isOpen_of_mem_countableBasis hO)⟩
  · rintro ⟨⟨a, b, c⟩, d⟩
    refine ⟨⟨a, fun i j h => b i j h, c⟩, fun O hO ⟨z, hz, hzc⟩ => ?_⟩
    obtain ⟨B, hB, hzB, hBO⟩ := (TopologicalSpace.isBasis_countableBasis ℂ).exists_subset_of_mem_open hz hO
    obtain ⟨n, hn⟩ := d B hB ⟨z, hzB, hzc⟩
    exact ⟨n, hBO hn⟩

/-- Almost sure facts of a probability pass to finite measures. -/
theorem ae_prod_finite {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (γ : Measure β)
    [SFinite γ] {p : α → Prop} {r : α × β → Prop}
    (h : ∀ μ : Measure α, IsProbabilityMeasure μ → (∀ᵐ a ∂μ, p a) → ∀ᵐ w ∂μ.prod γ, r w)
    (μ : Measure α) [IsFiniteMeasure μ] (hp : ∀ᵐ a ∂μ, p a) : ∀ᵐ w ∂μ.prod γ, r w := by
  by_cases h0 : μ univ = 0
  · rw [Measure.measure_univ_eq_zero.1 h0, Measure.zero_prod]; simp
  · have hc : (μ univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top _ _)
    have h1 := h ((μ univ)⁻¹ • μ) ⟨by
      rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)]⟩
      (Measure.ae_smul_measure hp _)
    rw [Measure.prod_smul_left] at h1
    rw [ae_iff] at h1 ⊢
    rw [Measure.smul_apply, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left hc

end CriticalFK.P227
#print axioms CriticalFK.P227.ae_rim_good
