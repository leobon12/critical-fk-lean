import CriticalFK.P1310Read

/-! P1310: transfer from two disks to the sphere, `P1182.Gap2`. Two disks of any phases with one
common local field satisfy STAR and arc exclusion; their walls in a ball are the selected walls read
from this field, off a small probability. The set of bad local fields has small outer measure, for
every bound, so it is null. No measurability of this set is used. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open IGBlueprint hiding Wall
open scoped Classical ENNReal
namespace CriticalFK.P1310
open S10 P38 P203 P801 P1139 P1022

/-- The field of a ball seen in the ball `n`, modulo the period. -/
def loc (n R : ℕ) (h : Fld (fieldBall R)) : LocalAuxiliaryField (fieldBall n) :=
  reduceField commonPeriod (restrictField (fieldBall n) h)

theorem measurable_loc {n R : ℕ} (hn : n ≤ R) : Measurable (loc n R) :=
  (Lib.N21_2Fin.measurable_reduce _).comp (Lib.N25_2.measurable_restrictField (fieldBall_mono hn))

/-- The comparison for the walls read from a local field, for every lift. -/
def Ok (n : ℕ) (p q : Bool) (F F' : LocalAuxiliaryField (fieldBall n) → AuxiliaryField)
    (j : LocalAuxiliaryField (fieldBall n)) : Prop :=
  ∀ h : Fld (fieldBall n), reduceField commonPeriod h = j → LC n h (walls p (F j)) (walls q (F' j))

/-- One coupled pair of disk samples on the good event. -/
theorem ok_of_pair {p q : Bool} {n R : ℕ} {c d : ℝ} {h k : Fld (fieldBall R)}
    {F F' : LocalAuxiliaryField (fieldBall n) → AuxiliaryField}
    (G : P1139.Good p (fieldBall R) c h) (G' : P1139.Good q (fieldBall R) d k)
    (a : AlignedRealLift (fieldBall R) (fieldBall R) (fieldBall n) h k)
    (H : LC n (restrictField (fieldBall n) h) (signedDiskSystem (fieldBall R) c h)
      (signedDiskSystem (fieldBall R) d k))
    (h1 : Same n (signedDiskSystem (fieldBall R) c h) (walls p (F (loc n R h))))
    (h2 : Same n (signedDiskSystem (fieldBall R) d k) (walls q (F' (loc n R k)))) :
    Ok n p q F F' (loc n R h) := by
  have hj : loc n R h = loc n R k := Lib.N21_2Fin.reduce_eq_iff.2 ⟨a.shift, a.eq⟩
  intro g hg
  obtain ⟨m, hm⟩ := Lib.N21_2Fin.reduce_eq_iff.1 (hg.symm : loc n R h = _)
  have hm' : g = fieldHeightEquiv (fieldBall n) ((m : ℝ) * commonPeriod)
      (restrictField (fieldBall n) h) := hm
  rw [hm']
  refine LC.congr (Or.inl fun W hW => (G'.valid.1 W hW).1)
    (H.shift (fun W hW => (G.valid.1 W hW).1) (fun W hW => (G'.valid.1 W hW).1) _) h1 ?_
  rw [hj]
  exact h2

/-- The outer measure of the bad local fields is bounded by the error of the coupling. -/
theorem bad_le (hF : S43.U6_1a) (hc : BoundaryComparison) (hx : CrosscutExclusion)
    {p q : Bool} {n R : ℕ} (hn : n ≤ R)
    {F F' : LocalAuxiliaryField (fieldBall n) → AuxiliaryField}
    {P : Measure (DiskPair R R)} {flags : MeasurableSpace (DiskPair R R)} {G : Set (DiskPair R R)}
    (hP : @AdmissiblePair _ (MeasurableSpace.comap Prod.fst inferInstance)
        (MeasurableSpace.comap Prod.snd inferInstance) flags (by exact Prod.instMeasurableSpace)
        P (fieldBall R) (fieldBall R) (fieldBall n)
        (diskBoundary p false) (diskBoundary q false) Prod.fst Prod.snd
        (fun x => diskHierarchy (fieldBall R) (diskBoundary p false) x.1)
        (fun x => diskHierarchy (fieldBall R) (diskBoundary q false) x.2) G)
    {B B' : Set (Fld (fieldBall R))} (hBm : MeasurableSet B) (hBm' : MeasurableSet B')
    (hB : ∀ h ∉ B, ValidSystem p (signedDiskSystem (fieldBall R) (diskBoundary p false) h) →
      Same n (signedDiskSystem (fieldBall R) (diskBoundary p false) h) (walls p (F (loc n R h))))
    (hB' : ∀ h ∉ B', ValidSystem q (signedDiskSystem (fieldBall R) (diskBoundary q false) h) →
      Same n (signedDiskSystem (fieldBall R) (diskBoundary q false) h) (walls q (F' (loc n R h)))) :
    ((gffLaw (fieldBall R) (fun _ => diskBoundary p false)).map (loc n R)) {j | ¬ Ok n p q F F' j} ≤
      P Gᶜ + (gffLaw (fieldBall R) (fun _ => diskBoundary p false) B +
        gffLaw (fieldBall R) (fun _ => diskBoundary q false) B') := by
  let : MeasurableSpace (Fld (fieldBall R) × Fld (fieldBall R)) := Prod.instMeasurableSpace
  have hU := fieldBall_boundedDisk R
  have : StandardBorelSpace (Fld (fieldBall R)) := LQGMetric.standardBorelSpace_distOn _
  have := P208.localAuxiliary_standardBorel (fieldBall n)
  have : IsProbabilityMeasure P := hP.probability
  have m1 := P1023.field_marginal hF hP.left
  have m2 := P1023.field_marginal hF hP.right
  have hGm : MeasurableSet G := hP.flags_le _ hP.success
  have hr := measurable_loc (n := n) hn
  let A : Set (DiskPair R R) := (Gᶜ ∪ (Prod.fst ⁻¹' B ∪ Prod.snd ⁻¹' B'))ᶜ
  have hAm : MeasurableSet A :=
    (hGm.compl.union ((measurable_fst hBm).union (measurable_snd hBm'))).compl
  have h1 : ∀ᵐ ω ∂P, ω ∈ A → Ok n p q F F' (loc n R ω.1) := by
    have g1 := ae_good hF hU p false
    have g2 := ae_good hF hU q false
    rw [← m1] at g1
    rw [← m2] at g2
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable g1,
      ae_of_ae_map measurable_snd.aemeasurable g2, hP.aligned,
      (hc.2 _ _ _ flags P _ _ _ hU hU _ _ _ _ _ _ G hP).1,
      hx _ _ _ flags P _ _ _ hU hU _ _ _ _ _ _ G hP] with ω g1 g2 ha hs hx hω
    simp only [A, compl_union, compl_compl, mem_inter_iff, mem_compl_iff, mem_preimage] at hω
    obtain ⟨hG, hb, hb'⟩ := hω
    obtain ⟨a⟩ := ha hG
    exact ok_of_pair g1 g2 a (lc_disk g1 g2 a (hs hG a).2.1 (hx hG a))
      (hB _ hb g1.valid) (hB' _ hb' g2.valid)
  have h2 : ∀ᵐ j ∂(P.restrict A).map (loc n R ∘ Prod.fst), Ok n p q F F' j :=
    ThickPoints.Ha.ae_map_of_ae (hr.comp measurable_fst) ((ae_restrict_iff' hAm).2 h1)
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h2)
  rw [Measure.map_apply (hr.comp measurable_fst) hNm,
    Measure.restrict_apply ((hr.comp measurable_fst) hNm)] at hN0
  rw [← m1, Measure.map_map hr measurable_fst]
  calc _ ≤ (P.map (loc n R ∘ Prod.fst)) N := measure_mono hN
    _ = P ((loc n R ∘ Prod.fst) ⁻¹' N) := Measure.map_apply (hr.comp measurable_fst) hNm
    _ ≤ P ((loc n R ∘ Prod.fst) ⁻¹' N ∩ A) + P Aᶜ := by
      refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
      by_cases h : ω ∈ A
      exacts [Or.inl ⟨hω, h⟩, Or.inr h]
    _ = P Aᶜ := by
      have : P ((loc n R ∘ Prod.fst) ⁻¹' N ∩ A) = 0 := hN0
      rw [this, zero_add]
    _ ≤ P Gᶜ + (P (Prod.fst ⁻¹' B) + P (Prod.snd ⁻¹' B')) := by
      simp only [A, compl_compl]
      exact (measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _)
    _ = _ := by
      rw [← Measure.map_apply measurable_fst hBm, ← Measure.map_apply measurable_snd hBm',
        m1, m2]

/-- The comparison inside a ball for the selected walls. -/
theorem ball_ok (hF : S43.U6_1a) (hb : S10.U6_1b) (hh : S10.U6_1h) (hc : BoundaryComparison)
    (hx : CrosscutExclusion) (hcc : P1182.CrossCouplings) (hl : P1182.SelectedLimit)
    (p q : Bool) (n : ℕ) : ∀ᵐ J ∂auxiliaryLaw,
      LC n (restrictField (fieldBall n) J.rep) (walls p J) (walls q J) := by
  obtain ⟨F, -, hFs⟩ := exists_reader hb hh n p
  obtain ⟨F', -, hFs'⟩ := exists_reader hb hh n q
  have hm := P203.measurable_localField (fieldBall n)
  let ν := auxiliaryLaw.map (localField (fieldBall n))
  have : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure (auxiliaryLaw.map _))
  -- the reader describes the walls of large disks
  have err : ∀ (p : Bool) (F : LocalAuxiliaryField (fieldBall n) → AuxiliaryField),
      (∀ᵐ J ∂auxiliaryLaw, Same n (walls p J) (walls p (F (localField (fieldBall n) J)))) →
      ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ R in atTop, ∃ B : Set (Fld (fieldBall R)), MeasurableSet B ∧
        gffLaw (fieldBall R) (fun _ => diskBoundary p false) B ≤ ε ∧
        ∀ h ∉ B, ValidSystem p (signedDiskSystem (fieldBall R) (diskBoundary p false) h) →
          Same n (signedDiskSystem (fieldBall R) (diskBoundary p false) h)
            (walls p (F (loc n R h))) := by
    intro p F hFs ε hε
    obtain ⟨Q, hQ, hd, hs⟩ := hl p
    have : IsProbabilityMeasure Q := hQ.1
    rw [← hQ.2.1] at hFs
    refine disk_error hF (hQ.2.2.1.mono fun _ h => h.1) hd n
      (fun j S => Same n S (walls p (F j))) (fun j S S' h h' => same_of_loc h h') ?_ hε
    filter_upwards [hs, ae_of_ae_map measurable_fst.aemeasurable hFs] with x h1 h2
    exact same_of_system h1 h2
  have key : ∀ ε : ℝ≥0∞, 0 < ε → ε ≠ ⊤ → ν {j | ¬ Ok n p q F F' j} ≤ ε := by
    intro ε hε hε'
    have h3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by norm_num)
    have h3' : ε / 3 ≠ ⊤ := ENNReal.div_ne_top hε' (by norm_num)
    obtain ⟨N, -, hN⟩ := hcc p q n (ε / 3).toReal (ENNReal.toReal_pos h3.ne' h3')
    have (R : ℕ) : IsProbabilityMeasure (gffLaw (fieldBall R) (fun _ => diskBoundary p false)) :=
      P201.gff_prob (fieldBall_boundedDisk R).2 _
    have (R : ℕ) : IsFiniteMeasure
        ((gffLaw (fieldBall R) (fun _ => diskBoundary p false)).map (loc n R)) := inferInstance
    refine P1197.le_of_tv _ ν (fieldBall_localField_tendsto (fun _ => diskBoundary p false) n) ?_
    filter_upwards [err p F hFs _ h3, err q F' hFs' _ h3, eventually_ge_atTop N,
      eventually_ge_atTop n] with R ⟨B, hB, hBe, hBs⟩ ⟨B', hB', hBe', hBs'⟩ hR hn
    obtain ⟨P, flags, G, hP, hG⟩ := hN R R hR hR false false
    rw [ENNReal.ofReal_toReal h3'] at hG
    refine (bad_le hF hc hx hn hP hB hB' hBs hBs').trans
      ((add_le_add hG (add_le_add hBe hBe')).trans ?_)
    rw [← add_assoc, ENNReal.add_thirds]
  have h0 : ν {j | ¬ Ok n p q F F' j} = 0 := by
    by_contra h
    have h1 := key _ (ENNReal.half_pos h) (ENNReal.div_ne_top (measure_ne_top _ _) (by norm_num))
    exact absurd (ENNReal.half_lt_self h (measure_ne_top _ _)) (not_lt.2 h1)
  have hok : ∀ᵐ J ∂auxiliaryLaw, Ok n p q F F' (localField (fieldBall n) J) :=
    ae_of_ae_map hm.aemeasurable (ae_iff.2 h0)
  obtain ⟨φ, hφ⟩ := P205.exists_unit
  filter_upwards [hok, hFs, hFs', (hh q).1.2.2] with J h1 h2 h3 hv
  have he : reduceField commonPeriod (restrictField (fieldBall n) J.rep) =
      localField (fieldBall n) J := by
    conv_rhs => rw [← Lib.N21_2.reduce_rep commonPeriod_pos J]
    exact (Lib.N21_2.part_reduce commonPeriod_pos le_top hφ _).symm
  exact (h1 _ he).congr (Or.inr fun W hW => (hv.1 W hW).1) (same_symm h2) (same_symm h3)

/-- **Transfer from two disks to the sphere.** -/
theorem Gap2_of : CriticalFK.P1182.Gap2 := by
  intro hF hb hh _ _ hc hx hg hcc hl p q
  filter_upwards [ae_all_iff.2 (ball_ok hF hb hh hc hx hcc hl p q),
    P1182.Gap3_of hF hb hh hg p, P1182.Gap3_of hF hb hh hg q,
    ae_rep_height hF hb hh hg p, ae_rep_height hF hb hh hg q,
    (hh p).1.2.2, (hh q).1.2.2] with J hJ np nq bp bq vp vq
  have main : ∀ W V s t, Occurs (walls p J) W → Occurs (walls q J) V → pole ∉ W.side s →
      pole ∉ V.side t → 2 * heightGap ≤ |realSideMean J.rep W s - realSideMean J.rep V t| →
      (W.side s ⊆ V.side t → ∃ X u, DirectChild (walls q J) V t X ∧ W.side s ⊆ X.side u ∧
        X.side u ⊆ V.side t) ∧ ¬ ProperBoundaryComponent (W.side s) (V.side t) := by
    intro W V s t hW hV hs ht hgap
    obtain ⟨a, ha⟩ := exists_ball (np.1 W hW)
    obtain ⟨b, hb⟩ := exists_ball (nq.1 V hV)
    have hWn := ha _ (le_max_left a b)
    have hVn := hb _ (le_max_right a b)
    refine hJ (max a b) W V s t _ _ ⟨hW, hWn⟩ ⟨hV, hVn⟩ hs ht ?_ ?_ hgap
    · rw [P202.restrict_restrict le_top (side_le (vp.1 W hW).1 hWn hs)]
      exact bp W hW s hs
    · rw [P202.restrict_restrict le_top (side_le (vq.1 V hV).1 hVn ht)]
      exact bq V hV t ht
  exact ⟨fun W V s t hW hV hs ht hsub hgap => (main W V s t hW hV hs ht hgap).1 hsub,
    fun W V s t hW hV hs ht hgap => (main W V s t hW hV hs ht hgap).2⟩

end CriticalFK.P1310
