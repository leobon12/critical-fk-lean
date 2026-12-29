import CriticalFK.P1023Defs
import CriticalFK.P38CommonCellCoupling

/-! Quantitative consequences of the actual P801 input. These estimates
retain exact disk marginals; the Markov success flag is not conditioned on. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1023
open S10 P801

theorem field_marginal (hF : S43.U6_1a) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Window} {c : ℝ} {h : Ω → Fld U} {T : Ω → Hierarchy}
    (hh : HasFullGibbsLaw P U c h T) : P.map h = gffLaw U (fun _ => c) := by
  have he : P.map (fun ω => (h ω, T ω)) = fullGibbsLaw U c := hh.2.2
  calc
    P.map h = (P.map (fun ω => (h ω, T ω))).map Prod.fst :=
      (Measure.map_map measurable_fst (hh.1.prodMk hh.2.1)).symm
    _ = (fullGibbsLaw U c).map Prod.fst := congrArg (fun μ => μ.map Prod.fst) he
    _ = gffLaw U (fun _ => c) := fullGibbsLaw_field hF U c

theorem aligned_unsigned {U V O : Window} {h : Fld U} {k : Fld V}
    (a : AlignedRealLift U V O h k) :
    reduceField P38.unsignedPeriod (restrictField O h) =
      reduceField P38.unsignedPeriod (restrictField O k) := by
  apply Lib.N21_2Fin.reduce_eq_iff.mpr
  refine ⟨2 * a.shift, ?_⟩
  change restrictField O k =
    P38.fieldHeightEquiv O (((2 * a.shift : ℤ) : ℝ) * P38.unsignedPeriod)
      (restrictField O h)
  have he : (((2 * a.shift : ℤ) : ℝ) * P38.unsignedPeriod) =
      (a.shift : ℝ) * commonPeriod := by
    rw [P38.commonPeriod_eq_double]
    push_cast
    ring
  rw [he]
  exact a.eq

/-- Exact local multiplicity coupling for every pair of sufficiently large
integer disks. This uses only the first half of DiskStabilization. -/
theorem integer_local_coupling (hF : S43.U6_1a) (h : StableDiskCouplings)
    (r ε : ℝ) (hr : 0 < r) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ R T : ℕ, N ≤ R → N ≤ T →
      ∃ P : ProbabilityMeasure (ST3.LoopCollection × ST3.LoopCollection),
        (P : Measure (ST3.LoopCollection × ST3.LoopCollection)).map Prod.fst =
          (P38.s43ExhaustionLaw hF R : Measure ST3.LoopCollection) ∧
        (P : Measure (ST3.LoopCollection × ST3.LoopCollection)).map Prod.snd =
          (P38.s43ExhaustionLaw hF T : Measure ST3.LoopCollection) ∧
        (P : Measure (ST3.LoopCollection × ST3.LoopCollection)) {x | ∃ a : ST3.NonconstantLoop,
          a.val.trace ⊆ S43.disk r ∧ x.1.multiplicity a ≠ x.2.multiplicity a} ≤
            ENNReal.ofReal ε := by
  obtain ⟨n, N, _, hnN, hc⟩ := h false r (ε / 2) hr (by positivity)
  refine ⟨N, ?_⟩
  intro R T hR hT
  obtain ⟨P, flags, G, hP, hG, hcell⟩ := hc R T hR hT false false
  letI : MeasurableSpace (Fld (P203.fieldBall R) × Fld (P203.fieldBall T)) :=
    Prod.instMeasurableSpace
  have hz : P203.diskBoundary false false = 0 := by
    simp [P203.diskBoundary, integerHeight]
  simp only [hz] at hP hcell
  letI : IsProbabilityMeasure P := hP.probability
  let Q : ProbabilityMeasure (Fld (P203.fieldBall R) × Fld (P203.fieldBall T)) :=
    ⟨P, inferInstance⟩
  have hl := field_marginal hF hP.left
  have hr' := field_marginal hF hP.right
  have hbad : P {x | reduceField P38.unsignedPeriod
      (restrictField (P203.fieldBall n) x.1) ≠
      reduceField P38.unsignedPeriod (restrictField (P203.fieldBall n) x.2)} ≤
      ENNReal.ofReal (ε / 2) := by
    apply le_trans (measure_mono_ae ?_) hG
    filter_upwards [hP.aligned] with x hx hne hgood
    exact hne (aligned_unsigned (hx hgood).some)
  obtain ⟨L, hleft, hright, herr⟩ := P38.exists_loop_coupling_of_commonCell hF
    (P203.fieldBall_boundedDisk R) (P203.fieldBall_boundedDisk T)
    (P203.fieldBall_mono (hnN.le.trans hR))
    (P203.fieldBall_mono (hnN.le.trans hT)) r Q hl hr'
  have he (k : ℕ) : P203.fieldBall k = P38.roundWindow ((k : ℝ) + 1) := by
    apply TopologicalSpace.Opens.ext
    exact P203.points_fieldBall k
  have hlaw (k : ℕ) :
      P38.s43DiskLaw hF (P203.fieldBall k) (P203.fieldBall_boundedDisk k) =
        P38.s43ExhaustionLaw hF k := by
    unfold P38.s43ExhaustionLaw
    congr 1
    exact he k
  rw [hlaw R] at hleft
  rw [hlaw T] at hright
  refine ⟨L, hleft, hright, herr.trans ?_⟩
  calc
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
      add_le_add hbad hcell
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-- The surrounding common cell is a nonroot cell: the buffer is strictly
smaller than the outer disk. This excludes the otherwise vacuous root. -/
theorem commonSignedCell_annular {r c d : ℝ} {n R T : ℕ} (hnR : n < R)
    {k : Fld (P203.fieldBall R)} {l : Fld (P203.fieldBall T)}
    (h : P203.CommonSignedCell r (P203.fieldBall n) (P203.fieldBall R)
      (P203.fieldBall T) c d k l) :
    P38.AnnularCell (P203.fieldBall R) c k 0 r ((n : ℝ) + 1) := by
  obtain ⟨s, t, hs, _, _, hi, ho⟩ := h
  refine ⟨s, ?_, hs, hi, ?_⟩
  rotate_left
  · simpa only [P203.points_fieldBall] using
      (show points (P38.nodeState (P203.fieldBall R) c k s).1 ⊆
        points (P203.fieldBall n) from ho)
  intro he
  subst s
  change P203.fieldBall R ≤ P203.fieldBall n at ho
  have hnR' : (n : ℝ) < (R : ℝ) := by exact_mod_cast hnR
  have hz : ((n : ℝ) + 1 : ℂ) ∈ points (P203.fieldBall R) := by
    simp only [P203.points_fieldBall, Metric.mem_ball, dist_zero_right,
      ← Complex.ofReal_add, ← Complex.ofReal_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
    linarith
  have hz' := ho hz
  change ((n : ℝ) + 1 : ℂ) ∈ points (P203.fieldBall n) at hz'
  rw [P203.points_fieldBall] at hz'
  simp only [Metric.mem_ball, dist_zero_right, ← Complex.ofReal_add,
    ← Complex.ofReal_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1), lt_self_iff_false] at hz'

/-- Integer-radius annular tightness, with the buffer fixed before R.
Both phases and both parities remain available for the signed construction. -/
theorem integer_annular_bound (hF : S43.U6_1a) (h : StableDiskCouplings)
    (p : Bool) (r ε : ℝ) (hr : 0 < r) (hε : 0 < ε) :
    ∃ n N : ℕ, r < (n : ℝ) + 1 ∧ n < N ∧ ∀ R : ℕ, N ≤ R → ∀ e : Bool,
      (gffLaw (P203.fieldBall R) (fun _ => P203.diskBoundary p e))
        {k | ¬ P38.AnnularCell (P203.fieldBall R) (P203.diskBoundary p e)
          k 0 r ((n : ℝ) + 1)} ≤ ENNReal.ofReal ε := by
  obtain ⟨n, N, hrn, hnN, hc⟩ := h p r ε hr hε
  refine ⟨n, N, hrn, hnN, ?_⟩
  intro R hR e
  obtain ⟨P, flags, G, hP, _, herr⟩ := hc R R hR hR e e
  letI : MeasurableSpace (Fld (P203.fieldBall R) × Fld (P203.fieldBall R)) :=
    Prod.instMeasurableSpace
  have hm : MeasurableSet {k : Fld (P203.fieldBall R) |
      ¬ P38.AnnularCell (P203.fieldBall R) (P203.diskBoundary p e)
        k 0 r ((n : ℝ) + 1)} :=
    ((measurable_const.prodMk measurable_id)
      (P38.measurableSet_annularCell hF.1 _ 0 r ((n : ℝ) + 1))).compl
  rw [← field_marginal hF hP.left, Measure.map_apply measurable_fst hm]
  apply le_trans (measure_mono ?_) herr
  intro x hx hs
  exact hx (commonSignedCell_annular (hnN.trans_le hR) hs)

#print axioms integer_local_coupling
#print axioms integer_annular_bound

end CriticalFK.P1023
