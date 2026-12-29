import CriticalFK.F12MomentReduction
import MoT.S03A9AD

/-! A fixed packing of two disks, with its independent harmonic remainder.
All choices precede the parameter `γ`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set IGBlueprint MoT MoT.Anc
open LQGMetric
open MoT.Sk03
open InteractingSLE.GFF (IsHarmRep restrictDist)
open scoped ENNReal

namespace CriticalFK.P08

abbrev diskLaw := gffLaw (ballW 0 1) (fun _ => 0)
abbrev DiskField := Fld (ballW 0 1)

theorem disk_gff : GFF diskLaw id (fun _ => 0) :=
  Lib.N25_2.gff_gffLaw (zbAdmissible_of_isBounded Metric.isBounded_ball)
    locallyIntegrableOn_zero

theorem disk_mass_measurable (γ : ℝ) : Measurable (F12.normalizedDiskMass γ) :=
  (((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp
    ((S03A2M.choice_borel γ).1 _).1)).div_const _

/-- A joint coupling of two independent rescaled Dirichlet fields and
an independent measurable majorant of the harmonic parts. -/
theorem two_disk_decomposition :
    ∃ (Y : Fin 2 → DiskField → DiskField) (R : DiskField → DiskField)
      (E : DiskField → ℝ≥0∞),
      (∀ i, Measurable (Y i)) ∧ Measurable R ∧ Measurable E ∧
      (∀ i, diskLaw.map (Y i) = diskLaw) ∧
      IndepFun (Y 0) (Y 1) diskLaw ∧
      IndepFun (fun T => (Y 0 T, Y 1 T)) R diskLaw ∧
      (∫⁻ T, E (R T) ∂diskLaw) ≠ ⊤ ∧
      ∀ γ ∈ Ioo 0 2, ∀ᵐ T ∂diskLaw, ∀ M : ℝ, 0 ≤ M →
        E (R T) ≤ ENNReal.ofReal (Real.exp M) → ∀ i,
          ENNReal.ofReal (Real.exp (4 * Real.log (1 / 8) - 2 * M)) *
            F12.normalizedDiskMass γ (Y i T) ≤ F12.normalizedDiskMass γ T := by
  letI := F12.diskLaw_probability
  let B := ballW (0 : ℂ) 1
  let ζ : Fin 2 → ℂ := fun i => 0 + (((1 : ℝ) * S03A9A.off i : ℝ) : ℂ)
  have hB : Bornology.IsBounded (B : Set ℂ) := Metric.isBounded_ball
  obtain ⟨hζ, hd⟩ := S03A9A.geom (z := (0 : ℂ)) (r := (1 : ℝ))
    (by norm_num) (ζ := ζ) (fun _ => rfl)
  have hs : (0 : ℝ) < 1 / 8 := by norm_num
  have hsub : ∀ i, ballW (ζ i) (1 / 8) ≤ B := fun i =>
    Metric.ball_subset_ball' (by rw [hζ]; norm_num)
  let D : Fin 2 → Window := fun i => ballW (ζ i) (1 / 8)
  let V : Window := D 0 ⊔ D 1
  have hVB : V ≤ B := sup_le (hsub 0) (hsub 1)
  have hVb : Bornology.IsBounded (V : Set ℂ) := hB.subset hVB
  have hDV : ∀ i, D i ≤ V := by
    intro i
    fin_cases i
    exacts [le_sup_left, le_sup_right]
  have hVe : (V : Set ℂ) = (D 0 : Set ℂ) ∪ D 1 := rfl
  have hdD : Pairwise fun i j => Disjoint (D i : Set ℂ) (D j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hd
    · exact hd.symm
    · exact absurd rfl hij
  have hop : ∀ i, IsOpen ((V : Set ℂ) \ D i) := by
    intro i
    fin_cases i
    · have : (V : Set ℂ) \ D 0 = D 1 := by
        rw [hVe, union_sdiff_left]
        exact hd.symm.sdiff_eq_left
      exact this ▸ (D 1).isOpen
    · have : (V : Set ℂ) \ D 1 = D 0 := by
        rw [hVe, union_sdiff_right]
        exact hd.sdiff_eq_left
      exact this ▸ (D 0).isOpen
  have hh : IsZeroBoundaryGFF B id diskLaw := (S03S2.gff_iff_zb.1 disk_gff).2
  obtain ⟨G, hGm, hG⟩ := InteractingSLE.GFF.exists_markovMap hVB
    (zbAdmissible_of_isBounded hB)
  have hM := hG hh
  have hW := hM.isZeroBoundaryGFF
  let Z' : (i : Fin 2) → DiskField → Fld (D i) :=
    fun i T => restrictField (D i) (restrictDist V (G T))
  have hZ' : ∀ i, IsZeroBoundaryGFF (D i) (Z' i) diskLaw :=
    fun i => S03A9A.comp_zb' (hDV i) (hop i) hW
  have hZ'i := S03A9A.comp_indep hVb hDV hdD hop hW
  let c' : (i : Fin 2) → Fld (D i) → DiskField :=
    fun i => S03F1.comp B (S03A9A.sim 0 (ζ i) 1 (1 / 8))
  have hc'm : ∀ i, Measurable (c' i) :=
    fun i => S03F1.measurable_comp (S03A9A.sim_conf (by norm_num) hs)
  let Y : Fin 2 → DiskField → DiskField := fun i T => c' i (Z' i T)
  have hY : ∀ i, IsZeroBoundaryGFF B (Y i) diskLaw := fun i =>
    (S03S2.gff_iff_zb.1 (S03S2.comp_zb (S03A9A.sim_conf (by norm_num) hs)
      (S03A9A.sim_onto (by norm_num) hs)
      (S03S2.gff_iff_zb.2 ⟨inferInstance, hZ' i⟩))).2
  let K : Set ℂ := Metric.closedBall (ζ 0) ((1 / 8 : ℝ) / 2) ∪
    Metric.closedBall (ζ 1) ((1 / 8 : ℝ) / 2)
  have hKi : ∀ i, Metric.closedBall (ζ i) ((1 / 8 : ℝ) / 2) ⊆ K := by
    intro i
    fin_cases i
    exacts [subset_union_left, subset_union_right]
  have hKs : ∀ i, Metric.closedBall (ζ i) ((1 / 8 : ℝ) / 2) ⊆ D i :=
    fun i => Metric.closedBall_subset_ball (by norm_num)
  obtain ⟨E, hEm, hEf, hE⟩ := S03A9A.harm_sup hB hVB hh hM
    (K := K) ((isCompact_closedBall _ _).union (isCompact_closedBall _ _))
    (union_subset ((hKs 0).trans (hDV 0)) ((hKs 1).trans (hDV 1))) 1
  let R : DiskField → DiskField := fun T => T - G T
  have hRm : Measurable R := measurable_distOn_iff.2 fun φ =>
    (measurable_distOn_apply φ).sub ((measurable_distOn_apply φ).comp hGm)
  refine ⟨Y, R, E, fun i => (hY i).measurable, hRm, hEm,
    fun i => ?_, ?_, ?_, hEf, ?_⟩
  · exact Lib.N25_2.map_eq_gffLaw_zero (zbAdmissible_of_isBounded hB) (hY i)
  · exact (hZ'i.indepFun (show (0 : Fin 2) ≠ 1 by decide)).comp (hc'm 0) (hc'm 1)
  · have hm : ∀ i, Measurable fun T : DiskField =>
        c' i (restrictField (D i) (restrictDist V T)) := fun i =>
      (hc'm i).comp ((Lib.N2_3R.measurable_restrictField (hDV i)).comp
        (InteractingSLE.GFF.measurable_restrictDist V))
    exact hM.indepFun.comp ((hm 0).prodMk (hm 1)) measurable_id
  · intro γ hγ
    have hZarea : ∀ᵐ T ∂diskLaw, ∀ i, AreaGood γ (Z' i T) :=
      ae_all_iff.2 fun i => S03A9A.ae_area hγ
        (S03S2.gff_iff_zb.2 ⟨inferInstance, hZ' i⟩)
    filter_upwards [hE, hM.ae_harmonic, S03A9A.ae_area hγ disk_gff, hZarea]
      with T hET ⟨g, hg, hgφ⟩ hTA hZA
    intro M hM0 hEM i
    have hgc : ContinuousOn g (Metric.ball (ζ i) (1 / 8)) :=
      fun w hw => (hg w (hDV i hw)).1.continuousAt.continuousWithinAt
    have h4 : restrictField (D i) T = Z' i T + regular (D i) g := by
      have e : restrictField V T = restrictDist V (G T) + regular V g := by
        rw [← S03F2.eq_regular hgφ, ← Lib.N25_2.restrictField_eq hVB,
          ← Lib.N25_2.restrictField_eq hVB, ← S03S2.rest_add hVB]
        congr 1
        exact (add_sub_cancel (G T) T).symm
      rw [← S03S2.rest_rest (hDV i) hVB, e, S03S2.rest_add (hDV i)]
      congr 1
      exact S03S2.rest_reg (hDV i)
        (S03S2.loc_cont fun w hw => (hg w hw).1.continuousAt.continuousWithinAt)
    have hsup : ∀ w ∈ Metric.closedBall (ζ i) ((1 / 8 : ℝ) / 2), |g w| ≤ M := by
      intro w hw
      have h := (hET g ⟨hg, hgφ⟩ w (hKi i hw)).trans hEM
      simp only [one_mul] at h
      exact Real.exp_le_exp.1 ((ENNReal.ofReal_le_ofReal_iff (Real.exp_pos M).le).1 h)
    have hl := S03A9A.low_area hγ (r := 1) (by norm_num) hs (hsub i)
      (Metric.ball_subset_ball' (by rw [hζ]; norm_num)) hTA (hZA i) hgc h4 hsup
    have hscale : Real.exp (4 * Real.log (1 / 8) - 2 * M) ≤
        Real.exp (γ * (MoT.Q γ * Real.log ((1 / 8) / 1))) * Real.exp (-γ * M) := by
      rw [← Real.exp_add, Real.exp_le_exp, div_one]
      have hq : γ * MoT.Q γ = 2 + γ ^ 2 / 2 := by
        unfold MoT.Q QuantumZipper.Qc
        field_simp [hγ.1.ne']
        <;> ring
      have hlog : Real.log (1 / 8 : ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
      have hsq : γ ^ 2 ≤ 4 := by nlinarith [hγ.1, hγ.2]
      have hscale := mul_le_mul_of_nonpos_right (show 2 + γ ^ 2 / 2 ≤ 4 by linarith) hlog
      have hgM := mul_le_mul_of_nonneg_right hγ.2.le hM0
      rw [← mul_assoc, hq]
      linarith
    have hmass := (mul_le_mul' (ENNReal.ofReal_le_ofReal hscale)
      (le_rfl : qArea γ (Y i T) (Metric.ball 0 (1 / 2 : ℝ)) ≤ _)).trans hl
    change _ * (_ / _) ≤ _ / _
    rw [← mul_div_assoc]
    exact ENNReal.div_le_div_right hmass _

end CriticalFK.P08
