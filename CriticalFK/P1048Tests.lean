import CriticalFK.P291Good
import CriticalFK.P88Canon
import MoT.S03A2M
import LQGMetric.Field.StandardBorelDist

/-! P1048, part 1: genuine critical convergence on a flat edge is a Borel property of the field.
The uniform test estimate quantifies over uncountably many tests, places and sizes; on each compact
set the tests form a second countable space on which every field is continuous. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical Distributions

namespace CriticalFK.P1048

/-- An arbitrary family of bounds on tests is a Borel event. -/
theorem measurable_bounds (U : Window) (S : Set (Test U × ℝ)) :
    MeasurableSet {h : Fld U | ∀ p ∈ S, |h p.1| ≤ p.2} := by
  let ι (n : ℕ) := TestFunction.ofSupportedIn (F := ℝ) (n := ⊤) (LQGMetric.exhaustK_subset U n)
  let T (n : ℕ) : Set (𝓓^{⊤}_{LQGMetric.exhaustK U n}(ℂ, ℝ) × ℝ) := {q | (ι n q.1, q.2) ∈ S}
  have hc (n : ℕ) (h : Fld U) : Continuous fun χ => h (ι n χ) :=
    (map_continuous h).comp
      (TestFunction.ofSupportedInCLM ℝ (LQGMetric.exhaustK_subset U n)).continuous
  choose D hD hd using fun n => TopologicalSpace.exists_countable_dense (T n)
  have he : {h : Fld U | ∀ p ∈ S, |h p.1| ≤ p.2} =
      ⋂ n, ⋂ q ∈ D n, {h : Fld U | |h (ι n q.val.1)| ≤ q.val.2} := by
    ext h
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · intro H n q _
      exact H _ q.property
    · rintro H ⟨φ, c⟩ hp
      obtain ⟨n, hn⟩ := LQGMetric.exists_exhaustK_superset U
        φ.hasCompactSupport.isCompact φ.tsupport_subset
      let ψ : 𝓓^{⊤}_{LQGMetric.exhaustK U n}(ℂ, ℝ) :=
        ⟨φ, φ.contDiff, fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hn h)⟩
      have hψ : ι n ψ = φ := by ext; rfl
      have hcl : IsClosed {q : T n | |h (ι n q.val.1)| ≤ q.val.2} :=
        isClosed_le ((hc n h).comp (continuous_fst.comp continuous_subtype_val)).abs
          (continuous_snd.comp continuous_subtype_val)
      have hall := hcl.closure_subset_iff.2 (fun q hq => H n q hq : D n ⊆ _)
      have hm : (ψ, c) ∈ T n := by
        change (ι n ψ, c) ∈ S
        rw [hψ]; exact hp
      have := hall ((hd n) ⟨(ψ, c), hm⟩)
      change |h (ι n ψ)| ≤ c at this
      rwa [hψ] at this
  rw [he]
  exact MeasurableSet.iInter fun n => MeasurableSet.biInter (hD n) fun q _ =>
    measurableSet_le (LQGMetric.measurable_distOn_apply _).abs measurable_const

theorem measurable_unif (V W : Window) : MeasurableSet {h : Fld V | S03A3.UnifTest W h} := by
  let S (C : ℕ) : Set (Test V × ℝ) := {p | ∃ (z : ℂ) (r A : ℝ), 0 < r ∧
    Metric.ball z (2 * r) ⊆ points W ∧ S03A3.IsBump z r A p.1 ∧
      p.2 = C * A * r ^ (3 / 2 : ℝ)}
  have he : {h : Fld V | S03A3.UnifTest W h} =
      ⋃ C, {h : Fld V | ∀ p ∈ S C, |h p.1| ≤ p.2} := by
    ext h
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨C, -, H⟩
      obtain ⟨n, hn⟩ := exists_nat_ge C
      refine ⟨n, ?_⟩
      rintro ⟨ψ, c⟩ ⟨z, r, A, hr, hb, hψ, rfl⟩
      have hA : 0 ≤ A := (abs_nonneg _).trans (hψ.bdd z)
      refine (H ψ z r A hr hb hψ).trans ?_
      have hr' : 0 ≤ r ^ (3 / 2 : ℝ) := Real.rpow_nonneg hr.le _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn hA) hr'
    · rintro ⟨n, H⟩
      exact ⟨n, Nat.cast_nonneg _, fun ψ z r A hr hb hψ =>
        H (ψ, _) ⟨z, r, A, hr, hb, hψ, rfl⟩⟩
  rw [he]
  exact MeasurableSet.iUnion fun C => measurable_bounds V (S C)

/-- A rational half-disk on which the uniform estimate holds. -/
def Cell {U : Window} (h : Fld U) (q : ℚ × ℚ) : Prop :=
  halfBallW q.1 q.2 ≤ U ∧ S03A3.UnifTest (ballW (q.1 : ℝ) q.2) (restrictField (halfBallW q.1 q.2) h)

theorem measurable_cell (U : Window) (q : ℚ × ℚ) : MeasurableSet {h : Fld U | Cell h q} := by
  by_cases hU : halfBallW q.1 q.2 ≤ U
  · have h1 := (measurable_unif (halfBallW q.1 q.2) (ballW (q.1 : ℝ) q.2)).preimage
      (Lib.N2_3R.measurable_restrictField hU)
    convert h1 using 1
    ext h
    exact and_iff_right hU
  · simp only [Cell, hU, false_and, ofPred_false, MeasurableSet.empty]

theorem real_ball {x y r s : ℝ} (h : |y - x| + s ≤ r) :
    Metric.ball (y : ℂ) s ⊆ Metric.ball (x : ℂ) r := by
  apply Metric.ball_subset_ball'
  rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  linarith

theorem edgeTest_iff {U : Window} {J : Set ℝ} (h : Fld U) : Sk03.EdgeTest J h ↔
    J ⊆ ⋃ q ∈ {q : ℚ × ℚ | Cell h q}, Ioo ((q.1 : ℝ) - q.2) (q.1 + q.2) := by
  constructor
  · intro H x hx
    obtain ⟨r, hr, hU, H1⟩ := H x hx
    obtain ⟨s, hs, hs'⟩ := exists_rat_btwn (show r / 4 < r / 2 by linarith)
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show x - r / 4 < x + r / 4 by linarith)
    have hb : Metric.ball ((q : ℝ) : ℂ) s ⊆ Metric.ball (x : ℂ) r := by
      apply real_ball
      have := abs_lt.2 ⟨by linarith, by linarith⟩ |>.le (a := |(q : ℝ) - x|) (b := r / 4)
      linarith
    have hh : halfBallW (q : ℝ) s ≤ halfBallW x r := S03A2M.half_mono hb
    refine mem_iUnion₂.2 ⟨(q, s), ⟨hh.trans hU, ?_⟩, ?_, ?_⟩
    · have h1 := S03A2M.unif_rest hh (S03A2M.ball_mono hb) H1
      rwa [S03S2.rest_rest hh hU] at h1
    · change (q : ℝ) - s < x; linarith
    · change x < (q : ℝ) + s; linarith
  · intro H x hx
    obtain ⟨q, ⟨hU, H1⟩, h1, h2⟩ := mem_iUnion₂.1 (H hx)
    let r := min (x - (q.1 - q.2)) (q.1 + q.2 - x)
    have hr : 0 < r := lt_min (by linarith) (by linarith)
    have hb : Metric.ball (x : ℂ) r ⊆ Metric.ball ((q.1 : ℝ) : ℂ) q.2 := by
      apply real_ball
      have a1 : r ≤ x - (q.1 - q.2) := min_le_left _ _
      have a2 : r ≤ q.1 + q.2 - x := min_le_right _ _
      have : |x - (q.1 : ℝ)| ≤ q.2 - r := abs_le.2 ⟨by linarith, by linarith⟩
      linarith
    have hh : halfBallW x r ≤ halfBallW q.1 q.2 := S03A2M.half_mono hb
    refine ⟨r, hr, hh.trans hU, ?_⟩
    have h1 := S03A2M.unif_rest hh (S03A2M.ball_mono hb) H1
    rwa [S03S2.rest_rest hh hU] at h1

theorem measurable_edgeTest {U : Window} {J : Set ℝ} (hJ : IsOpen J) :
    MeasurableSet {h : Fld U | Sk03.EdgeTest J h} := by
  obtain ⟨K, hK, -, hKJ⟩ := P88.cpt_line hJ
  have he : {h : Fld U | Sk03.EdgeTest J h} =
      ⋂ n, ⋃ (F : Finset (ℚ × ℚ)) (_ : K n ⊆ ⋃ q ∈ F, Ioo ((q.1 : ℝ) - q.2) (q.1 + q.2)),
        ⋂ q ∈ F, {h : Fld U | Cell h q} := by
    ext h
    simp only [mem_iInter, mem_iUnion, mem_ofPred_eq, edgeTest_iff]
    constructor
    · intro H n
      obtain ⟨t, ht, htf, hc⟩ := (hK n).1.elim_finite_subcover_image
        (fun q _ => isOpen_Ioo) ((hK n).2.trans H)
      refine ⟨htf.toFinset, ?_, fun q hq => ht (htf.mem_toFinset.1 hq)⟩
      simpa only [htf.mem_toFinset] using hc
    · intro H x hx
      rw [← hKJ] at hx
      obtain ⟨n, hn⟩ := mem_iUnion.1 hx
      obtain ⟨F, hF, hc⟩ := H n
      obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 (hF hn)
      exact mem_iUnion₂.2 ⟨q, hc q hq, hxq⟩
  rw [he]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun F => MeasurableSet.iUnion fun _ =>
    F.measurableSet_biInter fun q _ => measurable_cell U q

theorem ends_mono {M N n : ℝ} (h : M ≤ N) : S03A1B.ends M n ⊆ S03A1B.ends N n :=
  union_subset_union (Icc_subset_Icc (by linarith) (by linarith))
    (Icc_subset_Icc (by linarith) (by linarith))

theorem measurable_bands (γ : ℝ) {U : Window} {J : Set ℝ} (hJ : IsOpen J) :
    MeasurableSet {h : Fld U | ∀ (M : ℝ) (K : Set ℝ), IsCompact K → K ⊆ J →
      Tendsto (fun j : ℕ => ((2 : ℝ≥0∞) ^ j)⁻¹ * ∫⁻ s in S03A1B.ends M (2 ^ j),
        ∫⁻ x in K, ENNReal.ofReal (edgeDens γ h s x)) atTop (𝓝 0)} := by
  obtain ⟨K, hK, hmono, hKJ, hex⟩ : ∃ K : ℕ → Set ℝ, (∀ n, IsCompact (K n) ∧ K n ⊆ J) ∧
      Monotone K ∧ ⋃ n, K n = J ∧ ∀ L, IsCompact L → L ⊆ J → ∃ n, L ⊆ K n := by
    have : LocallyCompactSpace J := hJ.locallyCompactSpace
    let E := CompactExhaustion.choice J
    refine ⟨fun n => Subtype.val '' E n, fun n => ⟨(E.isCompact n).image continuous_subtype_val,
      by rintro _ ⟨x, -, rfl⟩; exact x.2⟩, fun m n h => image_mono (E.subset h), ?_, ?_⟩
    · rw [← image_iUnion, E.iUnion_eq, image_univ, Subtype.range_coe]
    · intro L hL hLJ
      have hc : IsCompact (Subtype.val ⁻¹' L : Set J) := by
        rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hLJ]; exact hL
      obtain ⟨n, hn⟩ := E.exists_superset_of_isCompact hc
      exact ⟨n, fun x hx => ⟨⟨x, hLJ hx⟩, hn hx, rfl⟩⟩
  let F (n : ℕ) (j : ℕ) (h : Fld U) : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ j)⁻¹ *
    ∫⁻ s in S03A1B.ends n (2 ^ j), ∫⁻ x in K n, ENNReal.ofReal (edgeDens γ h s x)
  have hF n j : Measurable (F n j) := by
    apply Measurable.const_mul
    have h1 : Measurable fun p : (Fld U × ℝ) × ℝ => ENNReal.ofReal (edgeDens γ p.1.1 p.1.2 p.2) := by
      have h2 := ((S03A2.edgeS γ).meas_D2 U).comp
        (show Measurable fun p : (Fld U × ℝ) × ℝ => ((p.1.1, p.2), p.1.2) by fun_prop)
      simp only [Function.comp_def, S03A2.edgeS_D] at h2
      exact h2.ennreal_ofReal
    exact (h1.lintegral_prod_right' (ν := volume.restrict (K n))).lintegral_prod_right'
      (ν := volume.restrict (S03A1B.ends n (2 ^ j)))
  have hT := MeasurableSet.iInter fun n =>
    measurableSet_tendsto (l := atTop) (𝓝 (0 : ℝ≥0∞)) (fun j => hF n j)
  convert hT using 1
  ext h
  simp only [mem_iInter, mem_ofPred_eq]
  constructor
  · intro H n
    exact H n (K n) (hK n).1 (hK n).2
  · intro H M L hL hLJ
    obtain ⟨m, hm⟩ := hex L hL hLJ
    obtain ⟨k, hk⟩ := exists_nat_ge M
    let n := max m k
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (H n)
      (fun _ => zero_le) fun j => ?_
    dsimp only [F]
    gcongr
    · exact ends_mono (hk.trans (by exact_mod_cast le_max_right m k))
    · exact hm.trans (hmono (le_max_left m k))

/-- Genuine critical convergence is Borel. -/
theorem measurable_cg {U : Window} {J : Set ℝ} (hJ : FlatEdge U J) :
    MeasurableSet {h : Fld U | P291.CG J h} := by
  have h1 (n : ℕ) := (S03A2M.edge_borel (P291.sq n) hJ).2
  have h2 := P62.Boundary.exists_limit_measurable hJ fun n => (P291.sq_mem n).2
  convert ((MeasurableSet.iInter h1).inter ((MeasurableSet.iInter fun n =>
    measurable_bands (U := U) (P291.sq n) hJ.1).inter (measurable_edgeTest (U := U) hJ.1))).inter h2
    using 1
  ext h
  simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
  exact ⟨fun H => ⟨⟨fun n => (H.good n).lim, fun n => (H.good n).bands, (H.good 0).test⟩, H.lim⟩,
    fun H => ⟨fun n => ⟨H.1.1 n, H.1.2.1 n, H.1.2.2⟩, H.2⟩⟩

end CriticalFK.P1048

#print axioms CriticalFK.P1048.measurable_cg
