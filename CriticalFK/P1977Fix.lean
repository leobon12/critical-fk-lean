import CriticalFK.P1977Rel
import CriticalFK.P223InvSweep
import CriticalFK.P221FanInput

/-! P1977, part 6: **one fixed chart.** For almost every free field k of the disk and every field T of D which the chart reads as `k + m`, the first two half-layers of k
and of T correspond (`fixed_ae`). First layer: `cell_step` in the disk. Second layer: `cell_step` in the cells, by the conditional law (`P212.up`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open MoT hiding Q
open scoped ENNReal Classical
namespace CriticalFK.P1977
open S10 S11 P223 P227

variable {q : QuantumChart} {D : Window}

theorem img_disk (h : Fits q D) : img q dWin = D := by
  apply TopologicalSpace.Opens.ext
  show points (img q dWin) = points D
  rw [points_img h]
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩; exact (P231.coord_into h).maps hz.2
  · intro hy
    obtain ⟨a, b⟩ := back_spec h hy
    exact ⟨_, ⟨mem_dWin.2 (off_D a), a⟩, b⟩

theorem measurable_img (h : Fits q D) : Measurable (img q) := by
  refine P201.meas_win_iff fun n => ?_
  have hO : IsOpen (points (offPole q) ∩ q.coord ⁻¹' (P201.bl n : Set ℂ)) :=
    (P231.coord_into h).diff.continuousOn.isOpen_inter_preimage (offPole q).isOpen (P201.bl n).isOpen
  have e : {C : Window | (P201.bl n : Set ℂ) ⊆ points (img q C)} =
      {C : Window | (P201.bl n : Set ℂ) ⊆ points D ∧ points (offPole q) ∩ q.coord ⁻¹' (P201.bl n : Set ℂ) ⊆ points C} := by
    ext C
    constructor
    · exact fun hC => ⟨fun y hy => img_le h (hC hy), fun z hz => (img_iff h hz.1).1 (hC hz.2)⟩
    · rintro ⟨h1, h2⟩ y hy
      obtain ⟨a, b⟩ := back_spec h (h1 hy)
      rw [← b]
      refine (img_iff h a).2 (h2 ⟨a, ?_⟩)
      show q.coord (q.inverse (pt y)) ∈ (P201.bl n : Set ℂ)
      rw [b]; exact hy
  rw [e]
  exact (MeasurableSet.const _).inter (P201.meas_sub hO)

/-- The field of the domain which the chart reads as k. -/
def field (h : Fits q D) (k : Fld dWin) : Fld D :=
  P212.pull (SupercriticalConformalCovariance.Reversal.inverse_conformal (coord_bij h)) (restrictField (offPole q) k)

theorem offPole_le : offPole q ≤ dWin := fun _ hz => mem_dWin.2 (off_D hz)

theorem field_eq (h : Fits q D) {T : Fld D} {k : Fld dWin} (hs : Seen q T k) : field h k = T := by
  unfold field
  rw [hs, ← pull_chg (coord_bij h)]
  exact P212.pull_pull _ (coord_bij h) (fun z hz => (coord_bij h).2.invOn_invFunOn.2 hz) T

theorem field_seen (h : Fits q D) (k : Fld dWin) : Seen q (field h k) k := by
  unfold Seen field
  rw [← pull_chg (coord_bij h)]
  exact (P212.pull_pull (coord_bij h) _ (fun z hz => (coord_bij h).2.invOn_invFunOn.1 hz) _).symm

theorem measurable_field (h : Fits q D) : Measurable (field h) :=
  (P212.measurable_pull _).comp (P201.res_meas offPole_le)

/-- The reading in a part of the disk. -/
theorem seen_part (h : Fits q D) {T : Fld D} {k : Fld dWin} {c : ℝ} (hs : Seen q T (shift k c)) {C : Window} (hC : C ≤ dWin) :
    restrictField (C ⊓ offPole q) (shift (restrictField C k) c) = chg 0 (C ⊓ offPole q) q.coord (restrictField (img q C) T) := by
  have hc := P231.coord_into h
  have cq : Conf q.coord (C ⊓ offPole q) (img q C) :=
    ⟨hc.diff.mono inter_subset_right, hc.inj.mono inter_subset_right, fun z hz => (img_iff h hz.2).2 hz.1⟩
  rw [← P50.restrict_shift hC, S03S2.rest_rest inf_le_left hC, S03S2.chg_rest 0 cq (img_le h), ← S03S2.rest_chg 0 hc inf_le_right, ← hs,
    S03S2.rest_rest inf_le_right offPole_le]

theorem half_tv (h1 : U6_1a) : TwoValuedMap dWin ((0:ℝ) * heightGap) heightGap heightGap (halfLayer dWin 0) :=
  (h1.2.1 dWin disk_dirichlet _ _ _ heightGap_pos heightGap_pos (by linarith)).1

/-- The rim of the disk lies in the trace, and the pole is not on the trace. -/
theorem pole_off (h1 : U6_1a) (h : Tame q D) : ∀ᵐ k ∂gffLaw dWin (fun _ => (0:ℝ) * heightGap),
    ∀ z ∈ (halfLayer dWin 0 k).trace, q.embed z ≠ pole := by
  have hH := half_tv h1
  have hr : Measurable fun T : Fld dWin => (T, halfLayer dWin 0 T) := measurable_id.prodMk hH.1
  have hg := (P212.map_spec hH).1
  by_cases hp : ∃ p ∈ IGBlueprint.D, q.embed p = pole
  · obtain ⟨p, hp, e⟩ := hp
    have h2 := P214.trace_null P214.adm_disk (P202.ne_univ_of_dirichlet disk_dirichlet) hH.2 (mem_dWin.2 hp)
    have h3 : ∀ᵐ x ∂((gffLaw dWin fun _ => (0:ℝ) * heightGap).map fun T => (T, halfLayer dWin 0 T)), p ∉ x.2.trace :=
      measure_eq_zero_iff_ae_notMem.1 h2
    filter_upwards [ae_of_ae_map hr.aemeasurable h3, hg] with k k1 k2 z hz ez
    have hz2 : z ∈ closure IGBlueprint.D := by have := k2.1.2.1 hz; rwa [P212.pD] at this
    exact k1 (h.fits.2 hz2 (subset_closure hp) (ez.trans e.symm) ▸ hz)
  · filter_upwards [hg] with k k2 z hz ez
    have hz2 : z ∈ closure IGBlueprint.D := by have := k2.1.2.1 hz; rwa [P212.pD] at this
    have h3 : ‖z‖ ≤ 1 := mem_cB.1 hz2
    rcases h3.lt_or_eq with h4 | h4
    · exact hp ⟨z, by show z ∈ Metric.ball (0:ℂ) 1; rwa [mem_ball_zero_iff], ez⟩
    · exact h.rim z h4 ez

/-- **The first layer.** -/
theorem first_ae (h1 : U6_1a) (h : Tame q D) (m : ℝ) : ∀ᵐ k ∂gffLaw dWin (fun _ => (0:ℝ) * heightGap),
    ∀ T : Fld D, Seen q T (shift k (m * heightGap)) → Rel q dWin D (halfLayer dWin 0 k) (halfLayer D m T) (m * heightGap) := by
  have hp : ∀ z ∈ frontier (points dWin), q.embed z ≠ pole := fun z hz => by
    refine h.rim z ?_
    rw [P212.pD] at hz
    have := frontier_ball (0:ℂ) one_ne_zero ▸ hz
    exact mem_sphere_zero_iff_norm.1 this
  have a := cell_step h1 h round_isJordanWindow le_rfl hp 0 m
  have e := img_disk h.fits
  rw [zero_add] at a
  generalize img q dWin = E at a e
  subst e
  filter_upwards [a] with k hk T hT
  refine hk T ?_
  have e2 : dWin ⊓ offPole q = offPole q := inf_eq_right.2 offPole_le
  rw [e2]; exact hT

/-- **One fixed chart.** -/
theorem fixed_ae (h1 : U6_1a) (h : Tame q D) (m : ℝ) :
    ∀ᵐ k ∂gffLaw dWin (fun _ => (0:ℝ) * heightGap), ∀ T : Fld D, Seen q T (shift k (m * heightGap)) → GoodM q D m k T := by
  have hg := heightGap_pos
  have hH := half_tv h1
  have hs := P214.famMeas_of h1
  have hP := P202.isProbability_gff P214.adm_disk ((0:ℝ) * heightGap)
  let F : Fld dWin → Fld D := fun k => field h.fits (shift k (m * heightGap))
  have mF : Measurable F := (measurable_field h.fits).comp (P211.meas_shift _)
  have key : ∀ i, ∀ᵐ k ∂gffLaw dWin (fun _ => (0:ℝ) * heightGap), CellIndex dWin (halfLayer dWin 0 k) i →
      RelM q (cell dWin (halfLayer dWin 0 k) i) (img q (cell dWin (halfLayer dWin 0 k) i)) (sub dWin 0 k i)
        (halfLayer (img q (cell dWin (halfLayer dWin 0 k) i)) ((halfLayer dWin 0 k).label i / heightGap + m)
          (restrictField (img q (cell dWin (halfLayer dWin 0 k) i)) (F k))) (m * heightGap) := by
    intro i
    refine P212.up (gffLaw dWin fun _ => (0:ℝ) * heightGap) hH.1 (p := fun A k => CellIndex dWin A i →
      RelM q (cell dWin A i) (img q (cell dWin A i)) (halfLayer (cell dWin A i) (A.label i / heightGap) (restrictField (cell dWin A i) k))
        (halfLayer (img q (cell dWin A i)) (A.label i / heightGap + m) (restrictField (img q (cell dWin A i)) (F k))) (m * heightGap)) ?_ ?_
    · have m1 := (measurable_fst : Measurable (Prod.fst : Layer × Fld dWin → Layer)) (P214.measurableSet_indexAt dWin i)
      have mc : Measurable fun p : Layer × Fld dWin => cell dWin p.1 i := (P214.measurable_cellAt dWin i).comp measurable_fst
      have ml : Measurable fun p : Layer × Fld dWin => p.1.label i / heightGap := ((P202.measurable_label_apply i).comp measurable_fst).div_const _
      have mi := (measurable_img h.fits).comp mc
      have L1 := P214.meas_layer hs mc ml measurable_snd fun p => P202.cell_le' dWin p.1 i
      have L2 := P214.meas_layer hs mi (ml.add_const m) (mF.comp measurable_snd) fun p => img_le h.fits
      exact P212.meas_imp m1 (meas_relM (q := fun _ => q) measurable_const mc mi L1 L2 _)
    · filter_upwards [P212.ae_cells disk_dirichlet hH, P212.jordan_cells P221.L6_5_closed dWin round_isJordanWindow 0, (P212.map_spec hH).1, pole_off h1 h]
        with S hS hJ hG hpo
      by_cases hi : CellIndex dWin (halfLayer dWin 0 S) i
      · obtain ⟨-, -, a3⟩ := hS i hi
        have hle := P202.cell_le' dWin (halfLayer dWin 0 S) i
        have a4 := cell_step h1 h (hJ i hi) hle (fun z hz => hpo z (P211.frontier_cell hG.1.1 i hz)) ((halfLayer dWin 0 S).label i / heightGap) m
        rw [div_mul_cancel₀ _ hg.ne', ← a3] at a4
        refine (ae_of_ae_map (P201.res_meas hle).aemeasurable a4).mono fun k hk _ => (relM_iff h.fits).2 (hk _ ?_)
        exact seen_part h.fits (field_seen h.fits _) hle
      · exact ae_of_all _ fun T h => absurd h hi
  filter_upwards [ae_all_iff.2 key, first_ae h1 h m] with k hk hf T hT
  have e : F k = T := field_eq h.fits hT
  have r := hf T hT
  refine ⟨(relM_iff h.fits).2 r, fun i j hi hj ⟨l, l1, l2, l3, l4⟩ => ?_⟩
  have b := hk i hi
  obtain ⟨c1, c2⟩ := cell_at h.fits le_rfl le_rfl r l1 (mem_off.2 ⟨l2, l3⟩) l4
  rw [image_eq (P202.cell_le' _ _ _), ← points_img h.fits] at c1
  have c1 : img q (cell dWin (halfLayer dWin 0 k) i) = cell D (halfLayer D m T) j := TopologicalSpace.Opens.ext c1.symm
  have c3 : (halfLayer dWin 0 k).label i / heightGap + m = (halfLayer D m T).label j / heightGap := by rw [mean_of c2]; ring
  rw [e, c1, c3] at b
  exact b
end CriticalFK.P1977
