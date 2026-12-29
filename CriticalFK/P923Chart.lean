import CriticalFK.P923Base

/-! P923: the germ at `x` of the ordinary pair, read from two plane fields near `0`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P923
open MoT.S03F1 MoT.S11ZG MoT.Anc S10 P555

/-- The chart which moves the root to `x`. -/
abbrev tr (x : ℂ) : ℂ → ℂ := fun z => z - x

theorem conf_tr (x : ℂ) : MoT.Conf (tr x) (⊤ : Window) (⊤ : Window) := P342.conf_sub x fun _ _ => trivial

theorem conf_near (x : ℂ) (n : ℕ) :
    MoT.Conf (tr x) (S15.germWindow x n) (ballWin ⊤ (1 / ((n : ℝ) + 1))) :=
  P342.conf_sub x fun z hz => mem_ballWin_top.2 (by
    have h : z ∈ Metric.ball x (1 / ((n : ℝ) + 1)) := hz
    simpa [dist_eq_norm] using h)

/-- The plane field with its root moved to `x`. -/
def mv (x : ℂ) (h : PlaneField) : PlaneField := comp ⊤ (tr x) h

theorem measurable_mv (x : ℂ) : Measurable (mv x) := measurable_comp (conf_tr x)

theorem rest_mv (x : ℂ) (n : ℕ) (h : PlaneField) :
    restrictField (S15.germWindow x n) (mv x h) =
      comp (S15.germWindow x n) (tr x) (near (1 / ((n : ℝ) + 1)) h) := by
  refine (Lib.N21_2.restrictField_pullAdd le_top (conf_tr x).diff (conf_tr x).inj (conf_tr x).maps
    continuousOn_const h).trans ?_
  exact (MoT.S03S2.comp_rest (conf_near x n) (ballWin_le ⊤ _) h).symm

/-- The pair at `x` with constant heights `c` and `d`. -/
def psi (x : ℂ) (c d : ℝ) (p : PlaneField × PlaneField) : FieldPair :=
  (shift (mv x p.1) c, reduceField commonPeriod (shift (mv x p.2) d))

/-- What is read near `x`, from what is seen near `0`. -/
def loc (x : ℂ) (n : ℕ) (q : Fld (ballWin ⊤ (1 / ((n : ℝ) + 1))) × Fld (ballWin ⊤ (1 / ((n : ℝ) + 1)))) :
    S15.LocalPair (S15.germWindow x n) :=
  (comp _ (tr x) q.1, reduceField commonPeriod (comp _ (tr x) q.2))

theorem measurable_loc (x : ℂ) (n : ℕ) : Measurable (loc x n) :=
  ((measurable_comp (conf_near x n)).comp measurable_fst).prodMk
    ((Lib.N21_2Fin.measurable_reduce _).comp ((measurable_comp (conf_near x n)).comp measurable_snd))

theorem local_reduce (V : Window) (h : PlaneField) :
    localField V (reduceField commonPeriod h) = reduceField commonPeriod (restrictField V h) :=
  Lib.N21_2.part_reduce commonPeriod_pos le_top (Lib.N25_2Pin.mass_unitTest (V := ⊤) ⟨0, trivial⟩) h

theorem pr_psi (x : ℂ) (n : ℕ) (c d : ℝ) (p : PlaneField × PlaneField) :
    pairRestriction x n (psi x c d p) =
      loc x n (shift (near (1 / ((n : ℝ) + 1)) p.1) c, shift (near (1 / ((n : ℝ) + 1)) p.2) d) := by
  unfold pairRestriction psi loc
  simp only
  rw [local_reduce, P50.restrict_shift le_top, P50.restrict_shift le_top, rest_mv, rest_mv,
    P53.comp_shift (conf_near x n), P53.comp_shift (conf_near x n)]

theorem measurable_psi (x : ℂ) :
    Measurable fun q : (PlaneField × PlaneField) × (ℝ × ℝ) => psi x q.2.1 q.2.2 q.1 := by
  have mS : Measurable fun p : PlaneField × ℝ => shift p.1 p.2 := Lib.N25_2.measurable_shiftMap
  exact (mS.comp (((measurable_mv x).comp measurable_fst.fst).prodMk measurable_snd.fst)).prodMk
    ((Lib.N21_2Fin.measurable_reduce _).comp
      (mS.comp (((measurable_mv x).comp measurable_fst.snd).prodMk measurable_snd.snd)))

/-! ### Germ events -/

abbrev lo (x : ℂ) (n : ℕ) : MeasurableSpace FieldPair := S15.restrictionSigma (pairRestriction x n)

theorem measurable_pr (x : ℂ) (n : ℕ) : Measurable (pairRestriction x n) :=
  ((Lib.N2_3R.measurable_restrictField le_top).comp measurable_fst).prodMk
    ((P200.Aux.measurable_part _).comp measurable_snd)

theorem lo_le (x : ℂ) (n : ℕ) : lo x n ≤ (inferInstance : MeasurableSpace FieldPair) :=
  (measurable_pr x n).comap_le

theorem lo_anti (x : ℂ) : Antitone (lo x) := by
  intro m n h
  have hW : S15.germWindow x n ≤ S15.germWindow x m :=
    Metric.ball_subset_ball (Nat.one_div_le_one_div h)
  obtain ⟨f, hf, e⟩ := Lib.N25_7Fin.part_part (r := commonPeriod) hW
  have h2 : pairRestriction x n = (fun q : S15.LocalPair (S15.germWindow x m) =>
      ((restrictField (S15.germWindow x n) q.1, f q.2) : S15.LocalPair (S15.germWindow x n))) ∘
        pairRestriction x m := by
    funext F
    exact Prod.ext (Lib.N21_2.restrictField_trans hW le_top F.1).symm (e F.2)
  have h3 : Measurable (fun q : S15.LocalPair (S15.germWindow x m) =>
      ((restrictField (S15.germWindow x n) q.1, f q.2) : S15.LocalPair (S15.germWindow x n))) :=
    ((Lib.N2_3R.measurable_restrictField hW).comp measurable_fst).prodMk (hf.comp measurable_snd)
  change MeasurableSpace.comap _ _ ≤ MeasurableSpace.comap _ _
  rw [h2, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono h3.comap_le

end CriticalFK.P923
