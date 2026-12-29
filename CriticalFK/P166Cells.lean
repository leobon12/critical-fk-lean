import CriticalFK.P162Adapters
import CriticalFK.P165Coalesce
import CriticalFK.P165Coupling
import CriticalFK.P165Path
import CriticalFK.P142Enumeration
import GMCTilings.Skorokhod.Topology

/-! `S08.PreterminalJ1` through countably many tests. In every test the continuum path is
seen only through the number of a cell, and the discrete word through a finite prefix. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P166
open S08 F14

/-- `q` follows `p` up to time `T` within `η`. -/
def Near (T : ℝ≥0) (η : ℝ) (p q : VectorPath) : Prop :=
  ∃ l : ℝ≥0 ≃o ℝ≥0, (∀ t, |(l t : ℝ) - t| ≤ η) ∧ ∀ t ≤ T, dist (q (l t)) (p t) ≤ η

lemma near_nhds (T : ℝ≥0) {η : ℝ} (hη : 0 < η) (p : VectorPath) : {q | Near T η p q} ∈ 𝓝 p :=
  (GMCTilings.CadlagPath.tendsto_iff_forall_timeChange (F := 𝓝 p) (z := id)).1 tendsto_id η hη T

lemma dist_eval (p q : VectorPath) (s t : ℝ≥0) : dist (vectorEval p s) (vectorEval q t) ≤
    dist (p s) (q t) := by
  rw [Prod.dist_eq]
  exact max_le (PiLp.dist_apply_le (p s) (q t) 0) (PiLp.dist_apply_le (p s) (q t) 1)

/-- Countably many centres are enough. -/
lemma exists_centres (T : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    ∃ p : ℕ → VectorPath, ∀ q, ∃ i, q ∈ interior {q | Near T η (p i) q} := by
  obtain ⟨s, hs, hU⟩ := TopologicalSpace.countable_cover_nhds
    (f := fun p : VectorPath => interior {q | Near T η p q})
    fun p => interior_mem_nhds.2 (near_nhds T hη p)
  have hne : s.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.1 h] at hU
    have : (GMCTilings.stepPath 1 (fun _ => 0) : VectorPath) ∈ (∅ : Set VectorPath) := by
      rw [show (∅ : Set VectorPath) = univ by simpa using hU]; trivial
    exact this
  obtain ⟨p, hp⟩ := hs.exists_eq_range hne
  refine ⟨p, fun q => ?_⟩
  have : q ∈ ⋃ x ∈ s, interior {q | Near T η x q} := by rw [hU]; trivial
  rw [hp] at this
  simpa using this

/-- Mesh and horizon of the test `m`. -/
def eta (m : ℕ × ℕ) : ℝ := 1 / ((m.2 : ℝ) + 1)
def hor (m : ℕ × ℕ) : ℝ≥0 := (m.1 : ℝ≥0) / ((m.2 : ℝ≥0) + 1)

lemma eta_pos (m : ℕ × ℕ) : 0 < eta m := by unfold eta; positivity

def centre (m : ℕ × ℕ) : ℕ → VectorPath := (exists_centres (hor m) (eta_pos m)).choose

lemma centre_spec (m : ℕ × ℕ) (q : VectorPath) :
    ∃ i, q ∈ interior {q | Near (hor m) (eta m) (centre m i) q} :=
  (exists_centres (hor m) (eta_pos m)).choose_spec q

/-- Number of the cell of a continuum path; zero if it is dead at the horizon. -/
def pathCell (m : ℕ × ℕ) (v : S07.CornerPath) : ℕ :=
  if (hor m : ℝ≥0∞) < v.1 then Nat.find (centre_spec m (vectorVersion v.2)) + 1 else 0

lemma measurable_pathCell (m : ℕ × ℕ) : Measurable (pathCell m) := by
  refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) ?_ measurable_const
  refine (Measurable.of_discrete (f := Nat.succ)).comp ?_
  refine measurable_find (fun v : S07.CornerPath => centre_spec m (vectorVersion v.2)) fun i => ?_
  have h : Measurable fun v : S07.CornerPath => vectorVersion v.2 :=
    P162.measurable_vectorVersion.comp measurable_snd
  exact h isOpen_interior.measurableSet

/-- The discrete path follows the centre of the cell. -/
def PathRel (m : ℕ × ℕ) (P : ℝ) (b : SideLengths) (w : PeelingSequence) (i : ℕ) : Prop :=
  i = 0 ∨ ∃ l : ℝ≥0 ≃o ℝ≥0, ∀ t : ℝ≥0, (t : ℝ) + 2 * eta m ≤ hor m →
    |(l t : ℝ) - t| < 3 * eta m ∧
      dist (vectorEval (sequencePath P b w) (l t)) (vectorEval (centre m (i - 1)) t) < 3 * eta m

lemma path_congr {P : ℝ} (hP : 1 < P) (b : SideLengths) {w w' : PeelingSequence} {t : ℝ≥0}
    (h : ∀ j < P165.count P t, w' j = w j) :
    vectorEval (sequencePath P b w') t = vectorEval (sequencePath P b w) t := by
  have e : ∀ a : Side, S07.coordinate (continuumSide a) (vectorEval (sequencePath P b w') t) =
      S07.coordinate (continuumSide a) (vectorEval (sequencePath P b w) t) := fun a => by
    rw [P165.path_eval hP, P165.path_eval hP, P165.disp_congr h]
  exact Prod.ext (e .left) (e .right)

lemma measurableSet_pathRel (m : ℕ × ℕ) {P : ℝ} (hP : 1 < P) (b : SideLengths) (i : ℕ) :
    MeasurableSet {w | PathRel m P b w i} := by
  refine measurableSet_setOfPred.2 (P165.measurable_finite
    (P165.count P (hor m + (eta m).toNNReal * 3)) _ fun w w' hw => ?_)
  unfold PathRel
  refine propext (or_congr Iff.rfl (exists_congr fun l => forall_congr' fun t => ?_))
  refine imp_congr_right fun ht => and_congr_right fun hl => ?_
  have hle : l t ≤ hor m + (eta m).toNNReal * 3 := by
    rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ (eta_pos m).le]
    have := (abs_lt.1 hl).2
    have := eta_pos m
    push_cast; linarith
  rw [path_congr hP b fun j hj => hw j (hj.trans_le (P165.count_mono P hle))]

lemma exists_test {h : ℝ≥0} {T : ℝ≥0∞} (hT : (h : ℝ≥0∞) < T) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ × ℕ, (hor m : ℝ≥0∞) < T ∧ 5 * eta m ≤ ε ∧ (h : ℝ) + 4 * eta m ≤ hor m := by
  obtain ⟨S, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hT
  have h1' : (h : ℝ) < S := by exact_mod_cast h1
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < min (ε / 5) (((S : ℝ) - h) / 5) from
    lt_min (by linarith) (by linarith))
  have hk1 := hk.trans_le (min_le_left _ _)
  have hk2 := hk.trans_le (min_le_right _ _)
  have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  let a := ⌊(S : ℝ) * (k + 1)⌋₊
  have ha1 : (a : ℝ) ≤ S * (k + 1) := Nat.floor_le (by positivity)
  have ha2 : (S : ℝ) * (k + 1) < a + 1 := Nat.lt_floor_add_one _
  have hor_eq : ((hor (a, k) : ℝ≥0) : ℝ) = a / (k + 1) := by simp [hor]
  refine ⟨(a, k), lt_of_le_of_lt ?_ h2, by change 5 * (1 / ((k : ℝ) + 1)) ≤ ε; linarith, ?_⟩
  · rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, hor_eq, div_le_iff₀ hk0]; exact ha1
  · rw [hor_eq]
    change (h : ℝ) + 4 * (1 / ((k : ℝ) + 1)) ≤ _
    have h3 : (S : ℝ) - 1 / (k + 1) < a / (k + 1) := by
      rw [lt_div_iff₀ hk0, sub_mul, one_div_mul_cancel hk0.ne']; linarith
    linarith

lemma cell_near {m : ℕ × ℕ} {v : S07.CornerPath} (h : (hor m : ℝ≥0∞) < v.1) :
    pathCell m v ≠ 0 ∧ Near (hor m) (eta m) (centre m (pathCell m v - 1)) (vectorVersion v.2) := by
  unfold pathCell
  rw [ite_eq_left h]
  have h1 := interior_subset (Nat.find_spec (centre_spec m (vectorVersion v.2)))
  exact ⟨Nat.succ_ne_zero _, h1⟩

/-- **Local J1 convergence through countably many tests.** -/
theorem preterminal_iff {P : ℕ → ℝ} {b : ℕ → SideLengths} {w : ℕ → PeelingSequence}
    {v : S07.CornerPath} : PreterminalJ1 (fun n => sequencePath (P n) (b n) (w n)) v ↔
      ∀ m, ∀ᶠ n in atTop, PathRel m (P n) (b n) (w n) (pathCell m v) := by
  constructor
  · intro H m
    by_cases h : (hor m : ℝ≥0∞) < v.1
    · obtain ⟨-, l, hl, hd⟩ := cell_near h
      have hη := eta_pos m
      filter_upwards [H _ h (eta m) hη] with n ⟨l', hl', hd'⟩
      refine Or.inr ⟨l.trans l', fun t ht => ?_⟩
      have hlt : l t ≤ hor m := by
        rw [← NNReal.coe_le_coe]; have := (abs_le.1 (hl t)).2; linarith
      have htm : t ≤ hor m := by rw [← NNReal.coe_le_coe]; linarith
      have h1 := hl' _ hlt
      have h2 := hd' _ hlt
      have h3 := (dist_eval _ _ (l t) t).trans (hd t htm)
      rw [P162.vectorVersion_eval] at h3
      constructor
      · have := abs_sub_le ((l' (l t) : ℝ≥0) : ℝ) (l t) t
        have := hl t
        change |((l' (l t) : ℝ≥0) : ℝ) - t| < _
        linarith
      · refine (dist_triangle _ (v.2.val (l t)) _).trans_lt ?_
        change dist (vectorEval _ (l' (l t))) _ + _ < _
        linarith
    · exact .of_forall fun n => Or.inl (by unfold pathCell; rw [ite_eq_right h])
  · intro H h hv ε hε
    obtain ⟨m, hm, hε', hh⟩ := exists_test hv hε
    obtain ⟨h0, l, hl, hd⟩ := cell_near hm
    have hη := eta_pos m
    filter_upwards [H m] with n hn
    obtain ⟨l', hl'⟩ := hn.resolve_left h0
    refine ⟨l.symm.trans l', fun t ht => ?_, fun t ht => ?_⟩
    all_goals
      set s := l.symm t with hs
      have hls : l s = t := l.apply_symm_apply t
      have ht' : (t : ℝ) ≤ h := NNReal.coe_le_coe.2 ht
      have h1 := hl s
      rw [hls] at h1
      have h1' := abs_le.1 h1
      obtain ⟨h2, h3⟩ := hl' s (by linarith)
    · change |((l' s : ℝ≥0) : ℝ) - t| < ε
      have h1'' := h1'
      have h2' := abs_lt.1 h2
      rw [abs_lt]; constructor <;> linarith
    · have hsm : s ≤ hor m := by rw [← NNReal.coe_le_coe]; linarith
      have h4 := (dist_eval _ _ (l s) s).trans (hd s hsm)
      rw [P162.vectorVersion_eval, hls, dist_comm] at h4
      change dist (vectorEval _ (l' s)) _ < ε
      refine (dist_triangle _ (vectorEval (centre m (pathCell m v - 1)) s) _).trans_lt ?_
      linarith

end CriticalFK.P166
