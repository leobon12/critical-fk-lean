import CriticalFK.P2013Words
import CriticalFK.P2013Fill
import CriticalFK.P490

/-! P2013: a sequence `P1491.Traced`, read along an ultrafilter: every sequence of polygons tends to one state of the limit path or is late;
the slots of these polygons tend to the labels of the limit (compare `P490Setup`, `P490Contour`). -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2013
open I01 S08 S09 P579 P1491

variable {N : ℕ → ℕ+} {M : ∀ n, ST1.Decorated (N n)}

/-- `Traced` with the whole numbers, along an ultrafilter. `l` are the changes of time. -/
structure Flow (U : Ultrafilter ℕ) (ρ : ℕ → ℝ) (G : ∀ n, DrawnTrace (M n)) (x : ℕ → ℕ) (h : ∀ n, ST1.FlagSphere (M n).1.val → ST1.Sphere)
    (s : ℝ) (X : S48.StepData) (view : ℂ → ST1.Sphere) (σ : ℕ → ℕ → ℕ) (l : ℕ → ℝ≥0 ≃o ℝ≥0) : Prop where
  tr : Traced ρ G x h s X view σ
  ultra : (U : Filter ℕ) ≤ atTop
  one : ∀ n, (1:ℝ) < (G n).trace.perimeter
  word : ∀ᶠ n in U, 1 ≤ x n ∧ x n < (G n).trace.perimeter ∧ (runLengths (splitAt (G n).trace (x n)) (wordOf (G n).trace)).isSome
  fill : ∀ n, ∀ u ≤ (G n).trace.steps.length,
    (((G n).state u).filling.1 : ℤ) = (G n).trace.perimeter + (G n).trace.path u 0 + (G n).trace.path u 1
  frame : ∀ H : ℝ≥0, (H : ℝ≥0∞) < X.path.1 → P187.Frame U (fun n => ((G n).trace.perimeter : ℝ)) (fun n => splitAt (G n).trace (x n))
    (fun n => S48.asSequence (wordOf (G n).trace)) X.path H l

variable {U : Ultrafilter ℕ} {ρ : ℕ → ℝ} {G : ∀ n, DrawnTrace (M n)} {x : ℕ → ℕ} {h : ∀ n, ST1.FlagSphere (M n).1.val → ST1.Sphere}
  {s : ℝ} {X : S48.StepData} {view : ℂ → ST1.Sphere} {σ : ℕ → ℕ → ℕ} {l : ℕ → ℝ≥0 ≃o ℝ≥0}

theorem exists_flow (H : Traced ρ G x h s X view σ) (hU : (U : Filter ℕ) ≤ atTop) (hρ : Tendsto ρ atTop atTop)
    (h1 : ∀ n, (1:ℝ) < (G n).trace.perimeter)
    (hw : ∀ᶠ n in atTop, 1 ≤ x n ∧ x n < (G n).trace.perimeter ∧ (runLengths (splitAt (G n).trace (x n)) (wordOf (G n).trace)).isSome)
    (hf : ∀ n, ∀ u ≤ (G n).trace.steps.length,
      (((G n).state u).filling.1 : ℤ) = (G n).trace.perimeter + (G n).trace.path u 0 + (G n).trace.path u 1) :
    ∃ l, Flow U ρ G x h s X view σ l := by
  have hreg : S07.CornerRegular X.path := H.geometry.2.2.1.1
  obtain ⟨l, hl⟩ := P490.diag (Y := fun _ => ℝ≥0 ≃o ℝ≥0) hU (Q := fun k n l => ∃ h : ℝ≥0, X.path.1.toReal - h < 1 / ((k:ℝ) + 1) ∧
      ∀ t ≤ h, |(l t : ℝ) - t| < 1 / ((k:ℝ) + 1) ∧
        dist (vectorEval (sequencePath ((G n).trace.perimeter) (splitAt (G n).trace (x n)) (S48.asSequence (wordOf (G n).trace))) (l t))
          (X.path.2.val t) < 1 / ((k:ℝ) + 1))
    (fun k n l ⟨h, h1, h2⟩ => by
      have h3 : 1 / (((k + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((k:ℝ) + 1) := by push_cast; gcongr; linarith
      exact ⟨h, h1.trans_le h3, fun t ht => ⟨(h2 t ht).1.trans_le h3, (h2 t ht).2.trans_le h3⟩⟩)
    (fun k => by
      filter_upwards [hU (H.path (1 / ((k:ℝ) + 1)) (by positivity))] with n hn
      obtain ⟨h, -, h1, -, l, h2⟩ := hn
      exact ⟨l, h, h1, h2⟩)
  refine ⟨l, H, hU, h1, hU hw, hf, fun K hK => ⟨hreg, h1, (H.per_tendsto hρ).mono_left hU, hK, fun ε hε => ?_⟩⟩
  have hK' : (K : ℝ) < X.path.1.toReal := by
    have := (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top hreg.2.1.ne).2 hK
    simpa using this
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min hε (sub_pos.2 hK'))
  filter_upwards [hl k] with n ⟨h, h1, h2⟩
  have hKh : K ≤ h := by
    rw [← NNReal.coe_le_coe]
    linarith [min_le_right ε (X.path.1.toReal - K)]
  have hkε := hk.trans_le (min_le_left _ _)
  exact ⟨fun t ht => (h2 t (ht.trans hKh)).1.trans hkε, fun t ht => (h2 t (ht.trans hKh)).2.trans hkε⟩

/-- The polygons number `i n` tend to the copy `p` of the time `t`. -/
def Mid (U : Ultrafilter ℕ) (G : ∀ n, DrawnTrace (M n)) (v : S07.CornerPath) (l : ℕ → ℝ≥0 ≃o ℝ≥0) (i : ℕ → ℕ) (t : ℝ≥0) (p : Bool) : Prop :=
  (t : ℝ≥0∞) < v.1 ∧ Tendsto (fun n => P187.clock (l n) ((G n).trace.perimeter) (i n)) U (𝓝 t) ∧
  ((p = true ∧ ∀ᶠ n in U, t ≤ P187.clock (l n) ((G n).trace.perimeter) (i n)) ∨
    (p = false ∧ ∀ᶠ n in U, P187.clock (l n) ((G n).trace.perimeter) (i n) < t))

def Late (U : Ultrafilter ℕ) (G : ∀ n, DrawnTrace (M n)) (v : S07.CornerPath) (i : ℕ → ℕ) : Prop :=
  ∀ H : ℝ≥0, (H : ℝ≥0∞) < v.1 → ∀ᶠ n in U, (H : ℝ) * F05.peelingTime ((G n).trace.perimeter) ≤ i n

/-- Scaled length of the side `a` of the polygon number `u`. -/
abbrev len (G : ∀ n, DrawnTrace (M n)) (x : ℕ → ℕ) (n : ℕ) (a : F14.Side) (u : ℕ) : ℝ :=
  P187.sd ((G n).trace.perimeter) (splitAt (G n).trace (x n)) (S48.asSequence (wordOf (G n).trace)) a u

theorem mid_pos {i : ℕ → ℕ} {t : ℝ≥0} {p : Bool} (hi : Mid U G X.path l i t p) : p = false → 0 < t :=
  P187.At.pos (H := t + 1) ⟨lt_add_one t, hi.2⟩

namespace Flow
variable (F : Flow U ρ G x h s X view σ l)
include F

theorem lim : Tendsto (fun n => ((G n).trace.perimeter : ℝ)) U atTop := (F.frame 0 (by rw [ENNReal.coe_zero]; exact F.tr.geometry.2.2.1.1.1)).lim
theorem label : LabelInput X.branch := F.tr.geometry.2.2.1

theorem mid_at {i : ℕ → ℕ} {t : ℝ≥0} {p : Bool} (hi : Mid U G X.path l i t p) : ∃ H : ℝ≥0, ∃ _ : (H : ℝ≥0∞) < X.path.1,
    P187.At U (fun n => ((G n).trace.perimeter : ℝ)) H l i t p := by
  obtain ⟨H, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hi.1
  exact ⟨H, h2, ENNReal.coe_lt_coe.1 h1, hi.2⟩

theorem mid_time {i : ℕ → ℕ} {t : ℝ≥0} {p : Bool} (hi : Mid U G X.path l i t p) :
    Tendsto (fun n => (i n : ℝ) / F05.peelingTime ((G n).trace.perimeter)) U (𝓝 (t : ℝ)) := by
  obtain ⟨H, h2, h3⟩ := F.mid_at hi
  exact ((F.frame H h2).time_limit h3.1).1 hi.2.1

theorem mid_side {i : ℕ → ℕ} {t : ℝ≥0} {p : Bool} (hi : Mid U G X.path l i t p) (a : F14.Side) :
    Tendsto (fun n => len G x n a (i n)) U (𝓝 (stateHeight X.path (continuumSide a) t p)) := by
  obtain ⟨H, h2, h3⟩ := F.mid_at hi
  exact (F.frame H h2).at_limit h3 a

theorem mid_or_late (i : ℕ → ℕ) : (∃ t p, Mid U G X.path l i t p) ∨ Late U G X.path i := by
  by_cases hL : Late U G X.path i
  · exact Or.inr hL
  left
  unfold Late at hL
  rw [not_forall] at hL
  obtain ⟨H, hL⟩ := hL
  rw [Classical.not_imp] at hL
  obtain ⟨hH, hL⟩ := hL
  have hL := Ultrafilter.eventually_not.2 hL
  obtain ⟨H', h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hH
  have hF := F.frame H' h2
  obtain ⟨t, ht, h3⟩ := P187.exists_limit (U := U) (s := fun n => P187.tm ((G n).trace.perimeter) (i n)) (H := H) (by
    filter_upwards [hL] with n hn
    rw [← NNReal.coe_le_coe, P187.coe_tm (hF.one n), div_le_iff₀ (P165.time_pos (hF.one n))]
    exact (not_le.1 hn).le)
  obtain ⟨p, hp⟩ := hF.exists_at (i := i) (ht.trans_lt (ENNReal.coe_lt_coe.1 h1))
    ((NNReal.tendsto_coe.2 h3).congr fun n => P187.coe_tm (hF.one n) _)
  exact ⟨t, p, (ENNReal.coe_lt_coe.2 hp.1).trans h2, hp.2⟩

/-- Lengths of the polygons as whole numbers. -/
theorem lens : ∀ᶠ n in U, ∀ u ≤ (G n).trace.steps.length, ∃ c,
    beforeLengths (splitAt (G n).trace (x n)) (S48.asSequence (wordOf (G n).trace)) u = some c ∧ (c.left : ℤ) = lft (G n).trace (x n) u ∧
    (c.right : ℤ) = rgt (G n).trace (x n) u ∧ c.perimeter = ((G n).state u).filling.1 ∧
    ∀ a, len G x n a u = (c.get a : ℝ) / (G n).trace.perimeter := by
  filter_upwards [F.word] with n hn u hu
  obtain ⟨c, h1, h2, h3⟩ := P2013.lens hn.1 hn.2.1 hn.2.2 hu
  refine ⟨c, h1, h2, h3, ?_, fun a => ?_⟩
  · have := F.fill n u hu
    unfold lft rgt at *; unfold SideLengths.perimeter; omega
  · unfold len P187.sd; rw [← P187.ht_eq h1 a]; simp

/-- **Slots tend to labels.** `r` is the coordinate of the label, `z` its height. -/
theorem slot_mid {i k : ℕ → ℕ} {q : ∀ n, ST1.FlagSphere (M n).1.val} {t : ℝ≥0} {p : Bool} (hi : Mid U G X.path l i t p)
    (hle : ∀ᶠ n in U, i n ≤ (G n).trace.steps.length)
    (hq : ∀ᶠ n in U, k n < ((G n).state (i n)).filling.1 ∧ q n ∈ ((G n).state (i n)).slotTrace (k n)) :
    ∃ (a : F14.Side) (z : ℝ), 0 ≤ z ∧ z ≤ stateHeight X.path (continuumSide a) t p ∧
      Tendsto (fun n => h n (q n)) U (𝓝 (view (Bstate X.branch (continuumSide a) t p z))) ∧
      ∀ ε > 0, ∀ᶠ n in U, ∃ c, beforeLengths (splitAt (G n).trace (x n)) (S48.asSequence (wordOf (G n).trace)) (i n) = some c ∧
        (c.left : ℤ) = lft (G n).trace (x n) (i n) ∧ (c.right : ℤ) = rgt (G n).trace (x n) (i n) ∧ (occOf c (k n)).side = a ∧
        |((occOf c (k n)).height : ℝ) / (G n).trace.perimeter - z| < ε := by
  have hc : ∀ n, ∃ c : SideLengths, i n ≤ (G n).trace.steps.length →
      1 ≤ x n ∧ x n < (G n).trace.perimeter ∧ (runLengths (splitAt (G n).trace (x n)) (wordOf (G n).trace)).isSome →
      beforeLengths (splitAt (G n).trace (x n)) (S48.asSequence (wordOf (G n).trace)) (i n) = some c ∧
        (c.left : ℤ) = lft (G n).trace (x n) (i n) ∧ (c.right : ℤ) = rgt (G n).trace (x n) (i n) ∧ c.perimeter = ((G n).state (i n)).filling.1 ∧
        ∀ a, len G x n a (i n) = (c.get a : ℝ) / (G n).trace.perimeter := by
    intro n
    by_cases h1 : i n ≤ (G n).trace.steps.length ∧
      1 ≤ x n ∧ x n < (G n).trace.perimeter ∧ (runLengths (splitAt (G n).trace (x n)) (wordOf (G n).trace)).isSome
    · obtain ⟨c, h2, h3, h4⟩ := P2013.lens h1.2.1 h1.2.2.1 h1.2.2.2 h1.1
      refine ⟨c, fun _ _ => ⟨h2, h3, h4, ?_, fun a => ?_⟩⟩
      · have := F.fill n _ h1.1
        unfold lft rgt at *; unfold SideLengths.perimeter; omega
      · unfold len P187.sd; rw [← P187.ht_eq h2 a]; simp
    · exact ⟨⟨0, 0⟩, fun h2 h3 => (h1 ⟨h2, h3⟩).elim⟩
  choose c hc using hc
  have hall : ∀ᶠ n in U, k n < (c n).perimeter ∧ q n ∈ ((G n).state (i n)).slotTrace (k n) ∧
      beforeLengths (splitAt (G n).trace (x n)) (S48.asSequence (wordOf (G n).trace)) (i n) = some (c n) ∧
        ((c n).left : ℤ) = lft (G n).trace (x n) (i n) ∧ ((c n).right : ℤ) = rgt (G n).trace (x n) (i n) ∧
        ∀ a, len G x n a (i n) = ((c n).get a : ℝ) / (G n).trace.perimeter := by
    filter_upwards [hle, F.word, hq] with n h1 h2 h3
    obtain ⟨e1, e2, e3, e4, e5⟩ := hc n h1 h2
    exact ⟨by rw [e4]; exact h3.1, h3.2, e1, e2, e3, e5⟩
  obtain ⟨a, ha⟩ := P187.exists_side (U := U) fun n => (occOf (c n) (k n)).side
  have hs := F.mid_side hi a
  set Z := stateHeight X.path (continuumSide a) t p
  let f : ℕ → ℝ := fun n => ((occOf (c n) (k n)).height : ℝ) / (G n).trace.perimeter
  have hP : ∀ n, (0:ℝ) < (G n).trace.perimeter := fun n => zero_lt_one.trans (F.one n)
  have hf : ∀ᶠ n in U, 0 ≤ f n ∧ f n ≤ len G x n a (i n) := by
    filter_upwards [hall, ha] with n h1 h2
    refine ⟨div_nonneg (Nat.cast_nonneg _) (hP n).le, ?_⟩
    rw [h1.2.2.2.2.2 a]
    have := (occ_slot h1.1).2
    rw [h2] at this
    exact div_le_div_of_nonneg_right (by exact_mod_cast this) (hP n).le
  obtain ⟨z, -, hz⟩ : ∃ z ∈ Icc 0 (Z + 1), Tendsto f U (𝓝 z) := by
    refine isCompact_Icc.ultrafilter_le_nhds' (U.map f) ?_
    change ∀ᶠ n in (U : Filter ℕ), f n ∈ Icc 0 (Z + 1)
    filter_upwards [hf, hs.eventually (gt_mem_nhds (lt_add_one Z))] with n h1 h2
    exact ⟨h1.1, h1.2.trans h2.le⟩
  have hz0 : 0 ≤ z := ge_of_tendsto hz (hf.mono fun n hn => hn.1)
  have hz1 : z ≤ Z := le_of_tendsto_of_tendsto hz hs (hf.mono fun n hn => hn.2)
  refine ⟨a, z, hz0, hz1, ?_, fun ε hε => ?_⟩
  swap
  · filter_upwards [hall, ha, (Metric.tendsto_nhds.1 hz) ε hε] with n h1 h2 h3
    exact ⟨c n, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h2, by rwa [Real.dist_eq] at h3⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hcon
  have h1 := Ultrafilter.eventually_not.2 hcon
  have h3 := F.mid_time hi
  rw [Metric.tendsto_nhds] at hz hs h3
  have hk : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  obtain ⟨r, hr, hQ⟩ := P490.extract F.ultra (fun k => (h1.and (hall.and (ha.and ((hz _ (hk k)).and ((hs _ (hk k)).and (h3 _ (hk k))))))))
  have lim : ∀ {f : ℕ → ℝ} {y : ℝ}, (∀ k, dist (f k) y < 1 / ((k : ℝ) + 1)) → Tendsto f atTop (𝓝 y) := fun h =>
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun k => (h k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  have hprop : S09.Proposes (fun n => splitAt (G (r n)).trace (x (r n))) (fun n => ((G (r n)).trace.perimeter : ℝ))
      (fun n => readout (wordOf (G (r n)).trace)) X.branch (i ∘ r) (fun j => occOf (c (r j)) (k (r j)))
      (Bstate X.branch (continuumSide a) t p z) := by
    refine ⟨t, p, a, z, hi.1, mid_pos hi, hz0, hz1, Eventually.of_forall fun j => ⟨?_, (hQ j).2.2.1⟩,
      lim fun j => (hQ j).2.2.2.2.2, lim fun j => (hQ j).2.2.2.1, ⟨fun j => c (r j), ?_, ?_⟩, rfl⟩
    · exact ⟨_, (hQ j).2.1.2.2.1, P187.valid_get.2 (occ_slot (hQ j).2.1.1).2⟩
    · exact Eventually.of_forall fun j => (hQ j).2.1.2.2.1
    · refine lim fun j => ?_
      have := (hQ j).2.2.2.2.1
      rwa [(hQ j).2.1.2.2.2.2.2 a] at this
  obtain ⟨j, h5⟩ := (F.tr.labels r hr (i ∘ r) _ _ hprop ε hε).exists
  refine (hQ j).1 (h5 _ (hQ j).2.1.2.2.1 _ ?_)
  rw [(occ_slot (hQ j).2.1.1).1]
  exact (hQ j).2.1.2.1

/-- The first slots tend to the tip. -/
theorem tip_mid {i : ℕ → ℕ} {q : ∀ n, ST1.FlagSphere (M n).1.val} {t : ℝ≥0} {p : Bool} (hi : Mid U G X.path l i t p)
    (hle : ∀ᶠ n in U, i n ≤ (G n).trace.steps.length) (hq : ∀ᶠ n in U, q n ∈ ((G n).state (i n)).slotTrace 0) :
    Tendsto (fun n => h n (q n)) U (𝓝 (view (X.branch.exploration.geometry.trunk t))) := by
  obtain ⟨a, z, h0, h1, h2, h3⟩ := F.slot_mid (k := fun _ => 0) hi hle (by
    filter_upwards [hle, hq, F.lens] with n h1 h2 h3
    obtain ⟨c, -, -, -, h4, -⟩ := h3 _ h1
    exact ⟨by rw [← h4]; unfold SideLengths.perimeter; omega, h2⟩)
  have ha : a = .right := by
    obtain ⟨n, c, -, -, -, h4, -⟩ := (h3 1 one_pos).exists
    simpa [occOf] using h4.symm
  subst ha
  have hz : z = stateHeight X.path (continuumSide .right) t p := by
    refine tendsto_nhds_unique (f := fun n => len G x n .right (i n)) (l := (U : Filter ℕ)) ?_ (F.mid_side hi _)
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h3 ε hε, hle, F.lens] with n h4' h6 h7
    obtain ⟨c, h4, -, -, -, h5⟩ := h4'
    obtain ⟨c', h8, -, -, -, h9⟩ := h7 _ h6
    obtain rfl := Option.some.inj (h4.symm.trans h8)
    rw [h9, Real.dist_eq]
    simpa [occOf, SideLengths.get] using h5
  subst hz
  have g2 := P183.coordinate_mem F.label (continuumSide .right) p hi.1
  have g3 := P183.point_state F.label (continuumSide .right) p hi.1 (mid_pos hi)
  have g4 : S09.branchPoint X.branch (continuumSide .right) (stateCoordinate X.path (continuumSide .right) t p) =
      Bstate X.branch (continuumSide .right) t p (stateHeight X.path (continuumSide .right) t p) :=
    P183.point_eq_B F.label _ ⟨zero_le_one.trans g2.1, le_rfl, g2.2.le, P183.height_state F.label _ p hi.1 (mid_pos hi),
      fun s hs => by
        obtain rfl := le_antisymm hs.2 hs.1
        exact (P183.height_state F.label _ p hi.1 (mid_pos hi)).ge⟩
  rw [← g4] at h2
  rw [← g3]; exact h2

/-- Late polygons tend to the target. -/
theorem late_mid {i : ℕ → ℕ} {q : ∀ n, ST1.FlagSphere (M n).1.val} (hi : Late U G X.path i)
    (hle : ∀ᶠ n in U, i n ≤ (G n).trace.steps.length) (hq : ∀ᶠ n in U, q n ∈ ((G n).state (i n)).cell) :
    Tendsto (fun n => h n (q n)) U (𝓝 (view (X.branch.parent.chart X.branch.parent.target))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨H, hH, h1⟩ := F.tr.late ε hε
  filter_upwards [hi H hH, hle, hq, F.ultra h1] with n h2 h3 h4 h5 using h5 _ h3 h2 _ h4

theorem step_time {j : ℕ} {c : S05.PinchDisk S05.D} (hc : X.piece j = some c) :
    Tendsto (fun n => (σ j n : ℝ) / F05.peelingTime ((G n).trace.perimeter)) U (𝓝 (c.time : ℝ)) := by
  have h1 : Tendsto (fun n => stepTime ((G n).trace.perimeter) (σ j n)) U (𝓝 (c.time : ℝ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [F.ultra (F.tr.jump j c hc ε hε)] with n hn
    obtain ⟨-, ⟨a, -, s, d, -, -, -, -, h1, -⟩, -⟩ := hn
    rwa [Real.dist_eq]
  have h2 : Tendsto (fun n => 1 / F05.peelingTime ((G n).trace.perimeter : ℝ)) U (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds (P33.tendsto_peelingTime.comp F.lim)
  have := h1.sub h2
  rw [sub_zero] at this
  refine this.congr fun n => ?_
  unfold stepTime; ring

/-- The children number `u n` are the pieces of one jump, or they are small and lie near the first slot. -/
theorem child_cases {u : ℕ → ℕ} (hu : ∀ᶠ n in U, u n ≤ (G n).trace.steps.length) :
    (∃ j c, X.piece j = some c ∧ ∀ᶠ n in U, σ j n = u n) ∨
    ∀ ε > 0, ∀ᶠ n in U, ∀ p ∈ ((G n).child (u n)).cell, ∀ q ∈ ((G n).state (u n)).slotTrace 0, dist (h n p) (h n q) < ε := by
  by_cases hj : ∃ j c, X.piece j = some c ∧ ∀ᶠ n in U, σ j n = u n
  · exact .inl hj
  refine .inr fun ε hε => ?_
  obtain ⟨S, h1, h2⟩ := F.tr.others ε hε
  have h3 : ∀ᶠ n in U, ∀ j ∈ S, σ j n ≠ u n := by
    rw [Filter.eventually_all_finset]
    intro j hjS
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (h1 j hjS)
    exact Ultrafilter.eventually_not.2 fun h4 => hj ⟨j, c, hc, h4⟩
  filter_upwards [F.ultra h2, h3, hu] with n h4 h5 h6 p hp q hq
  exact (h4 _ h6 h5).2 _ (mem_image_of_mem _ (.inl hp)) _ (mem_image_of_mem _ (.inr hq))

/-- Points of the pieces of one jump tend to a point of the closed jump disk. -/
theorem kid_mid {j : ℕ} {c : S05.PinchDisk S05.D} (hc : X.piece j = some c) {q : ∀ n, ST1.FlagSphere (M n).1.val}
    (hq : ∀ᶠ n in U, q n ∈ ((G n).child (σ j n)).cell) :
    ∃ z ∈ X.map j '' closedBall 0 1, Tendsto (fun n => h n (q n)) U (𝓝 (view z)) := by
  have hD := (F.tr.kid j c hc).1
  have hK : IsCompact ((view ∘ X.map j) '' closedBall 0 1) := (isCompact_closedBall _ _).image_of_continuousOn hD.cont
  obtain ⟨y, hy⟩ : ∃ y, Tendsto (fun n => h n (q n)) U (𝓝 y) := by
    obtain ⟨y, -, hy⟩ := isCompact_univ.ultrafilter_le_nhds' (U.map fun n => h n (q n)) univ_mem
    exact ⟨y, hy⟩
  have h1 : y ∈ (view ∘ X.map j) '' closedBall 0 1 := by
    rw [← hK.isClosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, h1, h2, h3⟩ := (((Metric.tendsto_nhds.1 hy) (ε/2) (by linarith)).and (hq.and (F.ultra (hD.into (ε/2) (by linarith))))).exists
    obtain ⟨u, hu, h4⟩ := h3 _ h2
    refine ⟨_, mem_image_of_mem _ hu, (dist_triangle_left _ _ (h n (q n))).trans_lt ?_⟩
    linarith
  obtain ⟨u, hu, rfl⟩ := h1
  exact ⟨_, mem_image_of_mem _ hu, hy⟩

end Flow
end CriticalFK.P2013
