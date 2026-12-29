import CriticalFK.P1691Limit
import CriticalFK.P1879Law
import CriticalFK.P599Plan

/-! P2144: labels at close places on the rim of one disk have the same fate at a later disk which keeps the list. Proved for fans, and so for
the limit trees of both kinds of surfaces. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2144
open I01 S48 P659 P1159 P1160 P1691
open P660

section fan
variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {z : Z}

/-- All disks strictly below a down to a ++ b go on with the list. -/
def Keep (τ : SideTree) (a b : List ℕ) : Prop := ∀ c, c ≠ [] → c <+: b → Goes τ (a ++ c)

/-- **Labels at close places have the same fate.** -/
def Loc (τ : SideTree) : Prop := ∀ a b, Keep τ a b → ∀ j, Here τ a j → ∃ n : ℕ, ∀ l, Here τ a l →
  |lab τ a j - lab τ a l| < 1 / ((n : ℝ) + 1) → (Here τ (a ++ b) j ↔ Here τ (a ++ b) l)

theorem birth_keep (h : Tame Φ z) (h0 : Φ.start = none) {r : ℝ} {a : List ℕ} : ∀ b, Keep (fanSide Φ r z) a b →
    (Φ.rim z (a ++ b)).birth = (Φ.rim z a).birth := by
  intro b
  induction b using List.reverseRecOn with
  | nil => intro _; rw [List.append_nil]
  | append_singleton s k ih =>
    intro H
    have ih := ih fun c h1 h2 => H c h1 (h2.trans ⟨[k], rfl⟩)
    have h3 := (h.goes h0 _).1 (H (s ++ [k]) (by simp) (List.prefix_refl _))
    rw [← List.append_assoc] at h3 ⊢
    rw [rim_snoc] at h3 ⊢
    rcases P1232.child_window (Φ.rim z (a ++ s)) (Φ.path z (a ++ s)) k (a ++ s ++ [k]) with h4 | ⟨h4, -⟩
    · rw [h4] at h3; exact absurd rfl h3
    · rw [h4, ih]

theorem same_window {lo hi u : ℝ} (h1 : u ≠ lo) (h2 : u ≠ hi) : ∃ ρ > 0, ∀ y : ℝ, |u - y| < ρ → (u ∈ Ioo lo hi ↔ y ∈ Ioo lo hi) := by
  refine ⟨min |u - lo| |u - hi|, lt_min (abs_pos.2 (sub_ne_zero.2 h1)) (abs_pos.2 (sub_ne_zero.2 h2)), fun y hy => ?_⟩
  have a1 := hy.trans_le (min_le_left _ _)
  have a2 := hy.trans_le (min_le_right _ _)
  simp only [mem_Ioo]
  rw [abs_lt] at a1 a2
  rcases abs_cases (u - lo) with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rcases abs_cases (u - hi) with ⟨e2, _⟩ | ⟨e2, _⟩ <;> rw [e1] at a1 <;> rw [e2] at a2 <;>
    constructor <;> rintro ⟨b1, b2⟩ <;> constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-- The entry is a continuous function of the place. -/
theorem entry_near (h : Tame Φ z) (h0 : Φ.start = none) (r : ℝ) (a : List ℕ) (j : ℕ) (hj : Here (fanSide Φ r z) a j) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ > 0, ∀ l, Here (fanSide Φ r z) a l → |lab (fanSide Φ r z) a j - lab (fanSide Φ r z) a l| < δ →
      |S48.entryAt Φ z a j - S48.entryAt Φ z a l| < ρ := by
  have hlab : ∀ l, Here (fanSide Φ r z) a l → lab (fanSide Φ r z) a l = S48.placeAt Φ z a l := fun l hl => by
    rw [lab_fan, ite_eq_left ((h.here h0 a l).1 hl)]
  by_cases hf : Φ.Fresh z a
  · have hb := (fresh_iff h0 a).1 hf
    have he : ∀ l, S48.entryAt Φ z a l = Int.fract (lab (fanSide Φ r z) a l - (fanSide Φ r z a).2.1) := fun l => by
      have := P1879.ent_fan h h0 (r := r) hb l
      unfold P1879.ent at this
      rw [this]; unfold S48.entryAt; rw [hb]
    have hc : ContinuousAt (fun x : ℝ => Int.fract (x - (fanSide Φ r z a).2.1)) (lab (fanSide Φ r z) a j) := by
      have h1 : ∀ N : ℤ, lab (fanSide Φ r z) a j - (fanSide Φ r z a).2.1 ≠ N := fun N hN => by
        have h2 := he j
        rw [hN, Int.fract_intCast] at h2
        have h3 := (h.marks.1 (Φ.rim z a).birth (j + 1)).1
        unfold S48.entryAt at h2
        linarith
      exact ContinuousAt.comp (g := Int.fract) (continuousAt_fract (h1 _)) (by fun_prop)
    obtain ⟨δ, hδ, h1⟩ := Metric.continuousAt_iff.1 hc ρ hρ
    refine ⟨δ, hδ, fun l _ hl => ?_⟩
    have := h1 (x := lab (fanSide Φ r z) a l) (by rwa [Real.dist_eq, abs_sub_comm])
    rw [Real.dist_eq, abs_sub_comm] at this
    rwa [he j, he l]
  · obtain ⟨hr, -, -⟩ := h.state h0 a
    refine ⟨ρ * (Φ.rim z a).rate, mul_pos hρ hr, fun l hl hd => ?_⟩
    rw [hlab j hj, hlab l hl] at hd
    unfold S48.placeAt at hd
    rw [ite_eq_right hf, ite_eq_right hf] at hd
    unfold S48.Rim.own at hd
    rw [show (S48.entryAt Φ z a j - (Φ.rim z a).origin) * (Φ.rim z a).rate - (S48.entryAt Φ z a l - (Φ.rim z a).origin) * (Φ.rim z a).rate =
      (S48.entryAt Φ z a j - S48.entryAt Φ z a l) * (Φ.rim z a).rate by ring, abs_mul, abs_of_pos hr] at hd
    exact lt_of_mul_lt_mul_right hd hr.le

theorem loc_fan (h : Tame Φ z) (h0 : Φ.start = none) (r : ℝ) : Loc (fanSide Φ r z) := by
  intro a b H j hj
  have hb := birth_keep h h0 b H
  have he : ∀ l, S48.entryAt Φ z (a ++ b) l = S48.entryAt Φ z a l := fun l => by unfold S48.entryAt; rw [hb]
  obtain ⟨-, -, -, hw⟩ := P1879.window_ends h h0 (a ++ b)
  obtain ⟨ρ, hρ, h1⟩ := same_window (hw j).1 (hw j).2
  obtain ⟨δ, hδ, h2⟩ := entry_near h h0 r a j hj hρ
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  refine ⟨n, fun l hl hd => ?_⟩
  rw [h.here h0, h.here h0]
  refine h1 _ ?_
  change |S48.entryAt Φ z (a ++ b) j - S48.entryAt Φ z (a ++ b) l| < ρ
  rw [he, he]
  exact h2 l hl (hd.trans hn)

end fan

/-- Neat, and close labels have the same fate. -/
structure Fair (τ : SideTree) : Prop where
  neat : P1879.Neat τ
  loc : Loc τ

theorem measurableSet_fair : MeasurableSet {τ | Fair τ} := by
  have e : {τ | Fair τ} = {τ | P1879.Neat τ} ∩ {τ | Loc τ} := by ext τ; exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [e]
  refine P1879.measurableSet_neat.inter (measurableSet_setOfPred.2 ?_)
  unfold Loc Keep
  refine .forall fun a => .forall fun b => (Measurable.forall fun c => measurable_const.imp (measurable_const.imp (m_goes _))).imp (.forall fun j =>
    (m_here a j).imp (.exists fun n => .forall fun l => (m_here a l).imp (Measurable.imp ?_ ((m_here _ j).iff (m_here _ l)))))
  exact (measurableSet_lt (((m_lab a j).sub (m_lab a l)).abs) measurable_const).mem

theorem pair_fair : P1879.PairTwo Fair := P1879.pairTwo fun Ω _ _ T Z _ _ Φ h h0 => by
  filter_upwards [tame_ae h, P661.marks_dense h] with z g1 g2 r _
  obtain ⟨a1, a2⟩ := P1879.fan_sharp g1 h0 g2 r
  exact ⟨⟨g1.labels h0, a1, a2⟩, loc_fan g1 h0 r⟩

variable {Ω : Type} [MeasurableSpace Ω] {n : ℕ → ℕ} {p : PrimaryData Ω}

/-- A property of almost all fans holds for both sides of the limit trees of the maps with n edges. -/
theorem exact_two {Q : SideTree → Prop} (mQ : MeasurableSet {τ | Q τ}) (hQ : P1879.PairTwo Q) (k1 : CriticalFK.S48.TreeExists) (k2 : CriticalFK.S48.FanTheorem) (hp : IsUnitPrimaryExtraction n p) (s : Bool) :
    ∀ᵐ ω ∂p.law, Q (side (p.limit ω).tree s) := by
  have hr := exact_runs k1 k2 hp
  have hP := exact_scale hp
  obtain ⟨hn, hscale, hf, hD, -⟩ := hp
  have hP0 : ∀ j, 0 < p.scale j := fun j => by
    rw [hscale]; exact lt_of_lt_of_le two_pos (le_max_left _ _)
  obtain ⟨t, ht, Y, _, y, ys, yp, yf, ym, yg⟩ := P1879.free_two hQ k1 k2 p.scale hP0 hP
  have pp : IsProbabilityMeasure p.law := hD.1
  have mu := side_meas hD.2.1 s
  have key : ∀ m : ℕ, ∀ᵐ ω ∂p.law, ω ∈ {ω | ((m : ℝ) + 2)⁻¹ < (p.limit ω).perimeter [] ∧ (p.limit ω).perimeter [] < (m : ℝ) + 2} →
      side (p.limit ω).tree s ∈ {τ | Q τ} := by
    intro m
    have hm : (1 : ℝ) < (m : ℝ) + 2 := by have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith
    obtain ⟨K, hK, hbound⟩ := one_side hm
    have mr : Measurable fun ω => (p.limit ω).perimeter [] := measurable_fst.comp (val_measurable hD.2.1 [])
    have mF : ∀ P : ℝ, Measurable fun x : PalmSample => capSlim P (pairAreaUnit P) (sideInput s (view x)) := fun P =>
      (capSlim_measurable P (pairAreaUnit P)).comp ((sideInput_measurable s).comp view_measurable)
    have mW : ∀ (P : ℝ), MeasurableSet {x : PalmSample | view x ∈ InWindow ((m:ℝ)+2) P s} := fun P => view_measurable (inWindow_measurable _ _ _)
    refine limit_null (μ := p.law) (ν := y.law) (K := K)
      (f := fun j ω => capSlim (p.scale (t j)) (pairAreaUnit (p.scale (t j))) (seenAt p ω s (t j)))
      (g := fun j ω => capSlim (y.scale j) (pairAreaUnit (y.scale j)) (seenAt y ω s j))
      (u := fun ω => side (p.limit ω).tree s) (v := fun ω => side (y.limit ω).tree s)
      (Wj := fun j => {ω | view (p.finite (t j) ω) ∈ InWindow ((m : ℝ) + 2) (p.scale (t j)) s})
      (fun j => (mF _).comp (hf _).1) (fun j => (mF _).comp (yf _).1) mu.aemeasurable (side_meas ym s).aemeasurable
      (fun j => (hf _).1 (mW _)) hK ?_ ?_ ?_ ((measurableSet_lt measurable_const mr).inter (measurableSet_lt mr measurable_const)) ?_
      mQ.nullMeasurableSet ?_
    · filter_upwards [hr] with ω h using (side_tendsto h s).comp ht.tendsto_atTop
    · filter_upwards [yg] with ω h using side_tendsto h.1 s
    · filter_upwards [hr] with ω h q4
      have q5 := ((read_tendsto h.scale h.weight h.node (root_pos h) s []).1 (!s)).comp ht.tendsto_atTop
      filter_upwards [q5.eventually (lt_mem_nhds q4.1), q5.eventually (gt_mem_nhds q4.2)] with j r1 r2
      exact ⟨r1.le, r2.le⟩
    · filter_upwards [(hn.comp ht.tendsto_atTop).eventually hbound] with j hj V hV
      have e1 : y.scale j = unitScale (n (t j)) := by rw [ys, hscale]; rfl
      have e2 : p.scale (t j) = unitScale (n (t j)) := by rw [hscale]; rfl
      simp only [Function.comp_apply] at hj
      have mA := capSlim_measurable (unitScale (n (t j))) (pairAreaUnit (unitScale (n (t j)))) hV
      have hj' := hj s _ mA
      have l1 := (hf (t j)).2
      have l2 := (yf j).2
      rw [e2] at l1
      rw [e1] at l2
      have ma : MeasurableSet {x | view x ∈ InWindow ((m : ℝ) + 2) (unitScale (n (t j))) s ∩ Seen s (capSlim (unitScale (n (t j))) (pairAreaUnit (unitScale (n (t j)))) ⁻¹' V)} :=
        view_measurable ((inWindow_measurable _ _ _).inter (seen_measurable s mA))
      have mb : MeasurableSet {x | view x ∈ Seen s (capSlim (unitScale (n (t j))) (pairAreaUnit (unitScale (n (t j)))) ⁻¹' V)} := view_measurable (seen_measurable s mA)
      rw [← l1, ← l2, Measure.map_apply (hf (t j)).1 ma,
        Measure.map_apply (yf j).1 mb] at hj'
      rw [e1, e2]
      exact hj'
    · filter_upwards [yg] with ω q using q.2 s
  filter_upwards [ae_all_iff.2 key, hr] with ω h h4
  obtain ⟨m, hm⟩ := win (root_pos h4)
  exact h m hm

/-- **Both kinds of surfaces.** -/
theorem fair_ae (k1 : CriticalFK.S48.TreeExists) (k2 : CriticalFK.S48.FanTheorem) {κ : SurfaceKind} (hp : P599.IsMarked κ p) :
    ∀ᵐ ω ∂p.law, ∀ s, Fair (side (p.limit ω).tree s) := by
  cases κ with
  | free => exact P1879.raw_two measurableSet_fair pair_fair k1 k2 hp
  | unit n => exact ae_all_iff.2 fun s => exact_two measurableSet_fair pair_fair k1 k2 hp.1 s

end CriticalFK.P2144
#print axioms CriticalFK.P2144.fair_ae
