import CriticalFK.P1697Spot
import CriticalFK.P1483
import CriticalFK.P1644

/-! P1697: the position of the target, and of a label in a child which keeps the labels, in the limit of a run. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1697
open I01 S08 P1153 P1159 P1163 P560 P594 P1644 P965
open P1693 (osz per_ev per_pos)

/-- Distance from the target to the first slot of a child which is cut off at the time τ and has perimeter s; q is the place in the child. -/
def shift (w : S12.SidePath) (τ : ℝ≥0) (q s : ℝ) : ℝ :=
  if J (side w 0).val τ then q - Function.leftLim (side w 0).val τ else q + Function.leftLim (side w 1).val τ - s

variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}

theorem G_zero (v : S12.PrimaryNode) : G (path v) 0 = 0 := by rw [G_eq, P143.leftLim_zero, P143.leftLim_zero]; ring

theorem life_pos (h : Run c P x m t C) {a : S12.Address} {v} (hv : t a = .inr v) : 0 < life v := by
  have h1 := (h.fine.nice a).good.life_pos
  simp only [niceVal, hv] at h1
  exact h1

theorem jump_life (h : Run c P x m t C) {a : S12.Address} {v} (hv : t a = .inr v) {τ : ℝ≥0} (h0 : G (path v) τ ≠ 0) :
    (τ : ℝ≥0∞) < life v := by
  have h1 := (h.fine.nice a).good.last
  have h2 := (h.fine.nice a).good.life_top
  simp only [niceVal, hv] at h1 h2
  have h3 : (τ : ℝ) < (life v).toReal := h1 τ h0
  rw [← ENNReal.coe_toReal] at h3
  exact (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top h2).1 h3

section
variable {e a : S12.Address} {v : S12.PrimaryNode} (h : Run c P x m t C)
  (hf : ∀ᶠ n in atTop, mosaicCaller (x n) e = finiteCaller (x n) a) (hv : t a = .inr v)
include h hf hv

theorem left_lim : Tendsto (fun n => (sideLen (x n) e 0 .left : ℝ) / P n) atTop (𝓝 (leftOf (t a))) := by
  obtain ⟨H, g, -⟩ := h.base
  have hl : ((0 : ℝ≥0) : ℝ≥0∞) < life v := by simpa using life_pos h hv
  have h1 : Tendsto (fun n => (len (seqData P x t H) () a n 0 0 : ℝ) / P n) atTop (𝓝 (sw v 0 0)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, h1⟩ := split_raw g hv hl (I := fun _ => 0) (fun h => absurd (G_zero v) h) (half_pos hε)
    filter_upwards [h1] with n ⟨y, _, h2⟩
    have h3 := h2 0 (by simpa using hδ.le) 0
    rw [P143.leftLim_zero] at h3
    rw [Real.dist_eq]
    rcases lt_or_ge (((0 : ℕ) : ℝ) / T (seqData P x t H) n) y with h4 | h4
    · exact (h3.1 h4).trans_lt (half_lt_self hε)
    · exact (h3.2 h4).trans_lt (half_lt_self hε)
  have e1 : leftOf (t a) = sw v 0 0 := by rw [hv]; rfl
  rw [e1]
  refine h1.congr' ?_
  filter_upwards [hf, caller_ev h a] with n h2 ⟨d, h3, _⟩
  exact congrArg (fun k : ℕ => (k : ℝ) / P n) (P1644.sideLen_eq (p := seqData P x t H) (ω := ()) (h2.trans h3) h2 (Nat.zero_le _) .left).symm

omit hv in
/-- The place of the target at finite size: source and left side, up to multiples of the perimeter. -/
theorem target_near : ∀ᶠ n in atTop, ∃ d, finiteCaller (x n) a = some d ∧ mosaicCaller (x n) e = some d ∧ 0 < d.disk.filling.1 ∧
    d.originalRim ≠ [] ∧ rimLen (x n) e = d.disk.filling.1 ∧ ∃ u, d.target (x n).2.1 = some u ∧ (d.disk.boundary.idxOf u : ℤ) = targetAt (x n) e ∧
      ∃ z : ℤ, |(targetAt (x n) e : ℝ) - sourceOf (fin P x n a) * d.disk.filling.1 - sideLen (x n) e 0 .left - z * d.disk.filling.1| ≤ 2 := by
  obtain ⟨δ, hδ, hs⟩ := h.seeds a
  filter_upwards [hf, caller_ev h a, hs] with n h1 ⟨d, h2, h3, h4, u, h5⟩ h6
  have hc := h1.trans h2
  obtain ⟨k1, k2, hk⟩ := target_place hc h5
  obtain ⟨z, hz⟩ := source_place (P := P n) (U := pairAreaUnit (P n)) hc h2 h3 fun hfr => hδ.le.trans (h6 d h2 hfr)
  have hr := P1645.rimLen_eq hc
  refine ⟨d, h2, hc, h3, h4, hr, u, h5, k1, z + k2, ?_⟩
  have hk' : (targetAt (x n) e : ℝ) = d.sourceIndex + sideLen (x n) e 0 .left + 1 + k2 * d.disk.filling.1 := by
    rw [hr] at hk; exact_mod_cast hk
  rw [hk']
  push_cast
  rw [abs_le] at hz ⊢
  constructor <;> linarith [hz.1, hz.2]

/-- **The target in the limit.** -/
theorem target_spot {N : ℕ} (hN : ∀ᶠ n in atTop, ∀ d, finiteCaller (x n) a = some d → d.target (x n).2.1 = d.targetAt (x n).2.1 N) :
    ∃ z : ℤ, labelAt t a N * perimOf (t a) - (sourceOf (t a) * perimOf (t a) + leftOf (t a)) = z * perimOf (t a) := by
  obtain ⟨H, g, hF⟩ := h.base
  have hp := per_ev h.fine.good h.seq H a
  refine whole (ε := fun n => 2 / P n) (((label_lim h a N).mul hp).sub (((source_lim h a).mul hp).add (left_lim h hf hv))) hp
    (per_pos h.fine.good a) (scale_zero h 2) ?_
  filter_upwards [target_near h hf, hN] with n ⟨d, h1, _, h3, _, _, u, h5, h6, z, hz⟩ h7
  have hP : 0 < P n := one_pos.trans (h.big n)
  have hl : (0 : ℝ) < d.disk.filling.1 := by exact_mod_cast h3
  refine ⟨z, ?_⟩
  have h8 := label_fin (P := P n) (U := pairAreaUnit (P n)) h1 ((h7 d h1).symm.trans h5)
  have h9 : osz (finiteCaller (x n) a) = d.disk.filling.1 := by rw [h1]; rfl
  have h6 : (d.disk.boundary.idxOf u : ℝ) = targetAt (x n) e := by exact_mod_cast h6
  rw [h8, h9, h6]
  rw [show (targetAt (x n) e : ℝ) / d.disk.filling.1 * (d.disk.filling.1 / P n) - (sourceOf (fin P x n a) * (d.disk.filling.1 / P n) +
    sideLen (x n) e 0 .left / P n) - z * (d.disk.filling.1 / P n) =
    (targetAt (x n) e - sourceOf (fin P x n a) * d.disk.filling.1 - sideLen (x n) e 0 .left - z * d.disk.filling.1) / P n by field_simp; ring,
    abs_div, abs_of_pos hP]
  exact div_le_div_of_nonneg_right hz hP.le

omit hv in
/-- A label which is there in a child without a source of its own, at finite size. -/
theorem kid_label {b : S12.Address} {j : ℕ} (hI : Inherits t b) (hj : Present t b j) {I : ℕ → ℕ}
    (hk : ∀ᶠ n in atTop, ∃ ev d, (requestTrace (x n) a)[I n]? = some ev ∧ finiteCaller (x n) a = some d ∧
      finiteCaller (x n) b = some (detachedCaller (x n).2.1 d ev)) :
    ∀ᶠ n in atTop, ∃ d d' u, ∃ ev : PeelEvent (ST1.representative (x n).2.1.1.1), finiteCaller (x n) a = some d ∧ mosaicCaller (x n) e = some d ∧
      finiteCaller (x n) b = some d' ∧ (mosaicTrace (x n) e)[I n]? = some ev ∧ d'.disk = ev.child ∧ 0 < ev.child.filling.1 ∧
      (detachedCaller (x n).2.1 d ev).fresh = false ∧ u ∈ d.originalRim ∧ u ∈ ev.child.boundary ∧
      d.targetAt (x n).2.1 j = some u ∧ d'.targetAt (x n).2.1 j = some u := by
  obtain ⟨δ, hδ, hs⟩ := h.seeds b
  have hsrc := (source_lim h b).eventually_lt_const (show sourceOf (t b) < δ by rw [hI.2]; exact hδ)
  filter_upwards [hk, hf, caller_ev h a, caller_ev h b, hs, hsrc, (label_lim h b j).eventually_lt_const hj]
    with n ⟨ev, d, q1, q2, q3⟩ h1 ⟨d₁, r1, r2, r3, _⟩ ⟨d', s1, s2, s3, _⟩ h4 h5 h6
  change finiteCaller (x n) a = _ at q2
  change finiteCaller (x n) b = _ at q3
  cases q2.symm.trans r1
  cases q3.symm.trans s1
  have hdisk : (detachedCaller (x n).2.1 d ev).disk = ev.child := P505.detachedCaller_disk _ _ _
  have hfr : (detachedCaller (x n).2.1 d ev).fresh = false := by
    by_contra hfr
    have hfr : (detachedCaller (x n).2.1 d ev).fresh = true := by simpa using hfr
    have h7 := h4 _ q3 hfr
    have h8 : sourceOf (fin P x n b) = sourceSeed (x n).2.1.2 (detachedCaller (x n).2.1 d ev).disk.key := by
      simp only [sourceOf, fin, finitePrimary, q3, callerNode, Sum.elim_inr]
      rw [ite_eq_left ⟨hfr, s2⟩]
    linarith
  have hsame : (detachedCaller (x n).2.1 d ev).poolKey = d.poolKey ∧ (detachedCaller (x n).2.1 d ev).originalRim = d.originalRim := by
    rcases P957.detached_shape (x n).2.1 d ev with ⟨pos, h7⟩ | ⟨-, h7⟩
    · rw [h7] at hfr; cases hfr
    · rw [h7]; exact ⟨rfl, rfl⟩
  obtain ⟨u, u1, u2⟩ := all_targets (x := x n) s3 j
  have h7 := label_fin (P := P n) (U := pairAreaUnit (P n)) q3 u1
  have h8 : labelAt (fin P x n) b j < 1 := h6
  rw [h7, div_lt_one (by exact_mod_cast s2)] at h8
  have h9 : u ∈ ev.child.boundary := by
    rw [← hdisk, ← List.idxOf_lt_length_iff, P656.boundary_length]
    exact_mod_cast h8
  exact ⟨d, _, u, ev, q2, h1.trans q2, q3, by rw [P1374.trace_same h1]; exact q1, hdisk, hdisk ▸ s2, hfr, hsame.2 ▸ u2, h9,
    (P1337.targetAt_congr hsame.1 hsame.2 j) ▸ u1, u1⟩

/-- **A label of a child which keeps the labels**, in the limit. -/
theorem child_spot {k j : ℕ} (hI : Inherits t (childAddress a k)) (hj : Present t (childAddress a k) j) :
    ∃ τ, G (path v) τ ≠ 0 ∧ |G (path v) τ| = perimOf (t (childAddress a k)) ∧ ∃ z : ℤ, labelAt t a j * perimOf (t a) -
      (sourceOf (t a) * perimOf (t a) + leftOf (t a) +
        shift (path v) τ (labelAt t (childAddress a k) j * perimOf (t (childAddress a k))) (perimOf (t (childAddress a k)))) = z * perimOf (t a) := by
  obtain ⟨H, g, hF⟩ := h.base
  set b := childAddress a k
  obtain ⟨I, τ, h0, hAt, hk⟩ := P1483.kid_step g hF hv k
  have hk : ∀ᶠ n in atTop, ∃ ev d, (requestTrace (x n) a)[I n]? = some ev ∧ finiteCaller (x n) a = some d ∧
      finiteCaller (x n) b = some (detachedCaller (x n).2.1 d ev) := hk
  have hτ := jump_life h hv h0
  have hpa := per_ev h.fine.good h.seq H a
  have hpb := per_ev h.fine.good h.seq H b
  have hT0 := T_atTop (p := seqData P x t H) g.scale
  have hI0 := P1374.at_tendsto g hv hAt
  -- the size of the jump
  have hsize : perimOf (t b) = |G (path v) τ| := by
    refine tendsto_nhds_unique hpb ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hk, hAt.size g hv (show 0 < ε / 3 by positivity), P1693.child_near h.seq a (show 0 < ε / 3 by positivity)]
      with n ⟨ev, d, q1, q2, q3⟩ h4 h5
    have h6 := h4 ev q1
    have h7 := h5 _ ev q1
    change finiteCaller (x n) b = _ at q3
    change abs ((stepSize ev.step : ℝ) / P n - |G (path v) τ|) ≤ ε / 3 at h6
    have h8 : osz (finiteCaller (x n) b) = ev.child.filling.1 := (congrArg osz q3).trans (P1693.osz_kid _ d ev)
    rw [Real.dist_eq, h8, abs_lt]
    rw [abs_le] at h6 h7
    constructor <;> linarith [h6.1, h6.2, h7.1, h7.2]
  refine ⟨τ, h0, hsize.symm, ?_⟩
  have step := kid_label h hf hI hj hk
  -- which side
  have conv : ∀ᶠ n in atTop, ∀ d, mosaicCaller (x n) e = some d → ∀ i ≤ (mosaicTrace (x n) e).length, ∀ s,
      sideLen (x n) e i s = len (seqData P x t H) () a n i (num s) := by
    filter_upwards [hf] with n h1 d h2 i hi s using P1644.sideLen_eq (p := seqData P x t H) (ω := ()) h2 h1 hi s
  have hside : ∀ᶠ n in atTop, ∀ d, mosaicCaller (x n) e = some d → I n < (mosaicTrace (x n) e).length →
      if J (sw v 0) τ then sideLen (x n) e (I n + 1) .right = sideLen (x n) e (I n) .right
      else sideLen (x n) e (I n + 1) .left = sideLen (x n) e (I n) .left := by
    by_cases hJ : J (sw v 0) τ
    · filter_upwards [conv, still g hv hτ h0 hAt (s := 1) (s' := 0) (by decide) hJ] with n h1 h2 d h3 h4
      rw [ite_eq_left hJ, h1 d h3 _ h4, h1 d h3 _ h4.le]; exact h2.symm
    · obtain ⟨i, hi⟩ := jump_some h0
      have hi : J (sw v 1) τ := by
        fin_cases i
        · exact (hJ hi).elim
        · exact hi
      filter_upwards [conv, still g hv hτ h0 hAt (s := 0) (s' := 1) (by decide) hi] with n h1 h2 d h3 h4
      rw [ite_eq_right hJ, h1 d h3 _ h4, h1 d h3 _ h4.le]; exact h2.symm
  have hlen : ∀ s, Tendsto (fun n => (sideLen (x n) e (I n) s : ℝ) / P n) atTop (𝓝 (Function.leftLim (sw v (num s)) τ)) := fun s => by
    refine (lim_before g hv hτ h0 hAt le_rfl hI0 (.of_forall fun _ => le_rfl) (num s)).congr' ?_
    filter_upwards [conv, step] with n h1 ⟨d, d', u, ev, _, h2, _, h3, _⟩
    exact congrArg (fun k : ℕ => (k : ℝ) / P n) (h1 d h2 _ (List.getElem?_eq_some_iff.1 h3).1.le s).symm
  -- the limit of the shift
  let sh : ℕ → ℝ := fun n => if J (sw v 0) τ then labelAt (fin P x n) b j * (osz (finiteCaller (x n) b) / P n) - sideLen (x n) e (I n) .left / P n
    else labelAt (fin P x n) b j * (osz (finiteCaller (x n) b) / P n) + sideLen (x n) e (I n) .right / P n - osz (finiteCaller (x n) b) / P n
  have hsh : Tendsto sh atTop (𝓝 (shift (path v) τ (labelAt t b j * perimOf (t b)) (perimOf (t b)))) := by
    unfold shift
    by_cases hJ : J (sw v 0) τ
    · simp only [sh, ite_eq_left hJ]
      exact ((label_lim h b j).mul hpb).sub (hlen .left)
    · simp only [sh, ite_eq_right hJ]
      exact (((label_lim h b j).mul hpb).add (hlen .right)).sub hpb
  refine whole (ε := fun n => 3 / P n) (((label_lim h a j).mul hpa).sub ((((source_lim h a).mul hpa).add (left_lim h hf hv)).add hsh)) hpa
    (per_pos h.fine.good a) (scale_zero h 3) ?_
  filter_upwards [target_near h hf, step, hside] with n ⟨d, h1, h2, h3, _, hr, u₀, _, _, z, hz⟩ ⟨d₁, d', u, ev, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11⟩ h4
  cases h1.symm.trans k1
  have hP : 0 < P n := one_pos.trans (h.big n)
  have hl : (0 : ℝ) < d.disk.filling.1 := by exact_mod_cast h3
  have hl' : (0 : ℝ) < ev.child.filling.1 := by exact_mod_cast k6
  have h4 := h4 d h2 (List.getElem?_eq_some_iff.1 k4).1
  obtain ⟨s, -, hne, y, hy⟩ := child_label h2 k4 k7 k8 k9
  have e1 := label_fin (P := P n) (U := pairAreaUnit (P n)) k1 k10
  have e2 := label_fin (P := P n) (U := pairAreaUnit (P n)) k3 k11
  have e3 : osz (finiteCaller (x n) a) = d.disk.filling.1 := by rw [h1]; rfl
  have e4 : osz (finiteCaller (x n) b) = ev.child.filling.1 := by rw [k3, ← k5]; rfl
  rw [k5] at e2
  rw [hr] at hy
  refine ⟨z + y, ?_⟩
  have hs : (if J (sw v 0) τ then s = .left else s = .right) := by
    split_ifs with hJ
    · rw [ite_eq_left hJ] at h4
      cases s with
      | left => rfl
      | right => exact (hne h4).elim
    · rw [ite_eq_right hJ] at h4
      cases s with
      | left => exact (hne h4).elim
      | right => rfl
  have key : ∃ r : ℝ, |r| ≤ 1 ∧ (d.disk.boundary.idxOf u : ℝ) = targetAt (x n) e + y * d.disk.filling.1 + sh n * P n + r := by
    simp only [sh, e2, e4]
    by_cases hJ : J (sw v 0) τ
    · rw [ite_eq_left hJ] at hs ⊢
      subst hs
      refine ⟨0, by simp, ?_⟩
      have hy : (d.disk.boundary.idxOf u : ℝ) = targetAt (x n) e + y * d.disk.filling.1 +
        ((ev.child.boundary.idxOf u : ℝ) - sideLen (x n) e (I n) .left) := by exact_mod_cast hy
      rw [hy]; field_simp; ring
    · rw [ite_eq_right hJ] at hs ⊢
      subst hs
      refine ⟨1, by simp, ?_⟩
      have hy : (d.disk.boundary.idxOf u : ℝ) = targetAt (x n) e + y * d.disk.filling.1 +
        (1 + (ev.child.boundary.idxOf u : ℝ) + sideLen (x n) e (I n) .right - ev.child.filling.1) := by exact_mod_cast hy
      rw [hy]; field_simp; ring
  obtain ⟨r, hr1, hr2⟩ := key
  rw [e1, e3]
  have e5 : (d.disk.boundary.idxOf u : ℝ) / d.disk.filling.1 * (d.disk.filling.1 / P n) - (sourceOf (fin P x n a) * (d.disk.filling.1 / P n) +
      sideLen (x n) e 0 .left / P n + sh n) - ((z + y : ℤ) : ℝ) * (d.disk.filling.1 / P n) =
      ((targetAt (x n) e - sourceOf (fin P x n a) * d.disk.filling.1 - sideLen (x n) e 0 .left - z * d.disk.filling.1) + r) / P n := by
    rw [hr2]; push_cast; field_simp; ring
  rw [e5, abs_div, abs_of_pos hP]
  refine div_le_div_of_nonneg_right ?_ hP.le
  rw [abs_le] at hz hr1 ⊢
  constructor <;> linarith [hz.1, hz.2, hr1.1, hr1.2]

end
end CriticalFK.P1697
#print axioms CriticalFK.P1697.child_spot
#print axioms CriticalFK.P1697.target_spot
