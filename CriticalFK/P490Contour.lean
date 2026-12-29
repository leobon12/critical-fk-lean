import CriticalFK.P490Climb

/-! P490: frontier vertices with the same limit are joined; the contact relation is used here. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P490
open S48 S08 S09 F14

variable {Ω : Type} [MeasurableSpace Ω]
variable {T : TreeSpace Ω} {ω : Ω} {L : LevelData} {F : ChildFrames L}
  {J : ∀ n, I01.JoinedDisk (L.x n).1.1 (L.x n).1.2} {G : ∀ n, Cap (J n) → ℂ} {U : Ultrafilter ℕ}
  {c : ℕ → ℕ → SideLengths} {E : ∀ n, ℕ → Piece (L.x n).1} {l : ℕ → ℝ≥0 ≃o ℝ≥0}

/-- A sequence of occurrences which represents one occurrence of the completed contour. -/
def Rep (L : LevelData) (v : S07.CornerPath) (c : ℕ → ℕ → SideLengths) (U : Ultrafilter ℕ) (l : ℕ → ℝ≥0 ≃o ℝ≥0)
    (u : S07.Occurrence v) (i : ℕ → ℕ) (a : Side) (m : ℕ → ℕ) : Prop :=
  Ok L c U i a m ∧
  ((∃ t p, Mid L v U l i t p ∧ continuumSide a = u.val.1 ∧
      Tendsto (fun n => (m n : ℝ) / L.size n) U (𝓝 (S07.occurrenceHeight u)) ∧
      ∀ s ∈ uIcc u.val.2 (stateCoordinate v u.val.1 t p), S07.occurrenceHeight u ≤ S07.contourHeight v u.val.1 s) ∨
    (S07.IsTargetCopy v u ∧ (Setup.Late L v U i ∨ ((∃ t p, Mid L v U l i t p) ∧
      Tendsto (fun n => (m n : ℝ) / L.size n) U (𝓝 0)))))

theorem side_surj (a : S07.Side) : ∃ b : Side, continuumSide b = a := by
  cases a; exacts [⟨.left, rfl⟩, ⟨.right, rfl⟩]

namespace Setup
variable (S : Setup T ω L F J G U c E l)
include S

theorem clock_time {i : ℕ → ℕ} {H : ℝ≥0} (hH : (H : ℝ≥0∞) < (T.path ω).1)
    (h : ∀ᶠ n in U, (i n : ℝ) < H * F05.peelingTime (L.size n)) : ∃ t p, Mid L (T.path ω) U l i t p := by
  obtain ⟨H', h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hH
  have hF := S.frame H' h2
  obtain ⟨t, ht, h3⟩ := P187.exists_limit (U := U) (s := fun n => P187.tm (L.size n) (i n)) (H := H) (by
    filter_upwards [h] with n hn
    rw [← NNReal.coe_le_coe, P187.coe_tm (hF.one n), div_le_iff₀ (P165.time_pos (hF.one n))]
    exact hn.le)
  obtain ⟨p, hp⟩ := hF.exists_at (i := i) (ht.trans_lt (ENNReal.coe_lt_coe.1 h1))
    ((NNReal.tendsto_coe.2 h3).congr fun n => P187.coe_tm (hF.one n) _)
  exact ⟨t, p, (ENNReal.coe_lt_coe.2 hp.1).trans h2, hp.2⟩

theorem mid_or_late (i : ℕ → ℕ) : (∃ t p, Mid L (T.path ω) U l i t p) ∨ Late L (T.path ω) U i := by
  by_cases h : Late L (T.path ω) U i
  · exact Or.inr h
  · unfold Late at h
    rw [not_forall] at h
    obtain ⟨H, h⟩ := h
    rw [Classical.not_imp] at h
    exact Or.inl (S.clock_time h.1 ((Ultrafilter.eventually_not.2 h.2).mono fun n hn => not_le.1 hn))

/-- States which tend to a given copy. -/
theorem exists_state {t : ℝ≥0} {p : Bool} (ht : (t : ℝ≥0∞) < (T.path ω).1) (h0 : p = false → 0 < t) :
    ∃ i, Mid L (T.path ω) U l i t p := by
  obtain ⟨H, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
  have hF := S.frame H h2
  have htH := ENNReal.coe_lt_coe.1 h1
  have hl : Tendsto (fun n => (l n t : ℝ)) U (𝓝 (t : ℝ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hF.near ε hε] with n hn using hn.1 t htH.le
  have hmesh : Tendsto (fun n => 1 / F05.peelingTime (L.size n)) U (𝓝 0) := by
    refine Tendsto.div_atTop tendsto_const_nhds ?_
    exact P33.tendsto_peelingTime.comp S.size_lim
  have hstep : ∀ n i, (P187.tm (L.size n) (i + 1) : ℝ) = P187.tm (L.size n) i + 1 / F05.peelingTime (L.size n) := fun n i => by
    rw [P187.coe_tm (hF.one n), P187.coe_tm (hF.one n)]; push_cast; ring
  let k : ℕ → ℕ := fun n => P165.count (L.size n) (l n t)
  have hk1 : ∀ n, (P187.tm (L.size n) (k n) : ℝ) ≤ l n t := fun n =>
    NNReal.coe_le_coe.2 ((P187.le_count (hF.one n)).1 le_rfl)
  have hk2 : ∀ n, (l n t : ℝ) < P187.tm (L.size n) (k n + 1) := fun n => by
    refine NNReal.coe_lt_coe.2 (not_le.1 fun h => ?_)
    have := (P187.le_count (hF.one n)).2 h
    exact absurd this (by simp [k])
  cases p
  · have ht0 : (0 : ℝ) < t := by exact_mod_cast h0 rfl
    have hpos : ∀ᶠ n in U, 0 < k n := by
      filter_upwards [hl.eventually (lt_mem_nhds (half_lt_self ht0)), hmesh.eventually (gt_mem_nhds (half_pos ht0))] with n h3 h4
      by_contra h5
      have h6 := hk2 n
      rw [hstep, show k n = 0 by omega] at h6
      have h7 : (P187.tm (L.size n) 0 : ℝ) = 0 := by simp [P187.tm]
      rw [h7] at h6; linarith
    have hsub : ∀ᶠ n in U, (P187.tm (L.size n) (k n) : ℝ) = P187.tm (L.size n) (k n - 1) + 1 / F05.peelingTime (L.size n) := by
      filter_upwards [hpos] with n hn
      rw [← hstep, Nat.sub_add_cancel hn]
    refine ⟨fun n => k n - 1, ht, (hF.time_limit htH).2 ?_, Or.inr ⟨rfl, ?_⟩⟩
    · have h3 : Tendsto (fun n => (l n t : ℝ) - 2 * (1 / F05.peelingTime (L.size n))) U (𝓝 (t : ℝ)) := by
        simpa using hl.sub (hmesh.const_mul 2)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h3 hl ?_ ?_ <;> filter_upwards [hsub] with n hn <;>
        rw [← P187.coe_tm (hF.one n)] <;> have h4 := hk1 n <;> have h5 := hk2 n <;> rw [hstep] at h5 <;>
        have h6 := one_div_pos.2 (P165.time_pos (hF.one n)) <;> linarith
    · filter_upwards [hsub] with n hn
      rw [P187.clock, OrderIso.symm_apply_lt, ← NNReal.coe_lt_coe]
      have h4 := hk1 n
      have h6 := one_div_pos.2 (P165.time_pos (hF.one n)); linarith
  · refine ⟨fun n => k n + 1, ht, (hF.time_limit htH).2 ?_, Or.inl ⟨rfl, Eventually.of_forall fun n => ?_⟩⟩
    · have h3 : Tendsto (fun n => (l n t : ℝ) + 1 / F05.peelingTime (L.size n)) U (𝓝 (t : ℝ)) := by
        simpa using hl.add hmesh
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl h3 (fun n => ?_) (fun n => ?_) <;>
        simp only [] <;> rw [← P187.coe_tm (hF.one n)] <;> have h4 := hk1 n <;> have h5 := hk2 n
      · exact h5.le
      · rw [hstep]; linarith
    · rw [P187.clock, OrderIso.le_symm_apply, ← NNReal.coe_le_coe]
      exact (hk2 n).le

/-- Heights with a given limit below the side of a state. -/
theorem exists_height {i : ℕ → ℕ} {t : ℝ≥0} {p : Bool} (hi : Mid L (T.path ω) U l i t p) (a : Side) {h : ℝ} (h0 : 0 ≤ h)
    (h1 : h ≤ stateHeight (T.path ω) (continuumSide a) t p) :
    ∃ m, Ok L c U i a m ∧ Tendsto (fun n => (m n : ℝ) / L.size n) U (𝓝 h) := by
  refine ⟨fun n => min ⌊h * L.size n⌋₊ ((c n (i n)).get a), (S.mid_ok hi).mono fun n hn => ⟨hn, min_le_right _ _⟩, ?_⟩
  have h2 : Tendsto (fun n => (⌊h * (L.size n : ℝ)⌋₊ : ℝ) / L.size n) U (𝓝 h) :=
    (tendsto_nat_floor_mul_div_atTop h0).comp S.size_lim
  have h3 := h2.min (S.mid_side hi a)
  rw [min_eq_left h1] at h3
  refine h3.congr fun n => ?_
  simp only [Nat.cast_min]
  rw [min_div_div_right (by positivity)]

theorem image_nonneg (u : S07.Occurrence (T.path ω)) : 0 ≤ S07.occurrenceHeight u := P183.height_nonneg S.label.1 _ u.2.1

theorem rep_exists (u : S07.Occurrence (T.path ω)) : ∃ i a m, Rep L (T.path ω) c U l u i a m := by
  by_cases h : S07.IsTargetCopy (T.path ω) u
  · exact ⟨fun _ => 0, .left, fun _ => 0, ok_zero (by simp), Or.inr ⟨h, Or.inr ⟨⟨_, _, S.mid_zero⟩, by simp⟩⟩⟩
  unfold S07.IsTargetCopy at h; push Not at h
  obtain ⟨a, ha⟩ := side_surj u.val.1
  obtain ⟨t, p, h1, h2, h3⟩ := coord_exists S.label.1 u.val.1 (u.2.1.lt_of_ne' h.1) (u.2.2.lt_of_ne h.2)
  obtain ⟨i, hi⟩ := S.exists_state h1 h2
  obtain ⟨m, hm, hm'⟩ := S.exists_height hi a (h := S07.occurrenceHeight u) (S.image_nonneg u)
    (by rw [ha]; exact (h3 _ right_mem_uIcc).trans_eq (P183.height_state S.label _ p h1 h2))
  exact ⟨i, a, m, hm, Or.inl ⟨t, p, hi, ha, hm', h3⟩⟩

theorem rep_lim {u : S07.Occurrence (T.path ω)} {i m : ℕ → ℕ} {a : Side} (h : Rep L (T.path ω) c U l u i a m) :
    Tendsto (fun n => G n (vx L J c E i a m n)) U (𝓝 (S07.occurrenceImage (T.branch ω) u)) := by
  obtain ⟨h0, ⟨t, p, h1, h2, h3, h4⟩ | ⟨h1, h2⟩⟩ := h
  · rw [image_state S.label u h1.1 h4, ← h2]; exact S.label_limit h1 h0 h3
  · rw [target_image S.label h1]; exact (S.to_target h0 h2).lim

theorem rep_target {u : S07.Occurrence (T.path ω)} {i m : ℕ → ℕ} {a : Side} (h : Rep L (T.path ω) c U l u i a m)
    (hu : S07.occurrenceHeight u = 0) : Near J G U ((T.branch ω).parent.chart (T.branch ω).parent.target) (vx L J c E i a m)
      (vx L J c E (fun _ => 0) .left fun _ => 0) := by
  obtain ⟨h0, ⟨t, p, h1, h2, h3, h4⟩ | ⟨h1, h2⟩⟩ := h
  · exact S.to_target h0 (Or.inr ⟨⟨t, p, h1⟩, hu ▸ h3⟩)
  · exact S.to_target h0 h2

/-- Representatives of two linked occurrences are joined. -/
theorem rep_link {u w : S07.Occurrence (T.path ω)} (h : S07.DirectLink (T.path ω) u w) {i j m m' : ℕ → ℕ} {a a' : Side}
    (hu : Rep L (T.path ω) c U l u i a m) (hw : Rep L (T.path ω) c U l w j a' m') :
    Near J G U (S07.occurrenceImage (T.branch ω) u) (vx L J c E i a m) (vx L J c E j a' m') := by
  have h0 : S07.occurrenceHeight u = 0 →
      Near J G U (S07.occurrenceImage (T.branch ω) u) (vx L J c E i a m) (vx L J c E j a' m') := by
    intro h1
    have h2 := S.rep_target hu h1
    rw [tendsto_nhds_unique (S.rep_lim hu) h2.lim]
    exact h2.trans (S.rep_target hw (h.2.1 ▸ h1)).symm
  obtain ⟨hu0, ⟨t, p, h1, h2, h3, h4⟩ | ⟨h1, h2⟩⟩ := id hu
  swap
  · exact h0 (target_height S.label.1 h1)
  obtain ⟨hw0, ⟨s, q, k1, k2, k3, k4⟩ | ⟨k1, k2⟩⟩ := id hw
  swap
  · exact h0 (h.2.1.trans (target_height S.label.1 k1))
  obtain rfl : a = a' := by
    have := h2.trans (h.1.trans k2.symm)
    cases a <;> cases a' <;> first | rfl | cases this
  rw [← h.1, ← h.2.1] at k4
  rw [← h.2.1] at k3
  obtain ⟨-, h5⟩ := S.same_side h1 k1 hu0 hw0 h3 k3 (fun r hr => by
    rw [h2] at hr ⊢
    have h6 := uIcc_subset_uIcc_union_uIcc (b := u.val.2) hr
    rcases h6 with h6 | h6
    · exact h4 r (by rwa [uIcc_comm])
    · rcases uIcc_subset_uIcc_union_uIcc (b := w.val.2) h6 with h7 | h7
      · exact h.2.2 r h7
      · exact k4 r h7)
  rw [image_state S.label u h1.1 h4, ← h2]; exact h5

theorem link_refl (u : S07.Occurrence (T.path ω)) : S07.DirectLink (T.path ω) u u :=
  ⟨rfl, rfl, fun r hr => by
    obtain rfl : r = u.val.2 := by simpa using hr
    exact le_rfl⟩

theorem tip_label {i : ℕ → ℕ} {t : ℝ≥0} {p : Bool} (hi : Mid L (T.path ω) U l i t p) (a : Side) :
    Tendsto (fun n => G n (vx L J c E i a (fun n => (c n (i n)).get a) n)) U (𝓝 ((T.branch ω).exploration.geometry.trunk t)) := by
  have h1 := S.label_limit hi ((S.mid_ok hi).mono fun n hn => ⟨hn, le_rfl⟩) (S.mid_side hi a)
  have h2 := P183.coordinate_mem S.label (continuumSide a) p hi.1
  have h3 := P183.point_state S.label (continuumSide a) p hi.1 (mid_pos hi)
  have h4 : branchPoint (T.branch ω) (continuumSide a) (stateCoordinate (T.path ω) (continuumSide a) t p) =
      Bstate (T.branch ω) (continuumSide a) t p (stateHeight (T.path ω) (continuumSide a) t p) :=
    P183.point_eq_B S.label _ ⟨zero_le_one.trans h2.1, le_rfl, h2.2.le, P183.height_state S.label _ p hi.1 (mid_pos hi),
      fun s hs => by
        obtain rfl := le_antisymm hs.2 hs.1
        exact (P183.height_state S.label _ p hi.1 (mid_pos hi)).ge⟩
  rw [← h4] at h1
  exact (congrArg _ h3).le.trans' (by exact h1) |> fun h => h

theorem tip_join {i j : ℕ → ℕ} {t : ℝ≥0} {p q : Bool} (hi : Mid L (T.path ω) U l i t p) (hj : Mid L (T.path ω) U l j t q)
    (a a' : Side) : Near J G U ((T.branch ω).exploration.geometry.trunk t) (vx L J c E i a fun n => (c n (i n)).get a)
      (vx L J c E j a' fun n => (c n (j n)).get a') := by
  wlog hij : ∀ᶠ n in U, i n ≤ j n generalizing i j p q a a'
  · exact (this hj hi a' a (((U.em fun n => i n ≤ j n).resolve_left hij).mono fun n hn => (not_le.1 hn).le)).symm
  refine S.tips_join hij (S.mid_ok hj) (fun k hk a => ?_) a a'
  have h1 : Tendsto (fun n => P187.clock (l n) (L.size n) (k n)) U (𝓝 t) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hi.2.1 hj.2.1 (hk.mono fun n hn => P187.clock_mono hn.1)
      (hk.mono fun n hn => P187.clock_mono hn.2)
  obtain ⟨q', hq⟩ := P187.exists_copy (U := U) (s := fun n => P187.clock (l n) (L.size n) (k n)) (t := t)
  exact S.tip_label ⟨hi.1, h1, hq⟩ a

theorem rep_tip {u : S07.Occurrence (T.path ω)} {t : ℝ≥0} (h : S07.IsTipCopy (T.path ω) t u) :
    ∃ i a p, Mid L (T.path ω) U l i t p ∧ Rep L (T.path ω) c U l u i a fun n => (c n (i n)).get a := by
  obtain ⟨p, h1, h2⟩ : ∃ p : Bool, u.val.2 = stateCoordinate (T.path ω) u.val.1 t p ∧ (p = false → 0 < t) := by
    rcases eq_or_ne t 0 with rfl | h0
    · refine ⟨true, ?_, by simp⟩
      have := P183.no_duration_zero (T.path ω) u.val.1
      rcases h.2 with h | h <;> simp [stateCoordinate, h, this.1, this.2]
    · rcases h.2 with h | h
      · exact ⟨false, by simpa [stateCoordinate] using h, fun _ => pos_iff_ne_zero.2 h0⟩
      · exact ⟨true, by simpa [stateCoordinate] using h, by simp⟩
  obtain ⟨a, ha⟩ := side_surj u.val.1
  obtain ⟨i, hi⟩ := S.exists_state h.1 h2
  have h3 : S07.occurrenceHeight u = stateHeight (T.path ω) u.val.1 t p := by
    unfold S07.occurrenceHeight; rw [h1]; exact P183.height_state S.label _ p h.1 h2
  refine ⟨i, a, p, hi, (S.mid_ok hi).mono fun n hn => ⟨hn, le_rfl⟩, Or.inl ⟨t, p, hi, ha, ?_, ?_⟩⟩
  · rw [h3, ← ha]; exact S.mid_side hi a
  · rw [← h1, uIcc_self]; rintro s rfl; exact le_rfl

/-- **All representatives of one contact class are joined.** -/
theorem rep_contact {u w : S07.Occurrence (T.path ω)} (h : S07.Contact (T.path ω) u w) :
    ∀ {i j m m' : ℕ → ℕ} {a a' : Side}, Rep L (T.path ω) c U l u i a m → Rep L (T.path ω) c U l w j a' m' →
      Near J G U (S07.occurrenceImage (T.branch ω) u) (vx L J c E i a m) (vx L J c E j a' m') := by
  induction h with
  | rel u w h =>
    intro i j m m' a a' hu hw
    rcases h with h | ⟨t, h1, h2⟩ | ⟨h1, h2⟩
    · exact S.rep_link h hu hw
    · obtain ⟨i', b, p, h3, h4⟩ := S.rep_tip h1
      obtain ⟨j', b', q, h5, h6⟩ := S.rep_tip h2
      have h7 := S.tip_join h3 h5 b b'
      have h8 := S.rep_link (S.link_refl w) h6 hw
      rw [← tendsto_nhds_unique (S.rep_lim h4) h7.lim] at h7
      rw [← tendsto_nhds_unique h7.symm.lim (S.rep_lim h6)] at h8
      exact ((S.rep_link (S.link_refl u) hu h4).trans h7).trans h8
    · have h3 := S.rep_target hu (target_height S.label.1 h1)
      rw [tendsto_nhds_unique (S.rep_lim hu) h3.lim]
      exact h3.trans (S.rep_target hw (target_height S.label.1 h2)).symm
  | refl u => exact fun hu hw => S.rep_link (S.link_refl u) hu hw
  | symm u w _ ih =>
    intro i j m m' a a' hu hw
    have h1 := ih hw hu
    rw [tendsto_nhds_unique (S.rep_lim hu) h1.symm.lim]; exact h1.symm
  | trans u v w _ _ ih1 ih2 =>
    intro i j m m' a a' hu hw
    obtain ⟨k, b, m'', hv⟩ := S.rep_exists (c := c) v
    have h1 := ih1 hu hv
    have h2 := ih2 hv hw
    rw [← tendsto_nhds_unique h1.symm.lim (S.rep_lim hv)] at h2
    exact h1.trans h2

/-- Every convergent frontier sequence represents an occurrence. -/
theorem rep_of {i m : ℕ → ℕ} {a : Side} (hm : Ok L c U i a m) : ∃ u, Rep L (T.path ω) c U l u i a m := by
  rcases S.mid_or_late i with ⟨t, p, h⟩ | h
  · obtain ⟨h', -, h1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := stateHeight (T.path ω) (continuumSide a) t p + 1)).ultrafilter_le_nhds
      (U.map fun n => (m n : ℝ) / L.size n) (by
        simp only [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
        filter_upwards [hm, (S.mid_side h a).eventually (gt_mem_nhds (lt_add_one _))] with n h1 h2
        exact ⟨by positivity, (div_le_div_of_nonneg_right (by exact_mod_cast h1.2) (by positivity)).trans h2.le⟩)
    have h1 : Tendsto (fun n => (m n : ℝ) / L.size n) U (𝓝 h') := h1
    obtain ⟨h2, h3⟩ := S.height_le h hm h1
    have h4 := P183.coordinate_mem S.label (continuumSide a) p h.1
    obtain ⟨r, hr⟩ := P183.choices_nonempty S.label (continuumSide a) (zero_le_one.trans h4.1) h4.2.le h2
      (h3.trans_eq (P183.height_state S.label _ p h.1 (mid_pos h)).symm)
    refine ⟨⟨(continuumSide a, r), hr.1, hr.2.1.trans hr.2.2.1⟩, hm, Or.inl ⟨t, p, h, rfl, ?_, ?_⟩⟩
    · exact (congrArg 𝓝 hr.2.2.2.1.symm).le.trans' h1
    · intro s hs
      have hs' : s ∈ Icc r _ := (uIcc_of_le hr.2.1).le hs
      exact hr.2.2.2.1.trans_le (hr.2.2.2.2 s hs')
  · exact ⟨⟨(continuumSide a, 0), le_rfl, zero_le_one.trans (P183.one_lt_end S.label.1 _).le⟩, hm,
      Or.inr ⟨Or.inl rfl, Or.inl h⟩⟩

theorem frontier_image {i m : ℕ → ℕ} {a : Side} (hm : Ok L c U i a m) {z : ℂ}
    (hz : Tendsto (fun n => G n (vx L J c E i a m n)) U (𝓝 z)) : ∃ u, z = S07.occurrenceImage (T.branch ω) u := by
  obtain ⟨u, hu⟩ := S.rep_of hm
  exact ⟨u, tendsto_nhds_unique hz (S.rep_lim hu)⟩

/-- **Two frontier sequences with one limit are joined near it.** -/
theorem frontier_join {i j m m' : ℕ → ℕ} {a a' : Side} (hm : Ok L c U i a m) (hm' : Ok L c U j a' m') {z : ℂ}
    (hz : Tendsto (fun n => G n (vx L J c E i a m n)) U (𝓝 z)) (hz' : Tendsto (fun n => G n (vx L J c E j a' m' n)) U (𝓝 z)) :
    Near J G U z (vx L J c E i a m) (vx L J c E j a' m') := by
  obtain ⟨u, hu⟩ := S.rep_of hm
  obtain ⟨w, hw⟩ := S.rep_of hm'
  have h1 := tendsto_nhds_unique hz (S.rep_lim hu)
  have h2 := tendsto_nhds_unique hz' (S.rep_lim hw)
  rw [h1]
  exact S.rep_contact ((S.label.2.1 u w).1 (h1.symm.trans h2)) hu hw

end Setup
end CriticalFK.P490
