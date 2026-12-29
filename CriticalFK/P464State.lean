import CriticalFK.P464Times
import CriticalFK.P464Value
import CriticalFK.P464Past
import CriticalFK.P464Back
import CriticalFK.P466Disk

/-! P464, `Q13_grid`, 31: **the revealed layer at a time of the grid is the splitting `A2`, `F2` with its values** (`chr_state`). Deterministic. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped NNReal ENNReal Classical
namespace CriticalFK.P464
open S44 CriticalFK.P25
open P465 (Ex)
open P110 (Mo)
open S07 (geometricMarks)

variable {h : HField} {g : S05.Geometry} {s : ℝ≥0} {n : ℕ} {x : X2}

/-- The loops which the closed head meets are the loops with a contact before the capacity `s`. -/
theorem tc_iff (S : Sd h g) (K : KG s x h) : Tc s h n ↔ Met h n ∧ contact h n ≤ kap h s := by
  have hhead : (sg w1 s (S44.line h)).finiteTrace = trunkAt h '' Icc 0 (kap h s) := by
    rw [head_trace S.whole, trunk_image S.nice S.whole]
  constructor
  · rintro ⟨hn, z, hz, hzH, hzt⟩
    rw [hhead] at hzt
    obtain ⟨u, hu, rfl⟩ := hzt
    have hx : ∃ v ∈ Icc 0 u, trunkAt h v ∈ ring h n := by
      by_cases hf : trunkAt h u ∈ filling h n
      · have ho : IsOpen (filling h n) := P465.open_half (TopologicalSpace.Opens.isOpen _) (subset_closure.trans (S.nice.inside n hn))
        have hpre : IsPreconnected (trunkAt h '' Icc (0 : ℝ≥0) u) :=
          (isPreconnected_Icc (a := (0 : ℝ≥0)) (b := u)).image (trunkAt h) S.nice.cont.continuousOn
        obtain ⟨w, ⟨v, hv, rfl⟩, hw⟩ := meet_frontier hpre ho ⟨trunkAt h u, mem_image_of_mem (trunkAt h) ⟨zero_le, le_rfl⟩, hf⟩
          ⟨trunkAt h 0, mem_image_of_mem (trunkAt h) ⟨le_rfl, zero_le⟩, fun k => by
            have := (K.inn n hn).2 (subset_closure k)
            rw [trunk_zero S.nice S.whole] at this
            exact lt_irrefl (0 : ℝ) this⟩
        exact ⟨v, hv, hw⟩
      · exact ⟨u, ⟨zero_le, le_rfl⟩, hz, fun k => hf (interior_subset k)⟩
    obtain ⟨v, hv, hv'⟩ := hx
    exact ⟨⟨hn, v, hv'⟩, (show contact h n ≤ v from csInf_le (s := {u | trunkAt h u ∈ ring h n}) (OrderBot.bddBelow _) hv').trans (hv.2.trans hu.2)⟩
  · rintro ⟨hn, hle⟩
    have h1 := S.nice.contact_mem hn
    refine ⟨hn.1, trunkAt h (contact h n), frontier_subset_closure h1, (K.inn n hn.1).2 (frontier_subset_closure h1), ?_⟩
    rw [hhead]
    exact mem_image_of_mem _ ⟨zero_le, hle⟩

/-- A completed loop at a time of the grid. -/
theorem tour_tc (S : Sd h g) (K : KG s x h) (hn : Tc s h n) : ∃ a b, Ex g a b ∧ b ≤ zet h g s ∧ Tours h g n a b := by
  obtain ⟨hm, hle⟩ := (tc_iff S K).1 hn
  obtain ⟨j, ⟨a, b, hj, T⟩, -⟩ := S.tour.all n hm
  exact ⟨a, b, ⟨j, hj⟩, S.le_zet.2 ((T.still b ⟨T.lt.le, le_rfl⟩).le.trans hle), T⟩

theorem tc_tour (S : Sd h g) (K : KG s x h) {a b : ℝ≥0} (T : Tours h g n a b) (hn : Met h n) (hb : a ≤ zet h g s) : Tc s h n :=
  (tc_iff S K).2 ⟨hn, (T.still a ⟨le_rfl, T.lt.le⟩).symm.le.trans (S.le_zet.1 hb)⟩

/-- **What is not explored in the half-plane.** -/
theorem off_full (S : Sd h g) (K : KG s x h) : H \ g.full '' Icc 0 (zet h g s) = rgn (A2 s) (F2 s) x := by
  have hhead : (sg w1 s (S44.line h)).finiteTrace = trunkAt h '' Icc 0 (kap h s) := by
    rw [head_trace S.whole, trunk_image S.nice S.whole]
  have hcl : IsClosed (g.full '' Icc 0 (zet h g s)) := (isCompact_Icc.image S.tour.full.1).isClosed
  rw [K.rgn]
  refine Subset.antisymm (fun z hz => ⟨hz.1, fun hz' => hz.2 (closure_minimal ?_ hcl hz')⟩) ?_
  · refine union_subset ?_ (iUnion₂_subset fun n hn => ?_)
    · rintro w ⟨-, hw⟩
      rw [hhead, ← S.clock_zet, S.trunk_set] at hw
      obtain ⟨r, hr, rfl⟩ := hw
      exact ⟨r, ⟨zero_le, hr.1⟩, rfl⟩
    · obtain ⟨a, b, -, hb, T⟩ := tour_tc S K hn
      rw [← T.onto]
      exact image_mono fun r hr => ⟨zero_le, hr.2.trans hb⟩
  · rintro z ⟨hzH, hz⟩
    refine ⟨hzH, ?_⟩
    rintro ⟨r, hr, rfl⟩
    refine hz (subset_closure ?_)
    by_cases ht : InTour g r
    · obtain ⟨j, a, b, hj, hI⟩ := ht
      obtain ⟨n, hn, T⟩ := S.tour.tours j a b hj
      exact Or.inr (mem_iUnion₂.2 ⟨n, tc_tour S K T hn (hI.1.le.trans hr.2), T.onto ▸ mem_image_of_mem _ (Ioo_subset_Icc_self hI)⟩)
    · refine Or.inl ⟨hzH, ?_⟩
      rw [hhead, (S.tour.off r ht).1, S.tour.trunk]
      exact mem_image_of_mem _ ⟨zero_le, S.le_zet.1 hr.2⟩

section Disk
variable {p q : ℂ} (hd : GoodMarks p q) (S : Sd h g) (K : KG s x h) (c : ℝ)
include hd S K

/-- **What is not explored in the disk.** -/
theorem off_disk : IGBlueprint.D \ (revealedLayer c p q g (zet h g s)).trace = Mo p (P101.mid p q) '' rgn (A2 s) (F2 s) x := by
  have hb := mo_bij' hd
  rw [points_disk] at hb
  have ht := S.tour.full
  rw [off_D (reg_tour (marks hd) S.tour), ← off_full S K]
  show IGBlueprint.D \ S05.parentTrace (geometricMarks p q) g '' Icc 0 (zet h g s) = _
  have e : S05.parentTrace (geometricMarks p q) g '' Icc 0 (zet h g s) = Mo p (P101.mid p q) '' (g.full '' Icc 0 (zet h g s)) := by
    rw [image_image]; exact image_congr fun r _ => P465.trace_mo hd ht r
  ext w
  constructor
  · rintro ⟨hw, hn⟩
    obtain ⟨z, hz, rfl⟩ := hb.2.surjOn hw
    exact ⟨z, ⟨hz, fun k => hn (e ▸ mem_image_of_mem _ k)⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hn⟩, rfl⟩
    refine ⟨hb.2.mapsTo hz, ?_⟩
    rintro ⟨r, hr, k⟩
    have h1 : 0 < (g.full r).im := P465.im_pos hd ht (k ▸ hb.2.mapsTo hz)
    rw [P465.trace_mo hd ht] at k
    exact hn ⟨r, hr, hb.2.injOn h1 hz k⟩

omit S K in
/-- The components in the disk. -/
theorem comp_disk {z : ℂ} {j : J2} (hz : z ∈ cel (A2 s) (F2 s) x j) :
    connectedComponentIn (Mo p (P101.mid p q) '' rgn (A2 s) (F2 s) x) (Mo p (P101.mid p q) z) = Mo p (P101.mid p q) '' cel (A2 s) (F2 s) x j := by
  have hC := cls2 s
  have hb := mo_bij' hd
  have hsub : cel (A2 s) (F2 s) x j ⊆ rgn (A2 s) (F2 s) x := subset_iUnion (cel (A2 s) (F2 s) x) j
  have hop := image_open hb (hC.op x) (hC.sub x)
  have hcon : IsPreconnected (cel (A2 s) (F2 s) x j) := by rw [← comp_cel hC hz]; exact isPreconnected_connectedComponentIn
  refine Subset.antisymm ?_ ?_
  · refine IsPreconnected.subset_of_closure_inter_subset isPreconnected_connectedComponentIn (image_open hb (hC.cel_open x j) (hC.cel_sub x j))
      ⟨_, mem_connectedComponentIn (mem_image_of_mem _ (hsub hz)), mem_image_of_mem _ hz⟩ ?_
    rintro w ⟨hw, hw'⟩
    obtain ⟨v, hv, rfl⟩ := connectedComponentIn_subset _ _ hw'
    obtain ⟨i, hi⟩ := mem_iUnion.1 hv
    by_cases e : i = j
    · exact mem_image_of_mem _ (e ▸ hi)
    · exfalso
      obtain ⟨u, ⟨a, ha, rfl⟩, ⟨a', ha', k⟩⟩ := mem_closure_iff.1 hw _ (image_open hb (hC.cel_open x i) (hC.cel_sub x i)) (mem_image_of_mem _ hi)
      have := hb.2.injOn (hC.cel_sub x j ha') (hC.cel_sub x i ha) k
      exact disjoint_left.1 (hC.cel_disj x e) ha (this ▸ ha')
  · exact (hcon.image _ (hb.1.continuousOn.mono (hC.cel_sub x j))).subset_connectedComponentIn (mem_image_of_mem _ hz) (image_mono hsub)

/-- **The mean of the revealed layer.** -/
theorem mean_state {z : ℂ} (hz : z ∈ rgn (A2 s) (F2 s) x) : S10.layerMean dWin (revealedLayer c p q g (zet h g s)) (Mo p (P101.mid p q) z) =
    c + val (A2 s) (F2 s) (fun j _ => lab j) x z := by
  have hC := cls2 s
  have hb := mo_bij' hd
  have R := reg_tour (marks hd) S.tour
  set A := revealedLayer c p q g (zet h g s) with hA
  have hoff := off_disk hd S K c
  obtain ⟨j, hj⟩ := mem_iUnion.1 hz
  have hw : Mo p (P101.mid p q) z ∈ points dWin \ A.trace := by rw [points_disk, hoff]; exact mem_image_of_mem _ hz
  obtain ⟨m, hm⟩ := P202.exists_cell hw
  have hi := P202.index_of_mem hm
  have hU : points (S10.cell dWin A m) = Mo p (P101.mid p q) '' cel (A2 s) (F2 s) x j := by
    rw [P202.points_cell hi] at hm ⊢
    rw [connectedComponentIn_eq hm, ← comp_disk hd hj, points_disk, hoff]
  have hval : val (A2 s) (F2 s) (fun j _ => lab j) x z = lab j := hC.val_eq hj
  rw [P202.layerMean_of_mem hm, hval]
  obtain ⟨r1, r2⟩ := rule_rev (c := c) R (zet h g s) m
  -- a completed loop is a cell
  have hrim : ∀ {n : ℕ}, Tc s h n → frontier (Mo p (P101.mid p q) '' filling h n) = Mo p (P101.mid p q) '' ring h n := fun hn =>
    P466.ring_disk hd (S.nice.inside _ hn.1)
  have hside : ∀ {n : ℕ} {a b : ℝ≥0}, Tours h g n a b → S05.parentTrace (geometricMarks p q) g '' Icc a b = Mo p (P101.mid p q) '' ring h n := fun T => by
    rw [← T.onto, image_image]; exact image_congr fun r _ => P465.trace_mo hd S.tour.full r
  have hneg : ∀ v : ℝ, (if (-(2 * S10.heightGap) : ℝ) = 0 then v else v) = v := fun v => by split_ifs <;> rfl
  by_cases h0 : lab j = 0
  · rw [h0, add_zero]
    refine r2 ?_
    rintro ⟨i, a, b, hE, hle, hf⟩
    obtain ⟨n, hn, T⟩ := S.tour.tours i a b hE
    have hT : Tc s h n := tc_tour S K T hn (T.lt.le.trans hle)
    obtain ⟨j', h1, h2, h3, -⟩ := K.tc n hT
    rw [hU, hside T, ← hrim hT, h3] at hf
    have hJ : LQGMetric.JordanMap.IsJordanCurve (frontier (Mo p (P101.mid p q) '' cel (A2 s) (F2 s) x j')) := by
      rw [← h3, hrim hT, ← hside T]
      have hc := P465.trace_mo hd S.tour.full
      refine P212.tour_jordan R.cont ⟨T.lt, ?_, fun u hu v hv k => T.once hu hv ?_⟩
      · rw [hc, hc, T.closed]
      · rw [hc, hc] at k
        exact P110.mo_inj hd.1 (P101.mid_norm _ _) (P101.mid_im hd.1 hd.2.1 hd.2.2) (S.tour.full.2 u) (S.tour.full.2 v) k
    have key : ∀ i : J2, (cel (A2 s) (F2 s) x i).Nonempty → frontier (Mo p (P101.mid p q) '' cel (A2 s) (F2 s) x i) =
        frontier (Mo p (P101.mid p q) '' cel (A2 s) (F2 s) x j') → Mo p (P101.mid p q) '' cel (A2 s) (F2 s) x i =
          InteractingSLE.WangWu.jordanIn (frontier (Mo p (P101.mid p q) '' cel (A2 s) (F2 s) x j')) := fun i ⟨v, hv⟩ e => by
      have ho := image_open hb (hC.cel_open x i) (hC.cel_sub x i)
      refine Lib.N79_1RulNul.eq_inside hJ ho ?_ ⟨_, mem_image_of_mem _ hv⟩ ?_ (e ▸ closure_eq_self_union_frontier _)
        fun w hw k => ?_
      · rw [← comp_disk hd hv]; exact isPreconnected_connectedComponentIn
      · have := img_sub hb (hC.cel_open x i) (hC.cel_sub x i)
        rw [points_disk] at this
        exact Metric.isBounded_ball.subset this
      · rw [← e] at k; exact k.2 (by rwa [ho.interior_eq])
    have hne : (cel (A2 s) (F2 s) x j').Nonempty := h3 ▸ (S.nice.conn n hn.1).nonempty.image _
    have k1 := (key j ⟨z, hj⟩ hf).trans (key j' hne rfl).symm
    obtain ⟨v, hv, e⟩ : Mo p (P101.mid p q) z ∈ Mo p (P101.mid p q) '' cel (A2 s) (F2 s) x j' := k1 ▸ mem_image_of_mem _ hj
    have e' := hb.2.injOn (hC.cel_sub x j' hv) (hC.cel_sub x j hj) e
    subst e'
    have : j = j' := by
      by_contra hne
      exact disjoint_left.1 (hC.cel_disj x hne) hj hv
    exact h2 (this ▸ h0)
  · obtain ⟨n, hT, h1, h2⟩ := K.cel j hj.1 h0
    obtain ⟨a, b, ⟨i, hE⟩, hle, T⟩ := tour_tc S K hT
    have h3 := r1 (decide (turn h n = -1)) ⟨i, a, b, hE, hle, by rw [hU, hside T, ← hrim hT, h1], by
      rw [decide_eq_decide]; exact (Sd.side_iff T).symm⟩
    rw [h3]
    have hg := S10.heightGap_pos
    have hl : lab j = -(2 * S10.heightGap) ∨ lab j = 2 * S10.heightGap := by
      rcases lab_or hj.1 with k | k | k
      · exact Or.inl (k.trans (by rfl))
      · exact absurd k h0
      · exact Or.inr (k.trans (by rfl))
    have ht : turn h n = if 0 < lab j then 1 else -1 := by unfold turn; rw [h2]
    rcases hl with k | k
    · have h5 : turn h n = -1 := by rw [ht, ite_eq_right (by rw [k]; linarith)]
      rw [h5, k]; simp; ring
    · have h5 : turn h n = 1 := by rw [ht, ite_eq_left (by rw [k]; linarith)]
      rw [h5, k]; norm_num

/-- **The conditional character at a time of the grid.** -/
theorem chr_state (h0 : volume (H \ rgn (A2 s) (F2 s) x) = 0) (φ : Test dWin) : chr φ (revealedLayer c p q g (zet h g s)) =
    cis (∫ z, c * φ z) * gc (rgn (A2 s) (F2 s) x) (val (A2 s) (F2 s) (fun j _ => lab j) x) (tH (mo_bij' hd) φ) := by
  have hC := cls2 s
  have hb := mo_bij' hd
  have hD := hC.op x
  have hDH := hC.sub x
  set D := rgn (A2 s) (F2 s) x
  set m := val (A2 s) (F2 s) (fun j _ => lab j) x with hmd
  have hoff := off_disk hd S K c
  have hm : Measurable m := hC.mval.comp measurable_prodMk_left
  have hθ : Integrable (φ : ℂ → ℝ) := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hE := image_open hb hD hDH
  have hn := mkL_null hb hD hDH h0 (m := m) (c := c)
  have e1 : ∫ z, S10.layerMean dWin (revealedLayer c p q g (zet h g s)) z * φ z = (∫ z, c * φ z) + ∫ z in D, m z * tH hb φ z := by
    rw [← mean_tH hb hD hDH, ← integral_indicator hE.measurableSet, ← integral_add (hθ.const_mul c)]
    · refine integral_congr_ae ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hn] with z hz
      by_cases hzU : z ∈ points dWin
      · have hzD : z ∈ Mo p (P101.mid p q) '' D := by
          rw [← mkL_off hb hD hDH (m := m) (c := c)]; exact ⟨hzU, fun h => hz ⟨h, hzU⟩⟩
        rw [indicator_of_mem hzD]
        obtain ⟨w, hw, rfl⟩ := hzD
        rw [mean_state hd S K c hw, ig_left hb (hDH hw)]; ring
      · have h1 : φ z = 0 := φ.zero_on_compl hzU
        rw [indicator_of_notMem fun h => hzU (img_sub hb hD hDH h), h1]; ring
    · refine IntegrableOn.integrable_indicator ?_ hE.measurableSet
      have hgm : AEStronglyMeasurable (fun z => m (ig (Mo p (P101.mid p q)) z)) (volume.restrict (Mo p (P101.mid p q) '' D)) :=
        (hm.comp_aemeasurable (((ig_diff hb).continuousOn.mono (img_sub hb hD hDH)).aemeasurable
          hE.measurableSet)).aestronglyMeasurable
      exact hθ.integrableOn.bdd_mul (c := Real.pi) hgm (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]; exact hC.val_le x _)
  unfold chr
  rw [e1, hoff, green_tH hb hD hDH]
  unfold charGaussian cis gc
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

end Disk
end CriticalFK.P464
