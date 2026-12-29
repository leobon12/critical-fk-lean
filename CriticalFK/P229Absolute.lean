import CriticalFK.P229Pair

/-! P229: the absolute side lengths of two matched segments with one frontier at the beginning
agree at equal elapsed quantum times. Deterministic. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P229
open S05 S07 S11
open P100 (state)

variable {q₁ q₂ : QuantumChart} {U : Window} {d d' : MarkedD} {g g' : Geometry} {a b c e : ℝ≥0}

/-- A property of almost every real time holds at times just after any given time. -/
theorem ae_after {p : ℝ → Prop} (h : ∀ᵐ t : ℝ, p t) {t b : ℝ≥0} (htb : t < b) :
    ∃ u : ℕ → ℝ≥0, Tendsto u atTop (𝓝 t) ∧ ∀ n, t < u n ∧ u n < b ∧ p (u n) := by
  have key : ∀ n : ℕ, ∃ v : ℝ≥0, t < v ∧ v < b ∧ (v : ℝ) < t + 1 / ((n : ℝ) + 1) ∧ p v := by
    intro n
    have h1 : (t : ℝ) < min (b : ℝ) (t + 1 / ((n : ℝ) + 1)) :=
      lt_min (NNReal.coe_lt_coe.2 htb) (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
    have h2 : volume (Ioo (t : ℝ) (min (b : ℝ) (t + 1 / ((n : ℝ) + 1)))) ≠ 0 := by
      rw [Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.2 (sub_pos.2 h1)).ne'
    obtain ⟨x, hx, hp⟩ : ∃ x ∈ Ioo (t : ℝ) (min (b : ℝ) (t + 1 / ((n : ℝ) + 1))), p x := by
      by_contra hn
      push Not at hn
      exact h2 (measure_mono_null (fun x hx => hn x hx) h)
    have hx0 : 0 ≤ x := t.coe_nonneg.trans hx.1.le
    exact ⟨⟨x, hx0⟩, NNReal.coe_lt_coe.1 hx.1, NNReal.coe_lt_coe.1 (hx.2.trans_le (min_le_left _ _)),
      hx.2.trans_le (min_le_right _ _), hp⟩
  choose u h1 h2 h3 h4 using key
  refine ⟨u, NNReal.tendsto_coe.1 ?_, fun n => ⟨h1 n, h2 n, h4 n⟩⟩
  have h5 : Tendsto (fun n : ℕ => (t : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (t + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at h5
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5
    (fun n => (NNReal.coe_lt_coe.2 (h1 n)).le) fun n => (h3 n).le

/-- One time at which both remaining disks are intrinsic. -/
theorem Duo.at_time (T : Duo q₁ q₂ U d d' g g')
    (L : Link q₁.embed q₂.embed d d' g g' (completeAt 2 d g a) (completeAt 2 d g b)
        (completeAt 2 d' g' c) (completeAt 2 d' g' e))
    (hU : q₁.embed '' targetComponent d g (completeAt 2 d g a) ⊆ onSphere U)
    (hab : a ≤ b) (hce : c ≤ e) (hb : (b : ℝ≥0∞) < duration 2 d g)
    (he : (e : ℝ≥0∞) < duration 2 d' g') {t : ℝ≥0} (hat : a ≤ t) (htb : t < b)
    (h1 : P231.Intr (state 2 d g (completeAt 2 d g t)).1.1)
    (h2 : P231.Intr (state 2 d' g' (completeAt 2 d' g' (c + (t - a)))).1.1)
    (hL : (pinchRun 2 d g).lengths.val t = splitAt 2 d g (completeAt 2 d g t))
    (hL' : (pinchRun 2 d' g').lengths.val (c + (t - a)) =
      splitAt 2 d' g' (completeAt 2 d' g' (c + (t - a)))) :
    (pinchRun 2 d g).lengths.val t = (pinchRun 2 d' g').lengths.val (c + (t - a)) := by
  have hsd : ∀ s ≤ b, (s : ℝ≥0∞) < duration 2 d g := fun s hs => (ENNReal.coe_le_coe.2 hs).trans_lt hb
  have hsd' : ∀ s ≤ e, (s : ℝ≥0∞) < duration 2 d' g' := fun s hs =>
    (ENNReal.coe_le_coe.2 hs).trans_lt he
  obtain ⟨k1, k2⟩ := L.time hb he hab hce ⟨hat, htb.le⟩
  rw [hL, hL']
  have hD := P100.target_sub d g T.A.marks T.A.fin.fair
  have hD' := P100.target_sub d' g' T.A'.marks T.A'.fin.fair
  obtain ⟨θ, h3, h4⟩ := T.aut (P100.target_chart T.A.marks T.A.fin.gen (completeAt 2 d g t))
    (P100.target_chart T.A'.marks T.A'.fin.gen (completeAt 2 d' g' (c + (t - a)))) (hD _) (hD' _) k2
    ((image_mono (target_anti T.A.marks T.A.fin.gen
      (P103.completeAt_mono 2 d g hat (hsd t htb.le)))).trans hU)
  refine splits_eq T.A T.A' T.E T.E' L.tgt h3 h4 (fun δ hδ => ?_) h1 h2
  -- a slightly later time
  obtain ⟨u, hu, hu'⟩ := ae_after (p := fun _ => True) (ae_of_all _ fun _ => trivial) htb
  have hu1 : ∀ n, u n ≤ b := fun n => (hu' n).2.1.le
  have hua : ∀ n, a ≤ u n := fun n => hat.trans (hu' n).1.le
  have w := fun n => L.time hb he hab hce ⟨hua n, hu1 n⟩
  have hv : Tendsto (fun n => c + (u n - a)) atTop (𝓝 (c + (t - a))) :=
    tendsto_const_nhds.add (hu.sub tendsto_const_nhds)
  have hvle : ∀ n, c + (t - a) ≤ c + (u n - a) := fun n => by
    gcongr; exact (hu' n).1.le
  have l1 := P104.completeAt_tendsto hu (fun n => (hu' n).1.le) (hsd t htb.le) fun n => hsd _ (hu1 n)
  have l2 := P104.completeAt_tendsto hv hvle (hsd' _ k1) fun n => hsd' _ (w n).1
  obtain ⟨n, n1, n2⟩ := ((l1.eventually (gt_mem_nhds (show completeAt 2 d g t < completeAt 2 d g t + δ
    from lt_add_of_pos_right _ hδ))).and (l2.eventually (gt_mem_nhds
      (show completeAt 2 d' g' (c + (t - a)) < completeAt 2 d' g' (c + (t - a)) + δ
        from lt_add_of_pos_right _ hδ)))).exists
  refine ⟨_, _, P103.completeAt_mono 2 d g (hu' n).1.le (hsd _ (hu1 n)), n1, ?_, n2, (w n).2⟩
  refine lt_of_le_of_ne (P103.completeAt_mono 2 d' g' (hvle n) (hsd' _ (w n).1)) fun h => ?_
  have h5 := clock_complete T.A' (hsd' _ k1)
  rw [h, clock_complete T.A' (hsd' _ (w n).1), NNReal.coe_inj, add_right_inj] at h5
  have h6 : u n = t := by
    rw [← tsub_add_cancel_of_le (hua n), h5, tsub_add_cancel_of_le hat]
  exact (hu' n).1.ne' h6

/-- **The absolute lengths agree** before the end of the segment. -/
theorem Duo.absolute (T : Duo q₁ q₂ U d d' g g')
    (L : Link q₁.embed q₂.embed d d' g g' (completeAt 2 d g a) (completeAt 2 d g b)
        (completeAt 2 d' g' c) (completeAt 2 d' g' e))
    (hU : q₁.embed '' targetComponent d g (completeAt 2 d g a) ⊆ onSphere U)
    (hab : a ≤ b) (hce : c ≤ e) (hb : (b : ℝ≥0∞) < duration 2 d g)
    (he : (e : ℝ≥0∞) < duration 2 d' g') {t : ℝ≥0} (hat : a ≤ t) (htb : t < b) :
    (pinchRun 2 d g).lengths.val t = (pinchRun 2 d' g').lengths.val (c + (t - a)) := by
  have h2 : ∀ᵐ s : ℝ, (((s + ((c : ℝ) - a)).toNNReal : ℝ≥0) : ℝ≥0∞) < duration 2 d' g' →
      P231.Intr (state 2 d' g' (completeAt 2 d' g' (s + ((c : ℝ) - a)).toNNReal)).1.1 :=
    (measurePreserving_add_right volume ((c : ℝ) - a)).quasiMeasurePreserving.ae T.A'.post
  have hL' := (measurePreserving_add_right volume ((c : ℝ) - a)).quasiMeasurePreserving.ae T.A'.lengths
  obtain ⟨u, hu, hu'⟩ := ae_after ((T.A.post.and h2).and (T.A.lengths.and hL')) htb
  have hua : ∀ n, a ≤ u n := fun n => hat.trans (hu' n).1.le
  have hv : Tendsto (fun n => c + (u n - a)) atTop (𝓝 (c + (t - a))) :=
    tendsto_const_nhds.add (hu.sub tendsto_const_nhds)
  have hvle : ∀ n, c + (t - a) ≤ c + (u n - a) := fun n => by
    gcongr; exact (hu' n).1.le
  have l1 := P104.right_tendsto (pinchRun 2 d g).lengths hu fun n => (hu' n).1.le
  have l2 := P104.right_tendsto (pinchRun 2 d' g').lengths hv hvle
  refine tendsto_nhds_unique l1 (l2.congr fun n => ?_)
  obtain ⟨k1, k2, ⟨k3, k4⟩, kL, kL'⟩ := hu' n
  have w := (L.time hb he hab hce ⟨hua n, k2.le⟩).1
  have e1 : ((u n : ℝ) + ((c : ℝ) - a)).toNNReal = c + (u n - a) := by
    rw [← NNReal.coe_inj, NNReal.coe_add, NNReal.coe_sub (hua n), Real.coe_toNNReal']
    rw [max_eq_left]
    · ring
    · have := NNReal.coe_le_coe.2 (hua n); linarith [c.coe_nonneg]
  have hu0 : (0 : ℝ) < u n := (t.coe_nonneg.trans_lt (NNReal.coe_lt_coe.2 k1))
  have huShift : (0 : ℝ) < (u n : ℝ) + ((c : ℝ) - a) := by
    have hna : (a : ℝ) < u n := NNReal.coe_lt_coe.2 (hat.trans_lt k1)
    linarith [c.coe_nonneg]
  have kl := kL hu0
  have kl' := kL' huShift
  rw [e1] at k4 kl'
  rw [Real.toNNReal_coe] at k3 kl
  exact (T.at_time L hU hab hce hb he (hua n) k2
    (k3 ((ENNReal.coe_le_coe.2 k2.le).trans_lt hb)) (k4 ((ENNReal.coe_le_coe.2 w).trans_lt he))
    (kl ((ENNReal.coe_le_coe.2 k2.le).trans_lt hb)) (kl' ((ENNReal.coe_le_coe.2 w).trans_lt he))).symm

end CriticalFK.P229
