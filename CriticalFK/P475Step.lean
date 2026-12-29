import CriticalFK.P475Next
import CriticalFK.P475Scale

/-! P475, part 11: **one step of the tree.** `Near ρ μ`: every invariant Borel set which is null for the critical disks with length law `ρ`
is null for `μ`. If `Near ρ μ`, then the disks of the children (target uniform, free field with constant `b`) are regular, and their
law is `Near ρ'` for one law `ρ'` of lengths, which depends on `ρ` only. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P475
open S05
open S04 (boundaryLabel diskState DiskAut)
open S07 (freshMarked cutReadout)
open S44 (levelLaw critLaw signedSample cutLaw)
open P231 (mv)

/-- Invariant null sets of critical disks with the length law `ρ` are null for `μ`. -/
structure Near (ρ : Measure ℝ) (μ : Measure S05.D) : Prop where
  form : ∀ᵐ d ∂μ, d.1 = diskState 2 d.1.1
  null : ∀ F, Tst F → (∀ᵐ d ∂ρ.bind (S05.K 2), F d = 0) → ∀ᵐ d ∂μ, F d = 0

variable {ρ : Measure ℝ} [IsFiniteMeasure ρ] {μ : Measure S05.D}

omit [IsFiniteMeasure ρ] in
theorem near_mix (hρ : ∀ᵐ l ∂ρ, 0 < l) : Near ρ (ρ.bind (S05.K 2)) := ⟨(ae_OK_bind hρ).mono fun _ h => h.form, fun _ _ h => h⟩

/-- Properties which do not depend on the chart pass from the critical disks to `μ`. -/
theorem Near.all (h : Near ρ μ) {p : S05.D → Prop} (h0 : ∀ d, p d → OK d) (hi : ∀ d d' θ, p d → OK d' → Rel θ d d' → p d')
    (hp : ∀ᵐ d ∂ρ.bind (S05.K 2), p d) : ∀ᵐ d ∂μ, p d := by
  obtain ⟨F, h1, h2, h3⟩ := exists_test (m := ρ.bind (S05.K 2)) (p := p) (fun d hd => (h0 d hd).root)
    (fun d d' θ hd h4 h5 r => hi d d' θ hd ((h0 d hd).move h4 r.1 h5) r) (hp.mono fun d hd => ⟨hd, (h0 d hd).form⟩)
  filter_upwards [h.form, h.null F h1 h2] with d a b using h3 d a b

theorem Near.ok (hρ : ∀ᵐ l ∂ρ, 0 < l) (h : Near ρ μ) : ∀ᵐ d ∂μ, OK d :=
  h.all (fun _ h => h) (fun _ _ _ _ h _ => h) (ae_OK_bind hρ)

/-! ## Almost everywhere for disk, fraction, field -/

theorem mkd_prod (μ : Measure S05.D) [IsFiniteMeasure μ] (b : ℝ) :
    (mkd μ).prod (levelLaw b) = ((μ.prod un).prod (levelLaw b)).map (Prod.map (fun w => freshMarked w.1 w.2) id) := by
  have := level_prob b
  have h := Measure.map_prod_map (μ.prod un) (levelLaw b) P229.measurable_fresh measurable_id
  rw [Measure.map_id] at h
  exact h

theorem ae_down [IsFiniteMeasure μ] {b : ℝ} {Q : MarkedD × Fld dWin → Prop} (h : ∀ᵐ w ∂(mkd μ).prod (levelLaw b), Q w) :
    ∀ᵐ d ∂μ, ∀ᵐ u ∂un, ∀ᵐ J ∂levelLaw b, Q (freshMarked d u, J) := by
  have := level_prob b
  have m : Measurable (Prod.map (fun w : S05.D × ℝ => freshMarked w.1 w.2) (id : Fld dWin → Fld dWin)) :=
    P229.measurable_fresh.prodMap measurable_id
  have h1 := ae_pull m (mkd_prod μ b).symm h
  exact Measure.ae_ae_of_ae_prod (Measure.ae_ae_of_ae_prod h1)

theorem ae_up [IsFiniteMeasure μ] {b : ℝ} {S : Set (MarkedD × Fld dWin)} (mS : MeasurableSet S)
    (h : ∀ᵐ d ∂μ, ∀ᵐ u ∂un, ∀ᵐ J ∂levelLaw b, (freshMarked d u, J) ∈ S) : ∀ᵐ w ∂(mkd μ).prod (levelLaw b), w ∈ S := by
  have := level_prob b
  have m : Measurable (Prod.map (fun w : S05.D × ℝ => freshMarked w.1 w.2) (id : Fld dWin → Fld dWin)) :=
    P229.measurable_fresh.prodMap measurable_id
  rw [mkd_prod]
  refine (ae_map_iff m.aemeasurable mS).2 ?_
  have mS' := m mS
  refine (Measure.ae_prod_mem_iff_ae_ae_mem mS').2 ?_
  have m2 : MeasurableSet {x : S05.D × ℝ | levelLaw b (Prod.mk x ⁻¹' (Prod.map (fun w : S05.D × ℝ => freshMarked w.1 w.2)
      (id : Fld dWin → Fld dWin) ⁻¹' S)ᶜ) = 0} := (measurable_measure_prodMk_left mS'.compl) (measurableSet_singleton 0)
  exact (Measure.ae_prod_iff_ae_ae m2).2 h

/-- The children, from the marked disk and the field. -/
abbrev kidm (b : ℝ) (w : MarkedD × Fld dWin) (n : ℕ) : Option (PinchDisk S05.D) := (S44.branchInField w.1 b w.2).exploration.offspring n

/-- What the Borel data say on the samples with the field. -/
theorem data_spec (H : S44.Q13_transport) {κ : Measure MarkedD} [IsFiniteMeasure κ] (hκ : ∀ᵐ d ∂κ, P112.Marks d) {n : ℕ}
    (D : Data n (κ.prod critLaw)) (b : ℝ) : ∀ᵐ w ∂κ.prod (levelLaw b), ((kidm b w n).isSome ↔ signedSample b w ∈ D.V) ∧
      ∀ ch, kidm b w n = some ch → S44.cutConst b ch = b + D.k (signedSample b w) ∧ ch.disk = D.h (signedSample b w) ∧
        S44.cutField w.2 ch = D.fld b w := by
  filter_upwards [ae_pull (sample_meas H b) (sample_law H b κ hκ) D.spec] with w hw
  have e : kidm b w n = (rawCut 2 (signedSample b w).1 (signedSample b w).2 n).map
      (pinchChild 2 (signedSample b w).1 (signedSample b w).2) := rfl
  refine ⟨?_, fun ch hc => ?_⟩
  · rw [← hw.1, e, Option.isSome_map]; exact Iff.rfl
  · rw [e] at hc
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hc
    obtain ⟨h1, h2, h3⟩ := hw.2 x hx
    exact ⟨h1 b, h2, (h3 w.2).symm⟩

/-- **The invariant null sets of the children.** -/
theorem kids_null (h1 : S43.U6_1a) (ht : S44.Q13_trunk) (he : S44.CritMap_exists) (hu : S44.TourUnique) (hq : S44.Q13_transport)
    (h5 : S44.P5_3) (hρ : ∀ᵐ l ∂ρ, 0 < l) : ∃ ρ' : Measure ℝ, IsFiniteMeasure ρ' ∧ (∀ᵐ l ∂ρ', 0 < l) ∧
      ∀ (μ : Measure S05.D) [IsFiniteMeasure μ], Near ρ μ → ∀ b F, Tst F → (∀ᵐ d ∂ρ'.bind (S05.K 2), F d = 0) →
        ∀ᵐ w ∂(mkd μ).prod (levelLaw b), ∀ n ch, kidm b w n = some ch → OK ch.disk ∧ F ch.disk = 0 := by
  obtain ⟨ρ', f1, f2, f3⟩ := exists_next he h5 hρ
  refine ⟨ρ', f1, f2, fun μ hμ hn b F hF hz => ?_⟩
  have hK := ae_OK_bind hρ
  obtain ⟨F0, k1, k2, k3⟩ := exists_test (m := ρ'.bind (S05.K 2)) (p := OK) (fun d hd => hd.root)
    (fun d d' θ hd h4 h5 r => hd.move h4 r.1 h5) ((ae_OK_bind f2).mono fun d hd => ⟨hd, hd.form⟩)
  obtain ⟨R, mR, R1, R2⟩ := exists_goodQuad h1 ht he hu hq
  have gd : ∀ d u, OK d → u ∈ Ioo (0 : ℝ) 1 → ∀ᵐ J ∂levelLaw b, Gd b d J u := fun d u hd hu =>
    (R1 b _ _ (ok_marks hd hu)).mono fun J hJ => R2 _ _ _ _ (ok_marks hd hu) hJ
  -- the property of the disk
  let p : S05.D → Prop := fun d => OK d ∧ ∀ᵐ u ∂un, ∀ᵐ J ∂levelLaw b, ∀ n ch, kid b d J u n = some ch →
    OK ch.disk ∧ F ch.disk = 0 ∧ F0 ch.disk = 0
  have hp : ∀ᵐ d ∂ρ.bind (S05.K 2), p d := by
    have a1 : ∀ᵐ w ∂(mkd (ρ.bind (S05.K 2))).prod (levelLaw b), ∀ n ch, kidm b w n = some ch → F ch.disk = 0 :=
      ae_pull (sample_meas hq b) (sample_law hq b _ (mkd_marks hK)) (f3 F hF hz)
    have a2 : ∀ᵐ w ∂(mkd (ρ.bind (S05.K 2))).prod (levelLaw b), ∀ n ch, kidm b w n = some ch → F0 ch.disk = 0 :=
      ae_pull (sample_meas hq b) (sample_law hq b _ (mkd_marks hK)) (f3 F0 k1 k2)
    filter_upwards [hK, ae_down a1, ae_down a2] with d b0 b1 b2
    refine ⟨b0, ?_⟩
    filter_upwards [b1, b2] with u c1 c2
    filter_upwards [c1, c2] with J e1 e2 n ch hc
    exact ⟨k3 _ (kid_form hc) (e2 n ch hc), e1 n ch hc, e2 n ch hc⟩
  have hi : ∀ d d' θ, p d → OK d' → Rel θ d d' → p d' := by
    intro d d' θ hd hd' r
    refine ⟨hd', ?_⟩
    filter_upwards [hd.2, un_ae] with u c1 hu
    filter_upwards [ae_pull (measurable_mv _) (mv_law (P88.autI θ) b) c1, ae_pull (measurable_mv _) (mv_law (P88.autI θ) b) (gd d u hd.1 hu),
      gd d' u hd' hu] with J e1 g1 g2 n ch hc
    rw [← mv_mv θ J] at hc g2
    obtain ⟨q1, m, ch0, q2, q3⟩ := (partner hd.1 hd' r hu g1 g2 fun n ch h => (e1 n ch h).1).1 n ch hc
    obtain ⟨η, -, q4⟩ := q3.aut
    exact ⟨q1, by rw [← hF.rel _ _ η q4 q1.root]; exact (e1 m ch0 q2).2.1, by rw [← k1.rel _ _ η q4 q1.root]; exact (e1 m ch0 q2).2.2⟩
  have hμp := hn.all (fun d hd => hd.1) hi hp
  -- up again
  have hm := mkd_marks (hn.ok hρ)
  refine ae_all_iff.2 fun n => ?_
  obtain ⟨D⟩ := exists_data he hm n
  have mh : Measurable fun w => D.h (signedSample b w) := D.mh.comp (sample_meas hq b)
  have up : ∀ G, Tst G → (∀ᵐ d ∂μ, ∀ᵐ u ∂un, ∀ᵐ J ∂levelLaw b, ∀ ch, kid b d J u n = some ch → G ch.disk = 0) →
      ∀ᵐ w ∂(mkd μ).prod (levelLaw b), signedSample b w ∈ D.V → G (D.h (signedSample b w)) = 0 := by
    intro G hG h
    have mS : MeasurableSet {w : MarkedD × Fld dWin | signedSample b w ∈ D.V → G (D.h (signedSample b w)) = 0} := by
      have e : {w : MarkedD × Fld dWin | signedSample b w ∈ D.V → G (D.h (signedSample b w)) = 0} =
          (signedSample b ⁻¹' D.V)ᶜ ∪ {w | G (D.h (signedSample b w)) = 0} := by
        ext w; simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage, imp_iff_not_or]
      rw [e]
      exact ((sample_meas hq b) D.mV).compl.union ((hG.meas.comp mh) (measurableSet_singleton 0))
    refine ae_up mS ?_
    filter_upwards [h, ae_down (data_spec hq hm D b)] with d c1 c2
    filter_upwards [c1, c2] with u c3 c4
    filter_upwards [c3, c4] with J c5 c6 hV
    obtain ⟨ch, hc⟩ := Option.isSome_iff_exists.1 (c6.1.2 hV)
    show G (D.h (signedSample b (freshMarked d u, J))) = 0
    rw [← (c6.2 ch hc).2.1]
    exact c5 ch hc
  have b1 := up F hF (hμp.mono fun d hd => hd.2.mono fun u hu => hu.mono fun J hJ ch hc => (hJ n ch hc).2.1)
  have b2 := up F0 k1 (hμp.mono fun d hd => hd.2.mono fun u hu => hu.mono fun J hJ ch hc => (hJ n ch hc).2.2)
  filter_upwards [b1, b2, data_spec hq hm D b] with w c1 c2 c3 ch hc
  have hV := c3.1.1 (by rw [hc]; rfl)
  have e := (c3.2 ch hc).2.1
  have hf : ch.disk.1 = diskState 2 ch.disk.1.1 := by
    obtain ⟨x, hx, rfl, -⟩ := child_per (p := signedSample b w) hc
    obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hx
    rfl
  rw [e] at hf ⊢
  exact ⟨k3 _ hf (c2 hV), c1 hV⟩

theorem measurableSet_form : MeasurableSet {d : S05.D | d.1 = diskState 2 d.1.1} :=
  measurableSet_eq_fun measurable_fst ((P101.measurable_diskState 2).comp measurable_fst.fst)

/-- **The law of the child number `n` with the constant `b'`** is near the critical disks with the new length law. -/
theorem near_kid (hq : S44.Q13_transport) {ρ' : Measure ℝ} [IsFiniteMeasure μ] (hm : ∀ᵐ d ∂mkd μ, P112.Marks d) {b : ℝ}
    (h : ∀ F, Tst F → (∀ᵐ d ∂ρ'.bind (S05.K 2), F d = 0) →
      ∀ᵐ w ∂(mkd μ).prod (levelLaw b), ∀ n ch, kidm b w n = some ch → OK ch.disk ∧ F ch.disk = 0)
    {n : ℕ} (D : Data n ((mkd μ).prod critLaw)) {b' : ℝ} {K : Set Cs} (mK : MeasurableSet K) (hK : K ⊆ D.E b b') :
    Near ρ' ((((mkd μ).prod (levelLaw b)).restrict (signedSample b ⁻¹' K)).map fun w => D.h (signedSample b w)) := by
  have ms := sample_meas hq b
  have mh : Measurable fun w => D.h (signedSample b w) := D.mh.comp ms
  have mE := ms mK
  have h0 : Tst fun _ => 0 := ⟨measurable_const, fun _ _ _ _ _ _ _ _ _ _ => rfl, fun _ => zero_le_one, fun _ _ _ _ _ => rfl⟩
  have go : ∀ F, Tst F → (∀ᵐ d ∂ρ'.bind (S05.K 2), F d = 0) → ∀ᵐ w ∂(mkd μ).prod (levelLaw b), w ∈ signedSample b ⁻¹' K →
      OK (D.h (signedSample b w)) ∧ F (D.h (signedSample b w)) = 0 := by
    intro F hF hz
    filter_upwards [h F hF hz, data_spec hq hm D b] with w c1 c2 hw
    obtain ⟨ch, hc⟩ := Option.isSome_iff_exists.1 (c2.1.2 (hK hw).1)
    rw [← (c2.2 ch hc).2.1]
    exact c1 n ch hc
  refine ⟨?_, fun F hF hz => ?_⟩
  · refine (ae_map_iff mh.aemeasurable measurableSet_form).2 ((ae_restrict_iff' mE).2 ?_)
    exact (go _ h0 (ae_of_all _ fun _ => rfl)).mono fun w hw hE => (hw hE).1.form
  · refine (ae_map_iff mh.aemeasurable (hF.meas (measurableSet_singleton 0))).2 ((ae_restrict_iff' mE).2 ?_)
    exact (go F hF hz).mono fun w hw hE => (hw hE).2

end CriticalFK.P475
