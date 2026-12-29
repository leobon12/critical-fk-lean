import CriticalFK.P475Step

/-! P475, part 12: **chart free properties of disk, fraction and field together.** `near_joint`: a property of (rooted disk, fraction, free
field) which does not depend on the chart and holds almost surely for the critical disks with length law `ρ` holds almost surely for every
law `Near ρ μ` of the disk, with the product measure. No measurability is asked. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P475
open S05
open S04 (diskState DiskAut autMap automorphismLaw)
open S07 (freshMarked)
open S44 (levelLaw)
open P88 (autI autM)
open P231 (mv)

theorem act2_act2 (θ g : DiskAut) (y : HField × ℂ) : act2 (act2 (y, θ), g) = act2 (y, autM θ g) := by
  refine Prod.ext (P88.moved_moved 2 θ g y.1) ?_
  show (if ‖(act2 (y, θ)).2‖ = 1 then autMap (autI g) (act2 (y, θ)).2 else (act2 (y, θ)).2) =
    if ‖y.2‖ = 1 then autMap (autI (autM θ g)) y.2 else y.2
  by_cases hy : ‖y.2‖ = 1
  · rw [ite_eq_left ((act_norm y θ).2 hy), ite_eq_left hy]
    show autMap (autI g) (if ‖y.2‖ = 1 then autMap (autI θ) y.2 else y.2) = _
    rw [ite_eq_left hy]
    have n1 : ‖autMap (autI θ) y.2‖ ≤ 1 := (P88.autMap_circle _ hy).le
    have e1 : autMap (autM θ g) (autMap (autI g) (autMap (autI θ) y.2)) = y.2 := by
      rw [P88.autM_map _ _ (P88.autMap_circle _ (P88.autMap_circle _ hy)).le, P88.autMap_autI g n1, P88.autMap_autI θ hy.le]
    rw [← P88.autI_autMap (autM θ g) (z := autMap (autI g) (autMap (autI θ) y.2)) (P88.autMap_circle _ (P88.autMap_circle _ hy)).le, e1]
  · rw [ite_eq_right (fun h => hy ((act_norm y θ).1 h)), ite_eq_right hy]
    show (if ‖y.2‖ = 1 then autMap (autI θ) y.2 else y.2) = _
    rw [ite_eq_right hy]

theorem mv_comp (θ g : DiskAut) (J : Fld dWin) : mv g (mv θ J) = mv (autM θ g) J := by
  have h1 := P88.conf_aut g
  have h2 := P88.conf_aut θ
  show pullAdd dWin (autMap g) (fun _ => 0) (pullAdd dWin (autMap θ) (fun _ => 0) J) = _
  rw [IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp h2.1 h2.2 h2.3 continuousOn_const h1.1 h1.2 h1.3 continuousOn_const]
  have e : EqOn (autMap θ ∘ autMap g) (autMap (autM θ g)) (points dWin) := fun z hz => by
    have hz' : ‖z‖ < 1 := by rw [P131.points_dWin] at hz; exact mem_ball_zero_iff.1 hz
    exact (P88.autM_map θ g hz'.le).symm
  rw [IGBlueprint.Lib.PullAddCongr.pullAdd_congr e]
  simp only [add_zero]

theorem measurable_aut_pt (z : ℂ) : Measurable fun g : DiskAut => autMap g z :=
  comp_pair P88.measurable_autMap2 measurable_id measurable_const

theorem measurable_vm : Measurable fun p : Fld dWin × DiskAut => mv p.2 p.1 :=
  IGBlueprint.Lib.N29_2.measurable_pullAdd_chartFamily (Ω := DiskAut) (U := dWin) (V := dWin) (fun g => autMap g) (fun _ _ => 0)
    (fun g => (P88.conf_aut g).1) (fun g => (P88.conf_aut g).2) (fun g => (P88.conf_aut g).3)
    (fun z _ => measurable_aut_pt z) (fun _ => continuousOn_const) (fun _ _ => measurable_const)

/-- Rooted half-plane field, fraction, field. -/
abbrev Xs := (HField × ℂ) × (ℝ × Fld dWin)

def act3 (p : Xs × DiskAut) : Xs := (act2 (p.1.1, p.2), p.1.2.1, mv p.2 p.1.2.2)

theorem measurable_act3 : Measurable act3 := by
  have h1 : Measurable fun p : Xs × DiskAut => p.1.1 := measurable_fst.comp measurable_fst
  have h2 : Measurable fun p : Xs × DiskAut => p.1.2.1 := measurable_fst.comp (measurable_snd.comp measurable_fst)
  have h3 : Measurable fun p : Xs × DiskAut => p.1.2.2 := measurable_snd.comp (measurable_snd.comp measurable_fst)
  have h4 : Measurable fun p : Xs × DiskAut => p.2 := measurable_snd
  have a1 := comp_pair measurable_act2 h1 h4
  have a2 := comp_pair measurable_vm h3 h4
  exact a1.prodMk (h2.prodMk a2)

theorem measurable_mk : Measurable mk :=
  ((P101.measurable_diskState 2).comp ((P110.measurable_toStrip 2).comp measurable_fst)).prodMk measurable_snd

/-- `MoT.S34J1.exists_inv` for a property which holds almost surely in almost every chart. -/
theorem exists_inv' {X G : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace G] [StandardBorelSpace G]
    {m : Measure X} [SFinite m] {ν : Measure G} [SFinite ν] {T : X × G → X} (hT : Measurable T) {p : X → Prop}
    (h2 : ∀ᵐ q ∂m.prod ν, p (T q)) :
    ∃ A : Set X, MeasurableSet A ∧ (∀ x ∈ A, ∀ᵐ g ∂ν, p (T (x, g))) ∧ (∀ᵐ x ∂m, x ∈ A) ∧
      ∀ (S : X → X) (σ : G → G), Measure.QuasiMeasurePreserving σ ν ν → (∀ x g, T (S x, g) = T (x, σ g)) → ∀ x ∈ A, S x ∈ A := by
  have h3 := MoT.S34J1.ae_map' hT h2
  set N := toMeasurable ((m.prod ν).map T) {x | ¬ p x} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : (m.prod ν) (T ⁻¹' N) = 0 := by
    rw [← Measure.map_apply hT hNm, hN, measure_toMeasurable]; exact ae_iff.1 h3
  have hA : ∀ x, x ∈ {x | ν (Prod.mk x ⁻¹' (T ⁻¹' N)) = 0} ↔ ∀ᵐ g ∂ν, T (x, g) ∉ N := fun x => by
    rw [ae_iff]; simp only [not_not]; rfl
  refine ⟨{x | ν (Prod.mk x ⁻¹' (T ⁻¹' N)) = 0}, measurable_measure_prodMk_left (hT hNm) (measurableSet_singleton 0), fun x hx => ?_, ?_, ?_⟩
  · filter_upwards [(hA x).1 hx] with g hg
    by_contra hne
    exact hg (subset_toMeasurable _ _ hne)
  · have h4 : ∀ᵐ q ∂m.prod ν, T q ∉ N := by rw [ae_iff]; simp only [not_not]; exact hN0
    filter_upwards [Measure.ae_ae_of_ae_prod h4] with x hx
    exact (hA x).2 hx
  · intro S σ hσ hS x hx
    refine (hA _).2 ?_
    filter_upwards [hσ.ae ((hA x).1 hx)] with g hg
    rw [hS]; exact hg

variable {ρ : Measure ℝ} [IsFiniteMeasure ρ] {μ : Measure S05.D} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
/-- **From the critical disks to all laws near them.** `N`: side conditions which hold almost surely for every regular disk. -/
theorem near_joint (hρ : ∀ᵐ l ∂ρ, 0 < l) (hn : Near ρ μ) (b : ℝ) {N : Set (S05.D × (ℝ × Fld dWin))} (mN : MeasurableSet N)
    (hN : ∀ d, OK d → ∀ᵐ v ∂un.prod (levelLaw b), (d, v) ∈ N) {P : S05.D → ℝ → Fld dWin → Prop}
    (hi : ∀ d d' θ u J, OK d → OK d' → Rel θ d d' → (d, u, J) ∈ N → (d', u, mv θ J) ∈ N → P d u J → P d' u (mv θ J))
    (hP : ∀ᵐ w ∂(ρ.bind (S05.K 2)).prod (un.prod (levelLaw b)), P w.1 w.2.1 w.2.2) :
    ∀ᵐ w ∂μ.prod (un.prod (levelLaw b)), OK w.1 ∧ w ∈ N ∧ P w.1 w.2.1 w.2.2 := by
  have i1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have i3 : StandardBorelSpace (Fld dWin) := LQGMetric.standardBorelSpace_distOn dWin
  have i2 : IsProbabilityMeasure automorphismLaw := P88.haar_class.1
  have i4 := level_prob b
  let q : Xs → Prop := fun x => OK (mk x.1) ∧ (mk x.1, x.2) ∈ N ∧ P (mk x.1) x.2.1 x.2.2
  have mr : Measurable fun w : S05.D × (ℝ × Fld dWin) => ((rd w.1, w.2) : Xs) := (measurable_rd.comp measurable_fst).prodMk measurable_snd
  have ml : Measurable fun x : Xs => ((mk x.1, x.2) : S05.D × (ℝ × Fld dWin)) := (measurable_mk.comp measurable_fst).prodMk measurable_snd
  have hO := ae_OK_bind hρ
  -- the side conditions for a law of regular disks
  have hNN : ∀ {m : Measure S05.D}, (∀ᵐ d ∂m, OK d) → ∀ᵐ w ∂m.prod (un.prod (levelLaw b)), w ∈ N := fun h =>
    (Measure.ae_prod_mem_iff_ae_ae_mem mN).2 (h.mono fun d hd => hN d hd)
  set m1 := (ρ.bind (S05.K 2)).map rd with hm1
  have em : m1.prod (un.prod (levelLaw b)) = ((ρ.bind (S05.K 2)).prod (un.prod (levelLaw b))).map (fun w => ((rd w.1, w.2) : Xs)) := by
    have h := Measure.map_prod_map (ρ.bind (S05.K 2)) (un.prod (levelLaw b)) measurable_rd measurable_id
    rw [Measure.map_id] at h; exact h
  have h0 : ∀ᵐ y ∂m1, OK (mk y) := MoT.S34J1.ae_map' measurable_rd (hO.mono fun d hd => by rw [mk_rd hd.form]; exact hd)
  have h2 : ∀ᵐ x ∂m1.prod (un.prod (levelLaw b)), q x := by
    rw [em]
    refine MoT.S34J1.ae_map' mr ?_
    filter_upwards [hP, Measure.quasiMeasurePreserving_fst.ae hO, hNN hO] with w a b c
    show OK (mk (rd w.1)) ∧ (mk (rd w.1), w.2) ∈ N ∧ P (mk (rd w.1)) w.2.1 w.2.2
    rw [mk_rd b.form]; exact ⟨b, c, a⟩
  have mS : MeasurableSet {z : Xs × DiskAut | ((mk (act3 z).1, (act3 z).2) : S05.D × (ℝ × Fld dWin)) ∈ N} := (ml.comp measurable_act3) mN
  have h3 : ∀ᵐ z ∂(m1.prod (un.prod (levelLaw b))).prod automorphismLaw, ((mk (act3 z).1, (act3 z).2) : S05.D × (ℝ × Fld dWin)) ∈ N := by
    refine (Measure.ae_prod_iff_ae_ae mS).2 ((Measure.ae_ae_comm (p := fun x g => ((mk (act3 (x, g)).1, (act3 (x, g)).2) :
      S05.D × (ℝ × Fld dWin)) ∈ N) mS).2 (ae_of_all _ fun g => ?_))
    have mg : MeasurableSet {x : Xs | ((mk (act3 (x, g)).1, (act3 (x, g)).2) : S05.D × (ℝ × Fld dWin)) ∈ N} := measurable_prodMk_right mS
    refine (Measure.ae_prod_iff_ae_ae mg).2 (h0.mono fun y hy => ?_)
    have r := act_rel y g hy.root
    have o : OK (mk (act2 (y, g))) := hy.move rfl r.1 ((act_norm y g).2 hy.root)
    have m2 : Measurable (Prod.map (id : ℝ → ℝ) (mv g)) := measurable_id.prodMap (measurable_mv _)
    have e : (un.prod (levelLaw b)).map (Prod.map (id : ℝ → ℝ) (mv g)) = un.prod (levelLaw b) := by
      have h := Measure.map_prod_map un (levelLaw b) measurable_id (measurable_mv g)
      rw [Measure.map_id, mv_law] at h
      exact h.symm
    exact ae_pull m2 e (hN _ o)
  have h4 : ∀ᵐ z ∂(m1.prod (un.prod (levelLaw b))).prod automorphismLaw, q (act3 z) := by
    filter_upwards [h3, Measure.quasiMeasurePreserving_fst.ae h2] with z a b
    have r := act_rel z.1.1 z.2 b.1.root
    have o : OK (mk (act2 (z.1.1, z.2))) := b.1.move rfl r.1 ((act_norm z.1.1 z.2).2 b.1.root)
    exact ⟨o, a, hi _ _ z.2 z.1.2.1 _ b.1 o r b.2.1 a b.2.2⟩
  obtain ⟨A, mA, a1, a2, a3⟩ := exists_inv' measurable_act3 h4
  have mvA : ∀ x ∈ A, ∀ θ, act3 (x, θ) ∈ A := fun x hx θ => by
    refine a3 (fun x => act3 (x, θ)) (fun g => autM θ g) (P88.qmp_left θ) (fun y g => ?_) x hx
    exact Prod.ext (act2_act2 θ g y.1) (Prod.ext rfl (mv_comp θ g y.2.2))
  have mA' : MeasurableSet {w : S05.D × (ℝ × Fld dWin) | ((rd w.1, w.2) : Xs) ∈ A} := mr mA
  rw [em] at a2
  have k1 := ae_of_ae_map mr.aemeasurable a2
  have k2 : ∀ᵐ d ∂μ, OK d ∧ ∀ᵐ v ∂un.prod (levelLaw b), ((rd d, v) : Xs) ∈ A := by
    refine hn.all (p := fun d => OK d ∧ ∀ᵐ v ∂un.prod (levelLaw b), ((rd d, v) : Xs) ∈ A) (fun d hd => hd.1) (fun d d' θ hd hd' r => ⟨hd', ?_⟩)
      (hO.and (Measure.ae_ae_of_ae_prod k1))
    have m2 : Measurable (Prod.map (id : ℝ → ℝ) (mv (autI θ))) := measurable_id.prodMap (measurable_mv _)
    have e : (un.prod (levelLaw b)).map (Prod.map (id : ℝ → ℝ) (mv (autI θ))) = un.prod (levelLaw b) := by
      have h := Measure.map_prod_map un (levelLaw b) measurable_id (measurable_mv (autI θ))
      rw [Measure.map_id, mv_law] at h
      exact h.symm
    filter_upwards [ae_pull m2 e hd.2] with v hv
    have h3 := mvA _ hv θ
    have h4 : act3 ((rd d, Prod.map id (mv (autI θ)) v), θ) = (rd d', v) :=
      Prod.ext (r.rd hd'.root).symm (Prod.ext rfl (mv_mv θ v.2))
    rwa [h4] at h3
  have k3 := (Measure.ae_prod_mem_iff_ae_ae_mem (μ := μ) (ν := un.prod (levelLaw b)) mA').2 (k2.mono fun d hd => hd.2)
  have hOμ := hn.ok hρ
  filter_upwards [k3, Measure.quasiMeasurePreserving_fst.ae hOμ, hNN hOμ] with w c1 c2 c3
  refine ⟨c2, c3, ?_⟩
  obtain ⟨g, g1, g2, g3⟩ := (a1 _ c1).exists
  have r0 := act_rel (rd w.1) g c2.root
  rw [mk_rd c2.form] at r0
  have r := r0.symm g1.root.le
  have e : mv (autI g) (mv g w.2.2) = w.2.2 := by have := mv_mv (autI g) w.2.2; rwa [P88.autI_autI] at this
  have h := hi _ _ (autI g) w.2.1 (mv g w.2.2) g1 c2 r g2 (by rw [e]; exact c3) g3
  rwa [e] at h

/-! ## The two forms of the input -/

theorem fresh_map (μ : Measure S05.D) [IsFiniteMeasure μ] (b : ℝ) :
    (μ.prod (un.prod (levelLaw b))).map (fun w => ((freshMarked w.1 w.2.1, w.2.2) : S05.MarkedD × Fld dWin)) = (mkd μ).prod (levelLaw b) := by
  have := level_prob b
  have m : Measurable (Prod.map (fun w : S05.D × ℝ => freshMarked w.1 w.2) (id : Fld dWin → Fld dWin)) :=
    P229.measurable_fresh.prodMap measurable_id
  rw [mkd_prod, ← Measure.prodAssoc_prod, Measure.map_map _ MeasurableEquiv.prodAssoc.measurable]
  · rfl
  · exact (P229.measurable_fresh.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd

end CriticalFK.P475
