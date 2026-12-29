import CriticalFK.P1195Zero
import CriticalFK.P38NodeDomains
import CriticalFK.P38S43Readout

/-! P1195: from the disk to every node of the nested tree. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Metric IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped Classical ENNReal
namespace CriticalFK.P1195
open S10 P201 MoT.S05M2 S44
open P465 (L2 bk Dom dom_disk bk_law bk_meas)

theorem rmap_conf {V : Window} (hV : S43.BoundedDisk V) {z : ℂ} (hz : z ∈ points V) :
    IsConformalBijection (rmap V z) (points dWin) (points V) := by
  have h1 := (rmap_isNorm (P38.boundedDisk_disky hV hz)).1
  rw [P38.boundedDisk_component hV hz] at h1
  rw [P205.points_dWin]; exact h1

theorem rmap_cont (V : Window) (z : ℂ) : ContinuousOn (rmap V z) (points dWin) := by
  rw [P205.points_dWin]
  by_cases h : Disky V z
  · exact (rmap_isNorm h).1.1.continuousOn
  · have e : MoT.S05M2.rmap V z = fun _ => 0 := by unfold MoT.S05M2.rmap; rw [ite_eq_right h]; rfl
    rw [e]; exact continuousOn_const

/-- The layer of a window, read at all rational points, is in the good Borel set. -/
def Read (T : Set ℝ) (M : ℝ → Set Layer) (V : Window) (c : ℝ) (k : Fld V) : Prop :=
  ∀ t ∈ T, c = t → ∀ n, Disky V (rationalPoint n) →
    pl V (rmap V (rationalPoint n)) (L2 c V k) ∈ M t

theorem read_meas (h1 : TV) {T : Set ℝ} (hT : T.Countable) {M : ℝ → Set Layer}
    (hM : ∀ t ∈ T, MeasurableSet (M t)) : P38.MeasurableLocalProperty (Read T M) := by
  intro V
  have hg := gap_pos
  have hle : MeasurableSet {p : Window × ℝ × Fld V | p.1 ≤ V} :=
    measurable_fst (Lib.N25_1.measurableSet_le_window V)
  have mB : Measurable fun p : Window × ℝ × Fld V =>
      if p.1 ≤ V then HH (2 * heightGap) (2 * heightGap) p.1 p.2.1 (restrictField p.1 p.2.2)
      else emptyLayer := (filler h1 V (by linarith) (by linarith) (by linarith)).joint
  have mF (n : ℕ) := meas_pl (X := Window × ℝ × Fld V) (V := fun p => p.1)
    (χ := fun p => rmap p.1 (rationalPoint n)) measurable_fst
    (fun z _ => measurable_rmap.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_const)))
    (fun p => rmap_cont _ _) mB
  have e : {p : Window × ℝ × Fld V | p.1 ≤ V ∧ Read T M p.1 p.2.1 (restrictField p.1 p.2.2)} =
      {p : Window × ℝ × Fld V | p.1 ≤ V} ∩ ⋂ t ∈ T, ({p | p.2.1 = t}ᶜ ∪ ⋂ n : ℕ,
        ({p | Disky p.1 (rationalPoint n)}ᶜ ∪
          {p | pl p.1 (rmap p.1 (rationalPoint n)) (if p.1 ≤ V then
            HH (2 * heightGap) (2 * heightGap) p.1 p.2.1 (restrictField p.1 p.2.2)
            else emptyLayer) ∈ M t})) := by
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff, Read,
      ← imp_iff_not_or]
    refine and_congr_right fun hp => ?_
    simp only [hp, ite_true]
    rfl
  rw [e]
  refine hle.inter (MeasurableSet.biInter hT fun t ht => ?_)
  refine (measurableSet_eq_fun measurable_snd.fst measurable_const).compl.union
    (MeasurableSet.iInter fun n => ?_)
  exact ((measurable_fst.prodMk measurable_const) measurableSet_disky).compl.union (mF n (hM t ht))

theorem read_ae (h1 : TV) {T : Set ℝ} {M : ℝ → Set Layer}
    (hM : ∀ t ∈ T, ∀ᵐ J ∂levelLaw t, can t J ∈ M t) {V : Window} (hV : S43.BoundedDisk V) (c : ℝ) :
    ∀ᵐ k ∂gffLaw V (fun _ => c), Read T M V c k := by
  by_cases hc : c ∈ T
  · have key : ∀ᵐ k ∂gffLaw V (fun _ => c), ∀ n, Disky V (rationalPoint n) →
        pl V (rmap V (rationalPoint n)) (L2 c V k) ∈ M c := by
      refine ae_all_iff.2 fun n => ?_
      by_cases hz : Disky V (rationalPoint n)
      · have hχ := rmap_conf hV hz.1
        have h5 := hM c hc
        rw [show (levelLaw c) = gffLaw dWin fun _ => c from rfl, ← bk_law hχ hV.2 c] at h5
        filter_upwards [ae_of_ae_map (bk_meas hχ).aemeasurable h5,
          pl_two h1 hV.2 (Or.inl hV) (dom_conn hV) hχ c] with k b1 b2 _
        rw [b2]; exact b1
      · exact ae_of_all _ fun _ h => absurd h hz
    filter_upwards [key] with k hk t _ he n hn
    subst he; exact hk n hn
  · exact ae_of_all _ fun k t ht he => absurd (he ▸ ht) hc

/-- **Assembly**: the outer traces of all nodes. -/
theorem outer_of (hF : S43.U6_1a) (hL : ∀ c, LoopsAt c)
    (hC : ∀ U : Window, S43.BoundedDisk U → ∀ (c : ℝ) (S : Set ℝ), S.Finite →
      ∀ A : Fld U → Layer, IsRev U (gffLaw U fun _ => c) S A →
      ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ n, CellIndex U (A h) n →
        closure (points (cell U (A h) n)) ⊆ points U →
          Centered h (layerMean U (A h)) (outer (cell U (A h) n))) :
    P1064.OuterTraces := by
  intro U hU c
  have h1 : TV := ⟨hF.1, hF.2.1⟩
  have hPr := gff_prob hU.2 c
  have := P223.layer_standardBorel
  have : StandardBorelSpace (Fld dWin) := LQGMetric.standardBorelSpace_distOn dWin
  let T : Set ℝ := ⋃ m, genS c m
  have hT : T.Countable := countable_iUnion fun m => (genS_finite c m).countable
  have hgood (t : ℝ) : ∃ M : Set Layer, MeasurableSet M ∧ (∀ P ∈ M, GoodL t P) ∧
      ∀ᵐ J ∂levelLaw t, can t J ∈ M := by
    have hP : IsProbabilityMeasure (levelLaw t) := gff_prob P465.bd t
    have h2 := push_ae (can_meas h1 t) (all_good h1 (hL t))
    refine ⟨(toMeasurable ((levelLaw t).map (can t)) {P | ¬ GoodL t P})ᶜ,
      (measurableSet_toMeasurable _ _).compl, fun P hP => ?_, ?_⟩
    · by_contra h; exact hP (subset_toMeasurable _ _ h)
    · refine ae_of_ae_map (can_meas h1 t).aemeasurable (measure_mono_null (t :=
        toMeasurable ((levelLaw t).map (can t)) {P | ¬ GoodL t P}) (fun P hP => ?_) ?_)
      · exact not_not.1 hP
      · rw [measure_toMeasurable]; exact h2
  choose M hM1 hM2 hM3 using hgood
  filter_upwards [P38.ae_all_node_properties hF.1 (read_meas h1 hT fun t _ => hM1 t)
      (fun V hV c => read_ae h1 (fun t _ => hM3 t) hV c) hU c,
    P38.s43_ae_node_boundedDisk hF hU c, gen_good h1 hU c,
    ae_all_iff.2 fun m => (gen_rev h1 hU c m).lab,
    ae_all_iff.2 fun m => hC U hU c _ (genS_finite c (m + 1)) _ (gen_rev h1 hU c (m + 1))]
    with h a1 a2 a3 a4 a5 i s hs
  have hs0 : S43.ActiveNode U c h s := hs.1
  have hs1 : CellIndex (S43.nodeState U c h s).1 (S43.nodeLayer U c h s) i := hs.2
  obtain ⟨n, n1, -, n3, n4, n5⟩ := node_cell hU a3 s hs0
  obtain ⟨m1, m2, -⟩ := n5 i hs1
  have hlab : (S43.nodeState U c h s).2 ∈ T := by
    rw [← n3]; exact mem_iUnion.2 ⟨s.length, a4 _ n n1⟩
  have hs0' : P38.ActiveNode U c h s := (P38.s43_activeNode _ _ _ _).1 hs0
  have hD : S43.BoundedDisk (S43.nodeState U c h s).1 := by
    rw [P38.s43_nodeState]; exact a2 s hs0'
  have hR : Read T M (S43.nodeState U c h s).1 (S43.nodeState U c h s).2
      (restrictField (S43.nodeState U c h s).1 h) := by
    rw [P38.s43_nodeState]; exact a1 s hs0'
  have hVU : (S43.nodeState U c h s).1 ≤ U := by
    rw [P38.s43_nodeState]; exact P38.node_domain_subset_root U c h s
  set V := (S43.nodeState U c h s).1 with hV
  set ℓ := (S43.nodeState U c h s).2 with hℓ
  have hri : rationalPoint i ∈ points V := hs1.1.1
  have hχ := rmap_conf hD hri
  have hg := hM2 ℓ _ (hR ℓ hlab rfl i (P38.boundedDisk_disky hD hri))
  obtain ⟨j, j1, j2⟩ := cell_pl hχ hs1
  have h5 := push_ok hχ (hg j j1) (g := layerMean U (gen U c (s.length + 1) h)) fun x hx => n4 x hx
  have e : points (S43.nodeState U c h (i :: s)).1 = rmap V (rationalPoint i) ''
      points (cell dWin (pl V (rmap V (rationalPoint i)) (S43.nodeLayer U c h s)) j) := j2
  have hcl : closure (points (S43.nodeState U c h (i :: s)).1) ⊆ points U := by
    rw [e]; exact h5.1.trans hVU
  have h7 := a5 s.length i m1 (by rw [m2]; exact hcl)
  rw [m2] at h7
  exact trace_of_flat (hU.2.subset (subset_closure.trans hcl)) hcl h7 (by rw [e]; exact h5.2)

end CriticalFK.P1195
