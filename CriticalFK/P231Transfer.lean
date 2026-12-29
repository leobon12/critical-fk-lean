import CriticalFK.P231Mixture

/-! P231: the transfer to the slots of the comparison experiment. -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P231
open S11
open S07 (Node freshTreeUniforms)

/-- Boundary length of a disk. -/
def massOf (D : S04.DiskState) : ℝ := ((D.2.2 : Measure ℂ) univ).toReal

theorem measurable_massOf : Measurable massOf := (P91.measurable_mass.comp measurable_snd.snd).ennreal_toReal

variable {S : Set TreeSp} {c : ℝ}

/-- The input for `slot_null`: it does not look at the marks. -/
def lenGate (c : ℝ) (j : ℕ) (S : Set TreeSp) : Set (S05.MarkedD × Fld dWin) :=
  {x | 0 < massOf x.1.1.1 ∧ (massOf x.1.1.1 ∈ goodLen c S → badEnds j (goodEnd S) (x.1.1.1, x.2) = 0)}

theorem measurable_lenGate (hS : MeasurableSet S) (j : ℕ) : MeasurableSet (lenGate c j S) := by
  have h1 : Measurable fun x : S05.MarkedD × Fld dWin => massOf x.1.1.1 := measurable_massOf.comp measurable_fst.fst.fst
  have h2 : Measurable fun x : S05.MarkedD × Fld dWin => badEnds j (goodEnd S) (x.1.1.1, x.2) :=
    (measurable_badEnds j (measurable_goodEnd hS)).comp (measurable_fst.fst.fst.prodMk measurable_snd)
  have e : lenGate c j S = {x | 0 < massOf x.1.1.1} ∩ ({x | massOf x.1.1.1 ∈ goodLen c S}ᶜ ∪
      {x | badEnds j (goodEnd S) (x.1.1.1, x.2) = 0}) := by
    ext x; simp only [lenGate, mem_ofPred_eq, mem_inter_iff, mem_union, mem_compl_iff]; tauto
  rw [e]
  exact (measurableSet_lt measurable_const h1).inter
    ((h1 (measurable_goodLen hS)).compl.union (h2 (measurableSet_singleton 0)))

theorem lenGate_full (hL : S04.L4_4_limit) (hS : MeasurableSet S) (j : ℕ) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) :
    ∀ᵐ x ∂S07.signedInputLaw z c, x ∈ lenGate c j S := by
  have hl : 0 < S05.total z := add_pos hz.1 hz.2
  have hd := P101.disk_good hL (γ := 2) (Or.inr rfl) hl
  have hD : ∀ᵐ D ∂S04.diskLaw 2 (S05.total z), ∀ᵐ J ∂gffLaw dWin (fun _ => c),
      0 < massOf D ∧ (massOf D ∈ goodLen c S → badEnds j (goodEnd S) (D, J) = 0) := by
    by_cases hg : S05.total z ∈ goodLen c S
    · filter_upwards [ends_null hL hS hl hg j, hd] with D a b
      have e : massOf D = S05.total z := by unfold massOf; rw [b.2.1, ENNReal.toReal_ofReal hl.le]
      exact a.mono fun J hJ => ⟨e ▸ hl, fun _ => hJ⟩
    · filter_upwards [hd] with D b
      have e : massOf D = S05.total z := by unfold massOf; rw [b.2.1, ENNReal.toReal_ofReal hl.le]
      exact ae_of_all _ fun J => ⟨e ▸ hl, fun h => absurd (e ▸ h) hg⟩
  have hK : ∀ᵐ d ∂S04.sampledRootLaw 2 (S05.total z), ∀ᵐ J ∂gffLaw dWin (fun _ => c),
      0 < massOf d.1 ∧ (massOf d.1 ∈ goodLen c S → badEnds j (goodEnd S) (d.1, J) = 0) := by
    have h1 : (S04.sampledRootLaw 2 (S05.total z)).map Prod.fst = S04.diskLaw 2 (S05.total z) := by
      rw [P91.sampled_eq]
      exact P91.graph_fst _ (hd.mono fun D hD => P91.lenOf_one hl id measurable_id hD)
    rw [← h1] at hD
    exact ae_of_ae_map measurable_fst.aemeasurable hD
  have h2 : (S05.J 2 z).map Prod.fst = S04.sampledRootLaw 2 (S05.total z) := P91.prescribed_fst _
  rw [← h2] at hK
  have h3 := ae_of_ae_map measurable_fst.aemeasurable hK
  exact (Measure.ae_prod_iff_ae_ae (measurable_lenGate hS j)).2 h3

/-- A law of lengths for one slot. -/
def slotLen (P : Measure ComparisonBase) (s n : ℕ) : Measure ℝ :=
  P.map fun b => if 0 < massOf (b.quantum s n).disk then massOf (b.quantum s n).disk else 1

theorem slotLen_law {P : Measure ComparisonBase} [IsProbabilityMeasure P] (s n : ℕ) :
    LengthLaw (slotLen P s n) ∧ ∀ L : Set ℝ, (∀ᵐ l ∂slotLen P s n, l ∈ L) →
      ∀ᵐ b ∂P, 0 < massOf (b.quantum s n).disk → massOf (b.quantum s n).disk ∈ L := by
  have h1 : Measurable fun b : ComparisonBase => massOf (b.quantum s n).disk :=
    measurable_massOf.comp (measurable_disk.comp (P227.measurable_quantum s n))
  have h2 : Measurable fun b : ComparisonBase => if 0 < massOf (b.quantum s n).disk then massOf (b.quantum s n).disk else 1 :=
    Measurable.ite (measurableSet_lt measurable_const h1) h1 measurable_const
  refine ⟨⟨(Measure.isProbabilityMeasure_map_iff h2.aemeasurable).2 inferInstance, ?_⟩, fun L hL => ?_⟩
  · refine (ae_map_iff h2.aemeasurable measurableSet_Ioi).2 (ae_of_all _ fun b => ?_)
    split_ifs with h
    · exact h
    · exact one_pos
  · refine (ae_of_ae_map h2.aemeasurable hL).mono fun b hb h => ?_
    rwa [ite_eq_left h] at hb

/-- **Transfer.** -/
theorem slots_good (hL : S04.L4_4_limit) (T : TreeSp → Prop) (hT : ∀ ρ, LengthLaw ρ → ∀ᵐ w ∂treeMix ρ c, T w)
    {d : DepthReader} {P : Measure ComparisonBase} [IsProbabilityMeasure P] (hP : ∀ s n, CallerBirthMarginal d P s n)
    {Q : Measure ComparisonSample} (hPQ : FreshEndpointCoupling P Q) :
    ∀ᵐ w ∂Q, ∀ s n j, Present d w.1 s n → (slotCaller d w.1 s n).node.mean * S10.heightGap = c →
      ∀ᵐ u ∂freshTreeUniforms, T ((((w.1.quantum s n).disk, (w.2 s n).1), unitScalar d w.1 s n),
        Function.update u ([] : Node) (frac (((w.1.quantum s n).disk, (w.2 s n).1), (w.2 s n).2 j))) := by
  refine ae_all_iff.2 fun s => ae_all_iff.2 fun n => ae_all_iff.2 fun j => ?_
  obtain ⟨hρ, hmem⟩ := slotLen_law (P := P) s n
  let S : Set TreeSp := toMeasurable (treeMix (slotLen P s n) c) {w | ¬ T w}
  have hS : MeasurableSet S := measurableSet_toMeasurable _ _
  have hS0 : treeMix (slotLen P s n) c S = 0 := by rw [measure_toMeasurable]; exact hT _ hρ
  have hST : ∀ w, w ∉ S → T w := fun w hw => by_contra fun h => hw (subset_toMeasurable _ _ h)
  have hG := measurable_goodEnd hS
  obtain ⟨hm, hu, -, -⟩ := hP s n
  have hq : Measurable fun b : ComparisonBase => b.quantum s n := P227.measurable_quantum s n
  let u' := hu.mk
  let bad : ComparisonBase → ℝ≥0∞ := fun b => badEnds j (goodEnd S) ((b.quantum s n).disk, u' b)
  have hbad : Measurable bad := (measurable_badEnds j hG).comp ((measurable_disk.comp hq).prodMk hu.measurable_mk)
  let N : Set (ComparisonBase × CallerEndpoints) :=
    {p | bad p.1 = 0 ∧ ((((p.1.quantum s n).disk, p.2.1), p.2.2 j), u' p.1) ∈ (goodEnd S)ᶜ}
  have hmap : Measurable fun p : ComparisonBase × CallerEndpoints =>
      (((((p.1.quantum s n).disk, p.2.1), p.2.2 j), u' p.1) : S05.MarkedD × Fld dWin) :=
    (((measurable_disk.comp (hq.comp measurable_fst)).prodMk measurable_snd.fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd.snd)).prodMk (hu.measurable_mk.comp measurable_fst)
  have hN : MeasurableSet N := ((hbad.comp measurable_fst) (measurableSet_singleton 0)).inter (hmap hG.compl)
  have h1 := ae_slot hPQ s n hN fun b => by
    by_cases hb : bad b = 0
    · exact measure_mono_null (fun e he => he.2) hb
    · exact measure_mono_null (fun e he => absurd he.1 hb) measure_empty
  have h0 := slot_null (c := c) hL (measurable_lenGate hS j) (fun z hz => lenGate_full hL hS j hz) (hP s n) j
  have h2 : ∀ᵐ b ∂P, b ∈ {b | Present d b s n} → unitScalar d b s n = u' b ∧ ((callerMetadata d b s n).2 = c →
      badEnds j (lenGate c j S) ((b.quantum s n).disk, unitScalar d b s n) = 0) := ae_imp_of_ae_restrict (hu.ae_eq_mk.and h0)
  have h3 := hmem _ (ae_goodLen hL hS hρ hS0)
  have h4 := h2.and h3
  rw [← hPQ.1] at h4
  filter_upwards [h1, ae_of_ae_map measurable_fst.aemeasurable h4] with w a1 a2 hs hc
  obtain ⟨b1, b2⟩ := a2.1 hs
  have b4 : 0 < massOf (w.1.quantum s n).disk ∧ (massOf (w.1.quantum s n).disk ∈ goodLen c S →
      badEnds j (goodEnd S) ((w.1.quantum s n).disk, unitScalar d w.1 s n) = 0) := by
    have hp : IsProbabilityMeasure (P227.endpointLaw (0 : ℂ) ((w.1.quantum s n).disk.2.2 : Measure ℂ)) := P227.endpointLaw_prob _ _
    have h5 := measure_eq_zero_iff_ae_notMem.1 (b2 hc)
    obtain ⟨e, he⟩ := h5.exists
    exact not_not.1 he
  have b5 := b4.2 (a2.2 b4.1)
  have h6 : ((((w.1.quantum s n).disk, (w.2 s n).1), (w.2 s n).2 j), unitScalar d w.1 s n) ∈ goodEnd S := by
    by_contra hn
    refine a1 ⟨?_, ?_⟩
    · show badEnds j (goodEnd S) _ = 0
      rw [← b1]; exact b5
    · show _ ∈ (goodEnd S)ᶜ
      rw [← b1]; exact hn
  exact (measure_eq_zero_iff_ae_notMem.1 h6).mono fun u hu => hST _ hu

/-- The input for `CallerInputs_marked`: it does not look at the target. -/
def treeGate (c : ℝ) (S : Set TreeSp) : Set (S05.MarkedD × Fld dWin) :=
  {x | massOf x.1.1.1 ∈ goodLen c S → (x.1.1, x.2) ∈ goodTree S}

theorem measurable_treeGate (hS : MeasurableSet S) : MeasurableSet (treeGate c S) := by
  have h1 : Measurable fun x : S05.MarkedD × Fld dWin => massOf x.1.1.1 := measurable_massOf.comp measurable_fst.fst.fst
  have h2 : Measurable fun x : S05.MarkedD × Fld dWin => (x.1.1, x.2) := measurable_fst.fst.prodMk measurable_snd
  have e : treeGate c S = {x | massOf x.1.1.1 ∈ goodLen c S}ᶜ ∪ {x | (x.1.1, x.2) ∈ goodTree S} := by
    ext x; simp only [treeGate, mem_ofPred_eq, mem_union, mem_compl_iff]; tauto
  rw [e]
  exact (h1 (measurable_goodLen hS)).compl.union (h2 (measurable_goodTree hS))

theorem treeGate_full (hL : S04.L4_4_limit) (hS : MeasurableSet S) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) :
    ∀ᵐ x ∂S07.signedInputLaw z c, x ∈ treeGate c S := by
  have hl : 0 < S05.total z := add_pos hz.1 hz.2
  have hK : ∀ᵐ d ∂S04.sampledRootLaw 2 (S05.total z), ∀ᵐ J ∂gffLaw dWin (fun _ => c),
      massOf d.1 ∈ goodLen c S → (d, J) ∈ goodTree S := by
    by_cases hg : S05.total z ∈ goodLen c S
    · refine (measure_eq_zero_iff_ae_notMem.1 (show S04.sampledRootLaw 2 (S05.total z) (badRoot c S) = 0 from hg)).mono
        fun d hn => ?_
      have h2 : gffLaw dWin (fun _ => c) {J | (d, J) ∈ (goodTree S)ᶜ} = 0 := not_not.1 hn
      exact (measure_eq_zero_iff_ae_notMem.1 h2).mono fun J hJ _ => not_not.1 hJ
    · filter_upwards [P91.sampled_good (γ := 2) hl (P101.disk_good hL (Or.inr rfl) hl)] with d b
      have e : massOf d.1 = S05.total z := by unfold massOf; rw [b.1.2.1, ENNReal.toReal_ofReal hl.le]
      exact ae_of_all _ fun J h => absurd (e ▸ h) hg
  have h2 : (S05.J 2 z).map Prod.fst = S04.sampledRootLaw 2 (S05.total z) := P91.prescribed_fst _
  rw [← h2] at hK
  exact (Measure.ae_prod_iff_ae_ae (measurable_treeGate hS)).2 (ae_of_ae_map measurable_fst.aemeasurable hK)

/-- Every slot has positive length. -/
theorem slots_mass (hL : S04.L4_4_limit)
    {d : DepthReader} {P : Measure ComparisonBase} (hP : ∀ s n, CallerBirthMarginal d P s n)
    {Q : Measure ComparisonSample} (hPQ : FreshEndpointCoupling P Q) :
    ∀ᵐ w ∂Q, ∀ s n, Present d w.1 s n → (slotCaller d w.1 s n).node.mean * S10.heightGap = c →
      0 < massOf (w.1.quantum s n).disk ∧ ∀ j, (w.2 s n).2 j ∈ S04.boundaryCircle := by
  have hG : MeasurableSet {x : S05.MarkedD × Fld dWin | 0 < massOf x.1.1.1 ∧ x.1.2 ∈ S04.boundaryCircle} :=
    (measurableSet_lt measurable_const (measurable_massOf.comp measurable_fst.fst.fst)).inter
      (measurable_fst.snd P91.measurableSet_circle)
  have h := CallerInputs_marked (c := c) hL hP hPQ hG fun z hz => by
    have hl : 0 < S05.total z := add_pos hz.1 hz.2
    have h1 : ∀ᵐ d ∂S05.J 2 z, 0 < massOf d.1.1 ∧ d.2 ∈ S04.boundaryCircle := by
      refine (ae_map_iff (P91.measurable_mark _).aemeasurable ((measurableSet_lt measurable_const
        (measurable_massOf.comp measurable_fst.fst)).inter (measurable_snd P91.measurableSet_circle))).2 ?_
      filter_upwards [P91.sampled_good (γ := 2) hl (P101.disk_good hL (Or.inr rfl) hl)] with d b
      have e : massOf d.1 = S05.total z := by unfold massOf; rw [b.1.2.1, ENNReal.toReal_ofReal hl.le]
      exact ⟨by show 0 < massOf d.1; rw [e]; exact hl, P91.label_mem _ b.2 _⟩
    exact Measure.quasiMeasurePreserving_fst.ae h1
  exact h.mono fun w hw s n hs hc => ⟨(hw s n 0 hs hc).1, fun j => (hw s n j hs hc).2⟩

/-- **Transfer for the whole tree.** -/
theorem slots_tree (hL : S04.L4_4_limit) (T : TreeSp → Prop) (hT : ∀ ρ, LengthLaw ρ → ∀ᵐ w ∂treeMix ρ c, T w)
    {d : DepthReader} {P : Measure ComparisonBase} [IsProbabilityMeasure P] (hP : ∀ s n, CallerBirthMarginal d P s n)
    {Q : Measure ComparisonSample} (hPQ : FreshEndpointCoupling P Q) :
    ∀ᵐ w ∂Q, ∀ s n, Present d w.1 s n → (slotCaller d w.1 s n).node.mean * S10.heightGap = c →
      ∀ᵐ u ∂freshTreeUniforms, T ((((w.1.quantum s n).disk, (w.2 s n).1), unitScalar d w.1 s n), u) := by
  refine ae_all_iff.2 fun s => ae_all_iff.2 fun n => ?_
  obtain ⟨hρ, hmem⟩ := slotLen_law (P := P) s n
  let S : Set TreeSp := toMeasurable (treeMix (slotLen P s n) c) {w | ¬ T w}
  have hS : MeasurableSet S := measurableSet_toMeasurable _ _
  have hS0 : treeMix (slotLen P s n) c S = 0 := by rw [measure_toMeasurable]; exact hT _ hρ
  have hST : ∀ w, w ∉ S → T w := fun w hw => by_contra fun h => hw (subset_toMeasurable _ _ h)
  have h3 := hmem _ (ae_goodLen hL hS hρ hS0)
  rw [← hPQ.1] at h3
  filter_upwards [CallerInputs_marked (c := c) hL hP hPQ (measurable_treeGate hS) (fun z hz => treeGate_full hL hS hz),
    slots_mass (c := c) hL hP hPQ, ae_of_ae_map measurable_fst.aemeasurable h3] with w a1 a2 a3 hs hc
  exact (measure_eq_zero_iff_ae_notMem.1 (a1 s n 0 hs hc (a3 (a2 s n hs hc).1))).mono fun u hu => hST _ hu

end CriticalFK.P231
