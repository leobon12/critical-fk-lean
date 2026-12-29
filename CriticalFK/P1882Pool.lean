import CriticalFK.P1882Fair
import CriticalFK.P1664Main
import CriticalFK.P1295Limit
import CriticalFK.P1291Entry
import CriticalFK.P1337Mark

/-! P1882: an open condition on the labels of the disk and one label of the entry has small mass in the limit if it is unlikely for
fresh numbers of a disk with large perimeter. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1882
open I01 S03 S48 P559 P656 P659 P843 P1664 P1716 P1825
attribute [-instance] P165.instMeasurableSpaceOptionNat_criticalFK

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}

/-- Bounds for fixed marks are bounds for the chart. -/
theorem marks_le (hp : IsMarkedPrimaryExtraction p) (c : FiniteChartCode) (bound : ℕ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ j (W : Set (Ω × MosaicMarks))
    (B : MosaicMarks → Set PalmSample) (t : ℝ≥0∞), MeasurableSet W → (∀ z ∈ W, z ∈ finiteChartEvent p c bound j → p.finite j z.1 ∈ B z.2) →
    (∀ m, pairLaw (p.scale j) (B m) ≤ t) → finiteChartMeasure p c bound j W ≤ t * C := by
  have := P551.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hlaw : IsProbabilityMeasure p.law := hp.1.2.2.1.1
  let R : Set MosaicMarks := univ ×ˢ P551.rankBox (mosaicRequests c.key.requests).length bound
  have hR : mosaicMarkLaw R < ∞ := by
    have hbox := Measure.count_apply_lt_top.mpr
      (P551.rankBox_finite (mosaicRequests c.key.requests).length bound)
    simpa [R, mosaicMarkLaw, Measure.prod_prod] using hbox
  have hRm : MeasurableSet R := MeasurableSet.univ.prod (Set.to_countable _).measurableSet
  refine ⟨mosaicMarkLaw R, hR.ne, fun j W B t hW h1 h2 => ?_⟩
  obtain ⟨hP, hf, hmap⟩ := hp.1.2.1 j
  have hE : MeasurableSet (finiteChartEvent p c bound j) := P1115.event_measurable p c bound j hf
  unfold finiteChartMeasure
  rw [Measure.restrict_apply hW, Measure.prod_apply_symm (hW.inter hE)]
  calc _ ≤ ∫⁻ m, R.indicator (fun _ => t) m ∂mosaicMarkLaw := by
        refine lintegral_mono fun m => ?_
        by_cases hm : m ∈ R
        · rw [indicator_of_mem hm]
          refine le_trans ?_ (h2 m)
          rw [← hmap]
          exact le_trans (measure_mono (t := p.finite j ⁻¹' B m) fun ω hω => h1 (ω,m) hω.1 hω.2) (Measure.le_map_apply hf.aemeasurable _)
        · rw [indicator_of_notMem hm]
          refine le_of_eq (measure_mono_null (t := ∅) (fun ω hω => hm ?_) measure_empty)
          exact ⟨mem_univ _, hω.2.1.1.1, hω.2.1.2⟩
    _ = t * mosaicMarkLaw R := by rw [lintegral_indicator hRm, setLIntegral_const]

/-- The labels of the disk are `lam`, the label number l of the entry is y. -/
abbrev Pairs := (ℕ → Unit ⊕ ℝ) × (Unit ⊕ ℝ)

/-- Unlikely for fresh numbers of every disk of perimeter at least n. -/
def Rare (n : ℕ) (t : ℝ≥0∞) (A : Set Pairs) : Prop := ∀ C : S08.Filling, 0 < C.1 → n ≤ C.1 → ∀ y : Unit ⊕ ℝ,
  seedsLaw {v | ((fun j => .inr (fillLabels C v j), y) : Pairs) ∈ A} ≤ t

/-- What is read of a finite record. -/
theorem entry_reads (F : LocalReaders) {c : FiniteChartCode} {b : Fin c.blocks} {j i : ℕ} {z : Ω × MosaicMarks}
    (hx : (p.finite j z.1).2.2.2 = false) (hr : c.Realized (p.finite j z.1) (p.scale j) z.2)
    (hm : ((finiteJointAt p F c j z).2.2.2.1 (some b) i).1 = false) :
    ∃ d, blockEntry c b (p.finite j z.1) (p.scale j) z.2 i = some d ∧ d.fresh = false ∧ P1291.Inherited c b (p.finite j z.1) (p.scale j) z.2 i d ∧
      P1785.per ((finiteJointAt p F c j z).2.1 b).2 i = (d.disk.filling.1 : ℝ) / p.scale j ∧
      (∀ l, ((finiteJointAt p F c j z).2.2.2.1 (some b) i).2.2.1 l =
        place d.disk.filling.1 ((d.targetAt (p.finite j z.1).2.1 l).map (d.disk.boundary.idxOf ·))) ∧
      (∀ J, joinedDisk d.disk.filling.2 = some J → own ((finiteJointAt p F c j z).2.1 b).2 i = fun l =>
        .inr (fillLabels d.disk.filling (localizedDiskSeeds (p.finite j z.1).2.1 d.disk J) l)) := by
  obtain ⟨d, hd, hf⟩ := P1295.mode_entry p F c b j i z hm
  have hd' : blockEntry c b (p.finite j z.1) (p.scale j) z.2 i = some d := hd
  have hI := P1291.entry_inherited hx hr hd' hf
  refine ⟨d, hd', hf, hI, ?_, fun l => ?_, fun J hJ => ?_⟩
  · show ((blockDiskAt (actualBlockAtom c b (p.finite j z.1) (p.scale j) z.2) i).1.1 : ℝ) / p.scale j = _
    rw [hI.filling]
  · have h1 : (finiteJointAt p F c j z).2.2.2.1 (some b) i =
        signedMode (cutSign c (p.finite j z.1) (p.scale j) z.2 (some b) i) (callerMode (p.finite j z.1).2.1 d) := by
      show signedMode _ (((blockEntry c b (p.finite j z.1) (p.scale j) z.2 i).map (callerMode (p.finite j z.1).2.1)).getD freshMode) = _
      rw [hd']; rfl
    rw [h1]
    unfold signedMode callerMode
    rw [ite_eq_right (by simp [hf])]
    exact labels_place _ d 0 1 1 l
  · have h2 : own ((finiteJointAt p F c j z).2.1 b).2 i = poolLabels (p.finite j z.1).2.1 d.disk :=
      (inherited_question hI (P1118.joined_pos hJ) (F j c b)).2
    rw [h2]; funext l
    exact pool_fill _ hI.good.2 hI.good.1.1 hJ l

theorem isOpen_reads (c : FiniteChartCode) (b : Fin c.blocks) (i l : ℕ) {A : Set Pairs} (hA : IsOpen A) (κ : ℝ) :
    IsOpen {x : BlockJoint c | (x.2.2.2.1 (some b) i).1 = false ∧
      κ < P1785.per (x.2.1 b).2 i ∧ (own (x.2.1 b).2 i, (x.2.2.2.1 (some b) i).2.2.1 l) ∈ A} := by
  refine IsOpen.inter ?_ (IsOpen.inter ?_ (hA.preimage ?_))
  · have h : Continuous fun x : BlockJoint c => (x.2.2.2.1 (some b) i).1 := by fun_prop
    exact (isOpen_discrete {false}).preimage h
  · exact isOpen_lt continuous_const (by unfold P1785.per; fun_prop : Continuous fun x : BlockJoint c => P1785.per (x.2.1 b).2 i)
  · have cQ : Continuous fun u : BlockPayload => asked u i [] := by unfold asked payloadTree; fun_prop
    have co : Continuous fun x : BlockJoint c => own (x.2.1 b).2 i :=
      P1786.continuous_anyLabels.comp ((continuous_apply []).comp (cQ.comp (by fun_prop)))
    have cl : Continuous fun x : BlockJoint c => (x.2.2.2.1 (some b) i).2.2.1 l :=
      (by fun_prop : Continuous fun e : EntryMode => e.2.2.1 l).comp (by fun_prop)
    exact co.prodMk cl

/-- **Finite size**, uniformly. -/
theorem pool_finite (hp : IsMarkedPrimaryExtraction p) (F : LocalReaders) (c : FiniteChartCode) (b : Fin c.blocks) (bound i l : ℕ)
    (hm : ∀ j, Measurable (finiteJointAt p F c j)) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (A : Set Pairs), IsOpen A → ∀ (κ : ℝ), 0 < κ → ∀ n t, Rare n t A →
      ∀ᶠ j in atTop, finiteChartMeasure p c bound j (finiteJointAt p F c j ⁻¹' {x | (x.2.2.2.1 (some b) i).1 = false ∧
        κ < P1785.per (x.2.1 b).2 i ∧ (own (x.2.1 b).2 i, (x.2.2.2.1 (some b) i).2.2.1 l) ∈ A}) ≤ t * C := by
  obtain ⟨C, hC, h⟩ := marks_le hp c bound
  refine ⟨Fintype.card (Name c.key.requests i) * C, ENNReal.mul_ne_top (by finiteness) hC, fun A hA κ hκ n t ht => ?_⟩
  filter_upwards [hp.1.1.eventually_ge_atTop (max 1 (n / κ))] with j hj
  have hP : 0 < p.scale j := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hj)
  have hPn : (n : ℝ) ≤ κ * p.scale j := by
    have := (le_max_right _ _).trans hj
    rw [div_le_iff₀ hκ] at this; linarith
  obtain ⟨-, hf, hmap⟩ := hp.1.2.1 j
  have hlaw : IsProbabilityMeasure p.law := hp.1.2.2.1.1
  have hprob : IsProbabilityMeasure (pairLaw (p.scale j)) :=
    ⟨by rw [← hmap, Measure.map_apply hf MeasurableSet.univ, preimage_univ]; exact measure_univ⟩
  let T : S08.Filling → Option ℕ → Set Seeds := fun D q =>
    if 0 < D.1 ∧ n ≤ D.1 then {v | ((fun j => .inr (fillLabels D v j), place D.1 q) : Pairs) ∈ A} else ∅
  have hT : ∀ D q, MeasurableSet (T D q) := fun D q => by
    simp only [T]
    split_ifs
    · refine (Measurable.prodMk (Measurable.of_eval fun j => measurable_inr.comp (fill_measurable D j)) measurable_const) hA.measurableSet
    · exact .empty
  have hTt : ∀ D q, seedsLaw (T D q) ≤ t := fun D q => by
    simp only [T]
    split_ifs with h0
    · exact ht D h0.1 h0.2 _
    · simp
  let B : MosaicMarks → Set PalmSample := fun m => {x | ¬ x.2.2.2 = false} ∪ ⋃ κ' : Name c.key.requests i,
    {x | x.2.2.2 = false ∧ ∃ D c', palmFound x (sideOf (nameAddress c.key.requests κ')) (rulesOf (nameAddress c.key.requests κ'))
        (fun _ => nameSpot (p.scale j) c.key.requests m κ') = some D ∧
        palmWalk x (sideOf (nameAddress c.key.requests κ')) (rulesOf (nameAddress c.key.requests κ')) = some c' ∧ Below D c'.disk ∧
      (∃ v ∈ c'.poolKey.drop 2, Avoids D v) ∧ 0 < D.filling.1 ∧ ∀ J, joinedDisk D.filling.2 = some J →
        localizedDiskSeeds x.2.1 D J ∈ T D.filling ((c'.targetAt x.2.1 l).map (D.boundary.idxOf ·))}
  have hU := isOpen_reads c b i l hA κ
  refine (h j _ B _ (hm j hU.measurableSet) (fun z hz hE => ?_) (fun m => ?_)).trans (le_of_eq (mul_assoc t (Fintype.card (Name c.key.requests i) : ℝ≥0∞) C))
  · by_cases hx : (p.finite j z.1).2.2.2 = false
    · right
      obtain ⟨h1, h2, h3⟩ := hz
      obtain ⟨d, hd, hdf, hI, e1, e2, e3⟩ := entry_reads F hx hE.2 h1
      have e1 : κ < (d.disk.filling.1 : ℝ) / p.scale j := e1 ▸ h2
      rw [lt_div_iff₀ hP] at e1
      have hn : n ≤ d.disk.filling.1 := by exact_mod_cast (hPn.trans e1.le)
      have h0 : 0 < d.disk.filling.1 := by
        have : (0 : ℝ) < d.disk.filling.1 := (mul_pos hκ hP).trans e1
        exact_mod_cast this
      obtain ⟨κ', c', H⟩ := entry_from hx hE.2 hd hdf
      refine mem_iUnion.2 ⟨κ', hx, d.disk, c', H.found, (mosaic_palm _ _).symm.trans H.caller, H.below, H.lost, h0, fun J hJ => ?_⟩
      simp only [T]
      rw [ite_eq_left ⟨h0, hn⟩]
      have h3 : (own ((finiteJointAt p F c j z).2.1 b).2 i, ((finiteJointAt p F c j z).2.2.2.1 (some b) i).2.2.1 l) ∈ A := h3
      rw [e3 J hJ, e2 l, P1337.targetAt_congr H.pool H.rim l] at h3
      exact h3
    · exact .inl hx
  · refine (measure_union_le _ _).trans ?_
    rw [show pairLaw (p.scale j) {x | ¬ x.2.2.2 = false} = 0 from ae_iff.1 (P1311.start_bit _), zero_add]
    refine (measure_iUnion_fintype_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ t fun κ' _ => ?_).trans (le_of_eq ?_)
    · exact own_bound _ _ _ (fun _ => name_legal _ _ _ κ') l T hT hTt
    · rw [nsmul_eq_mul, Finset.card_univ, mul_comm]

end CriticalFK.P1882
