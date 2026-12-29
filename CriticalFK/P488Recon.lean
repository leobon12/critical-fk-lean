import CriticalFK.P488Record
import CriticalFK.P191Couple
import CriticalFK.P192Push

/-! P488: **a disk is rebuilt from split, word, pieces and one uniform number**; a detached piece may be replaced by any
disk of the same perimeter. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical unitInterval
namespace CriticalFK.P488
open S48 S08

def bodyLaw (k : ℕ) : Measure Body := (fillLaw k).prod rootLaw
instance (k : ℕ) : IsProbabilityMeasure (bodyLaw k) := by unfold bodyLaw; infer_instance
def tapesLaw : Measure (ℕ → Tape) := Measure.infinitePi fun _ => tapeLaw
instance : IsProbabilityMeasure tapesLaw := by unfold tapesLaw; infer_instance

lemma join_law (k : ℕ) : ((bodyLaw k).prod tapesLaw).map join = finiteLaw k := by
  have h1 : MeasurePreserving (Prod.map id glue) ((fillLaw k).prod (rootLaw.prod tapesLaw)) ((fillLaw k).prod tapeLaw) :=
    (MeasurePreserving.id _).prod ⟨measurable_glue, glue_law⟩
  exact (h1.comp (measurePreserving_prodAssoc (fillLaw k) rootLaw tapesLaw)).map_eq

lemma atom_ae {D : Type} [MeasurableSpace D] [DiscreteMeasurableSpace D] [Countable D] (μ : Measure D) :
    ∀ᵐ d ∂μ, μ {d} ≠ 0 := by
  rw [ae_iff]
  have e : {d | ¬ μ {d} ≠ 0} = ⋃ d ∈ {d | μ {d} = 0}, {d} := by ext d; simp
  rw [e]
  exact (measure_biUnion_null_iff (Set.to_countable _)).2 fun d hd => hd

/-- Discrete almost sure properties hold at every atom. -/
lemma of_atom {D : Type} [MeasurableSpace D] {μ : Measure D} {P : D → Prop} (h : ∀ᵐ d ∂μ, P d) {d : D} (hd : μ {d} ≠ 0) :
    P d := by
  by_contra hP
  exact hd (measure_mono_null (singleton_subset_iff.2 hP) (ae_iff.1 h))

/-- The law of a map of the first coordinate which is only almost everywhere measurable. -/
lemma prod_map_ae {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → Y} (hf : AEMeasurable f μ) {R : Y → I → Z} (hR : Measurable (Function.uncurry R)) :
    ((μ.map f).prod (volume : Measure I)).map (Function.uncurry R) = (μ.prod volume).map fun w => R (f w.1) w.2 := by
  have h0 : ∀ᵐ w ∂μ.prod (volume : Measure I), hf.mk f w.1 = f w.1 :=
    Measure.quasiMeasurePreserving_fst.ae (hf.ae_eq_mk.symm)
  have hp := Measure.map_prod_map μ (volume : Measure I) hf.measurable_mk measurable_id
  rw [Measure.map_id] at hp
  rw [Measure.map_congr hf.ae_eq_mk, hp, Measure.map_map hR (hf.measurable_mk.prodMap measurable_id)]
  exact Measure.map_congr (h0.mono fun w hw => by simp [Function.uncurry, hw])

theorem exists_recon (h1 : ExplorationExists) (h2 : FiniteFresh) {k : ℕ} (hk : 2 ≤ k) :
    ∃ R : Word × (ℕ → FDisk) → I → FDisk, Measurable (Function.uncurry R) ∧
      ((recLaw k).prod (volume : Measure I)).map (Function.uncurry R) = finiteLaw k ∧
      ∀ᵐ w ∂(recLaw k).prod (volume : Measure I), Fits k w.1.1 w.1.2 (R w.1 w.2) ∧
        ∀ i₀ C, i₀ < w.1.1.2.length → C.1.1 = childAt w.1.1 i₀ →
          Fits k w.1.1 (Function.update w.1.2 i₀ C) (R (w.1.1, Function.update w.1.2 i₀ C) w.2) := by
  have := P163.countable_step
  have := P163.countable_lengths
  obtain ⟨hm, hrec⟩ := recLaw_eq h2 hk
  have hrecP : IsProbabilityMeasure (recLaw k) := by rw [← hrec]; infer_instance
  have : Nonempty Rec := ⟨((⟨0, 0⟩, []), (default : Cells))⟩
  -- the record as a function of disk and root sequence
  obtain ⟨ψ, hψ, hψ'⟩ := exists_pick (X := Body) (D := Rec) (E := fun δ => {y | Reads y δ}) measurableSet_reads
  have hfin : ∀ᵐ x ∂finiteLaw k, x.1.1 = k ∧ Reads (body x) (ψ (body x)) ∧ ψ (body x) = cells (recOf x) := by
    filter_upwards [record_ae h1 hk] with x ⟨g1, g2, g3⟩
    have g4 : Reads (body x) (ψ (body x)) := hψ' _ _ g2
    exact ⟨g1, g4, g3 _ g4⟩
  have hjoin : ∀ᵐ z ∂(bodyLaw k).prod tapesLaw, z.1.1.1 = k ∧ Reads z.1 (ψ z.1) ∧ ψ z.1 = cells (recOf (join z)) := by
    rw [← join_law k] at hfin
    exact (ae_of_ae_map measurable_join.aemeasurable hfin).mono fun z hz => hz
  have hbody : ∀ᵐ y ∂bodyLaw k, y.1.1 = k ∧ Reads y (ψ y) :=
    (Measure.ae_ae_of_ae_prod hjoin).mono fun y hy => by
      obtain ⟨c, hc⟩ := hy.exists; exact ⟨hc.1, hc.2.1⟩
  -- the noise
  let N : Measure (Body × Rec) := (bodyLaw k).map fun y => (y, ψ y)
  have hNm : Measurable fun y : Body => (y, ψ y) := measurable_id.prodMk hψ
  obtain ⟨g, hg, hgN⟩ := P191.noise (Q := N)
  have hN2 : N.map Prod.snd = (bodyLaw k).map ψ := by rw [Measure.map_map measurable_snd hNm]; rfl
  rw [hN2] at hgN
  have hcellm := measurable_cells
  have hδ : (bodyLaw k).map ψ = (recLaw k).map cells := by
    have e1 : (bodyLaw k).map ψ = ((bodyLaw k).prod tapesLaw).map fun z => ψ z.1 := by
      rw [show (fun z : Body × (ℕ → Tape) => ψ z.1) = ψ ∘ Prod.fst from rfl, ← Measure.map_map hψ measurable_fst]
      congr 1; exact (Measure.fst_prod).symm
    have hm' := hm
    rw [← join_law k] at hm'
    rw [e1, ← hrec, ← join_law k, AEMeasurable.map_map_of_aemeasurable hcellm.aemeasurable hm',
      AEMeasurable.map_map_of_aemeasurable (hcellm.comp_aemeasurable hm') measurable_join.aemeasurable]
    exact Measure.map_congr (hjoin.mono fun z hz => hz.2.2)
  have hread : ∀ᵐ r ∂(volume : Measure I), ∀ δ : Rec, ((bodyLaw k).map ψ) {δ} ≠ 0 → (g δ r).1.1 = k ∧ Reads (g δ r) δ := by
    have h3 : ∀ᵐ z ∂N, z.1.1.1 = k ∧ Reads z.1 z.2 := P192.ae_map_push hNm hbody
    have hgm : Measurable fun z : Rec × I => (g z.1 z.2, z.1) := hg.prodMk measurable_fst
    rw [← hgN] at h3
    have h4 := Measure.ae_ae_of_ae_prod (ae_of_ae_map hgm.aemeasurable h3)
    refine ae_all_iff.2 fun δ => ?_
    by_cases hδ0 : ((bodyLaw k).map ψ) {δ} = 0
    · exact .of_forall fun r h => absurd hδ0 h
    · exact (of_atom h4 hδ0).mono fun r hr _ => hr
  let R : Word × (ℕ → FDisk) → I → FDisk := fun y r => join (g (cells y) r, fun i => (y.2 i).2)
  have hR : Measurable (Function.uncurry R) := by
    refine measurable_join.comp ((hg.comp ((hcellm.comp measurable_fst).prodMk measurable_snd)).prodMk ?_)
    fun_prop
  refine ⟨R, hR, ?_, ?_⟩
  · -- the law
    have hm' := hm
    rw [← join_law k] at hm'
    have hm2 : AEMeasurable (recOf ∘ join) ((bodyLaw k).prod tapesLaw) := hm'.comp_measurable measurable_join
    have e1 : recLaw k = ((bodyLaw k).prod tapesLaw).map (recOf ∘ join) := by
      rw [← hrec, ← join_law k, AEMeasurable.map_map_of_aemeasurable hm' measurable_join.aemeasurable]
    rw [e1, prod_map_ae hm2 hR]
    -- the body is drawn again given its record
    have hG : MeasurePreserving (fun z : Body × I => g (ψ z.1) z.2) ((bodyLaw k).prod volume) (bodyLaw k) := by
      refine ⟨hg.comp ((hψ.comp measurable_fst).prodMk measurable_snd), ?_⟩
      have hp := Measure.map_prod_map (bodyLaw k) (volume : Measure I) hψ measurable_id
      rw [Measure.map_id] at hp
      have h5 := congrArg (Measure.map Prod.fst) hgN
      have hgm : Measurable fun z : Rec × I => (g z.1 z.2, z.1) := hg.prodMk measurable_fst
      rw [Measure.map_map measurable_fst hgm, Measure.map_map measurable_fst hNm, hp,
        Measure.map_map (measurable_fst.comp hgm) (hψ.prodMap measurable_id)] at h5
      exact h5.trans Measure.map_id
    have hswap : MeasurePreserving (fun z : (Body × (ℕ → Tape)) × I => ((z.1.1, z.2), z.1.2))
        (((bodyLaw k).prod tapesLaw).prod volume) (((bodyLaw k).prod volume).prod tapesLaw) := by
      have a1 := measurePreserving_prodAssoc (bodyLaw k) tapesLaw (volume : Measure I)
      have a2 := (MeasurePreserving.id (bodyLaw k)).prod (Measure.measurePreserving_swap (μ := tapesLaw) (ν := (volume : Measure I)))
      have a3 := (measurePreserving_prodAssoc (bodyLaw k) (volume : Measure I) tapesLaw).symm
      exact a3.comp (a2.comp a1)
    have hfinal := ((⟨measurable_join, join_law k⟩ : MeasurePreserving join ((bodyLaw k).prod tapesLaw) (finiteLaw k)).comp
      ((hG.prod (MeasurePreserving.id tapesLaw)).comp hswap)).map_eq
    rw [← hfinal]
    refine Measure.map_congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hjoin] with w ⟨_, _, hw⟩
    have ht : (fun i => ((recOf (join w.1)).2 i).2) = w.1.2 := by funext i; rw [recOf_tape]; rfl
    change join (g (cells (recOf (join w.1))) w.2, (fun i => ((recOf (join w.1)).2 i).2)) = join (g (ψ w.1.1) w.2, w.1.2)
    rw [← hw, ht]
  · -- the exploration
    have hB : ∀ᵐ y ∂recLaw k, ((bodyLaw k).map ψ) {cells y} ≠ 0 ∧ ∀ i₀ C, i₀ < y.1.2.length → C.1.1 = childAt y.1 i₀ →
        ((bodyLaw k).map ψ) {cells (y.1, Function.update y.2 i₀ C)} ≠ 0 := by
      rw [hδ]
      filter_upwards [ae_of_ae_map hcellm.aemeasurable (atom_ae ((recLaw k).map cells))] with y hy
      refine ⟨hy, fun i₀ C hi hC => ?_⟩
      have hy' : (recLaw k).map cells {cells (y.1, y.2)} ≠ 0 := hy
      rw [cells_mass] at hy' ⊢
      have hq := right_ne_zero_of_mul hy'
      refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i hir => ?_) hq
      by_cases hii : i = i₀
      · subst hii
        rw [Function.update_self, of_atom (childLaw h2 hk) hq i hi.ne, ← hC]
        exact finiteLaw_atom C.1
      · rw [Function.update_of_ne hii]
        exact Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul hy') i hir
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hB, Measure.quasiMeasurePreserving_snd.ae hread] with w ⟨b1, b2⟩ b3
    refine ⟨fits_of_reads (b3 _ b1).1 (b3 _ b1).2, fun i₀ C hi hC => ?_⟩
    exact fits_of_reads (y := (w.1.1, Function.update w.1.2 i₀ C)) (b3 _ (b2 i₀ C hi hC)).1 (b3 _ (b2 i₀ C hi hC)).2

end CriticalFK.P488
#print axioms CriticalFK.P488.exists_recon
