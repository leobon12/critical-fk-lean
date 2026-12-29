import CriticalFK.P887Kernels
import CriticalFK.P599Entry
import CriticalFK.P1296Factor

/-! P887, second route: `P597.Gap6` as typed. The projector of Lemma 7.15 is the same for any two free surfaces,
whatever their scales, and in any units. Here: records of one block in given units, joinings of two surfaces, and the
common projector from equality of shapes and areas. Paper pp. 121-123, 128. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P887
open I01

/-- What a local projector may read: payload and entry modes. -/
abbrev Observed := BlockPayload × (ℕ → EntryMode)

/-- Observation and actual continuations of one block. -/
abbrev BlockRecord := Observed × TreeArray

/-- The record of block b in the units of the scale r times larger, with the labels numbered inside the entries. -/
def recordAt {Ω : Type} (L : BlockLimits Ω) (c : FiniteChartCode) (b : Fin c.blocks) (r : ℝ)
    (z : Ω × MosaicMarks) : BlockRecord :=
  ((convertPayload r (L.actual c b z).2,fun i => normalMode ((L.cut c z).2.1 (some b) i)),
    fun i => convertTree r (normalTree ((L.cut c z).2.1 (some b) i) ((L.cut c z).2.2 (some b) i)))

/-- A measure with the null sets of the records of all mark bounds. -/
def recordLaw {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (L : BlockLimits Ω) (c : FiniteChartCode)
    (b : Fin c.blocks) (r : ℝ) : Measure BlockRecord :=
  Measure.sum fun bound => (limitChartMeasure p c bound).map (recordAt L c b r)

/-- Two blocks of one local type, on two extractions of random size with any scales and any readings, each in its own
units: under every joining with equal observations the continuations are related by Ψ. -/
def Twins (Ψ : S12.PrimaryInput → S12.PrimaryInput → Prop) : Prop :=
  ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (p : PrimaryData Ω) (q : PrimaryData Ω')
    (F G : LocalReaders) (L : BlockLimits Ω) (N : BlockLimits Ω'),
    IsBlockExtraction p F L → IsBlockExtraction q G N → ∀ c c' : FiniteChartCode, c.Separable → c'.Separable →
    ∀ (b : Fin c.blocks) (b' : Fin c'.blocks), SameLocal ⟨c,b⟩ ⟨c',b'⟩ → ∀ r s : ℝ, 0 < r → 0 < s →
    ∀ ρ : Measure (BlockRecord × BlockRecord), IsFiniteMeasure ρ →
      ρ.map Prod.fst ≪ recordLaw p L c b r → ρ.map Prod.snd ≪ recordLaw q N c' b' s →
      (∀ᵐ v ∂ρ, v.1.1 = v.2.1) → ∀ᵐ v ∂ρ, ∀ i, Ψ (v.1.2 i) (v.2.2 i)

def RootShapes : Prop := Twins fun U V => P559.nodeShape (U []) = P559.nodeShape (V [])
def LowerShapes : Prop := Twins fun U V => ∀ a, a ≠ [] → P559.nodeShape (U a) = P559.nodeShape (V a)
def NodeAreas : Prop := Twins fun U V => ∀ a, P559.nodeArea (U a) = P559.nodeArea (V a)

/-- A free surface with the reference laws of a surface of exact size, whose entries dominate. -/
def FreePartner : Prop :=
  ∀ (n : ℕ → ℕ) (Ω : Type) [MeasurableSpace Ω] (y : RawSurfaceData Ω) (T : CostUnits) (F : LocalReaders)
    (N : BlockLimits Ω), LocalFamily F → IsSurfaceBlocks (.unit n) y T F N →
    ∃ (Ω₁ : Type) (_ : MeasurableSpace Ω₁) (y₁ : RawSurfaceData Ω₁) (T₁ : CostUnits) (F₁ : LocalReaders)
      (N₁ : BlockLimits Ω₁), LocalFamily F₁ ∧ IsSurfaceBlocks .free y₁ T₁ F₁ N₁ ∧ N₁.reference = N.reference ∧
      ∀ c : FiniteChartCode, c.Separable → c.HasReservoir → ∀ (b : Fin c.blocks) (bound : ℕ),
        (limitChartMeasure y.primary c bound).map (fun z => entryData c b (N.cut c z)) ≪
          (limitChartMeasure y₁.primary c bound).map (fun z => entryData c b (N₁.cut c z))

theorem twins_equal (h1 : RootShapes) (h2 : LowerShapes) (h3 : NodeAreas) : Twins fun U V => U = V := by
  intro Ω Ω' _ _ p q F G L N hp hq c c' hc hc' b b' hs r s hr hs' ρ hρ a1 a2 ho
  filter_upwards [h1 Ω Ω' p q F G L N hp hq c c' hc hc' b b' hs r s hr hs' ρ hρ a1 a2 ho,
    h2 Ω Ω' p q F G L N hp hq c c' hc hc' b b' hs r s hr hs' ρ hρ a1 a2 ho,
    h3 Ω Ω' p q F G L N hp hq c c' hc hc' b b' hs r s hr hs' ρ hρ a1 a2 ho] with v e1 e2 e3 i
  funext a
  refine P559.node_eq_of_shape_area ?_ (e3 i a)
  by_cases ha : a = []
  · rw [ha]; exact e1 i
  · exact e2 i a ha

theorem same_refl (q : LocalChartType) : SameLocal q q := ⟨rfl,rfl,rfl,rfl,rfl,rfl,HEq.rfl⟩
theorem same_symm {q q' : LocalChartType} (h : SameLocal q q') : SameLocal q' q :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.1.symm,h.2.2.2.1.symm,h.2.2.2.2.1.symm,h.2.2.2.2.2.1.symm,h.2.2.2.2.2.2.symm⟩
theorem same_trans {q q' q'' : LocalChartType} (h : SameLocal q q') (h' : SameLocal q' q'') : SameLocal q q'' :=
  ⟨h.1.trans h'.1,h.2.1.trans h'.2.1,h.2.2.1.trans h'.2.2.1,h.2.2.2.1.trans h'.2.2.2.1,
    h.2.2.2.2.1.trans h'.2.2.2.2.1,h.2.2.2.2.2.1.trans h'.2.2.2.2.2.1,h.2.2.2.2.2.2.trans h'.2.2.2.2.2.2⟩

/-- A measure dominated by a sum splits into two parts, each dominated by one term. -/
theorem split_sum {X : Type} [MeasurableSpace X] (ν A B : Measure X) [SFinite A] [SFinite B] (h : ν ≪ A + B) :
    ∃ S : Set X, MeasurableSet S ∧ ν.restrict S ≪ A ∧ ν.restrict Sᶜ ≪ B := by
  let C := A.toFinite + B.toFinite
  have hC : ν ≪ C := h.trans (Measure.AbsolutelyContinuous.add
    (absolutelyContinuous_toFinite A) (absolutelyContinuous_toFinite B))
  have hd : Measurable (A.toFinite.rnDeriv C) := Measure.measurable_rnDeriv _ _
  have hA : A.toFinite ≪ C := Measure.AbsolutelyContinuous.rfl.add_right _
  have hw : C.withDensity (A.toFinite.rnDeriv C) = A.toFinite := Measure.withDensity_rnDeriv_eq _ _ hA
  let S : Set X := {a | A.toFinite.rnDeriv C a ≠ 0}
  have hS : MeasurableSet S := (hd (measurableSet_singleton 0)).compl
  refine ⟨S, hS, ?_, ?_⟩
  · refine Measure.AbsolutelyContinuous.trans ?_ (toFinite_absolutelyContinuous A)
    refine Measure.AbsolutelyContinuous.mk fun E hE h0 => ?_
    rw [Measure.restrict_apply hE]
    refine hC ?_
    rw [← hw, withDensity_apply_eq_zero hd] at h0
    rw [inter_comm]
    exact h0
  · refine Measure.AbsolutelyContinuous.trans ?_ (toFinite_absolutelyContinuous B)
    refine Measure.AbsolutelyContinuous.mk fun E hE h0 => ?_
    rw [Measure.restrict_apply hE]
    refine hC ?_
    have h1 : A.toFinite (E ∩ Sᶜ) = 0 := by
      rw [← hw, withDensity_apply_eq_zero hd]
      have : {a | A.toFinite.rnDeriv C a ≠ 0} ∩ (E ∩ Sᶜ) = ∅ := by
        ext a; simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false]
        exact fun k => k.2.2 k.1
      rw [this, measure_empty]
    change (A.toFinite + B.toFinite) (E ∩ Sᶜ) = 0
    rw [Measure.add_apply, h1, zero_add]
    exact measure_mono_null inter_subset_left h0

section Common
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {p : PrimaryData Ω} {q : PrimaryData Ω'}
  {F G : LocalReaders} {L : BlockLimits Ω} {N : BlockLimits Ω'}

theorem measurable_recordAt (hL : ActualBlockLimits p F L) (c : FiniteChartCode) (b : Fin c.blocks) {r : ℝ}
    (hr : 0 < r) : Measurable (recordAt L c b r) := by
  have h1 := hL.2.1 c
  have hm : ∀ i, Measurable fun z => (L.cut c z).2.1 (some b) i := fun i => by fun_prop
  have ht : ∀ i, Measurable fun z => (L.cut c z).2.2 (some b) i := fun i => by fun_prop
  refine (((P597.measurable_convertPayload r hr).comp (hL.1 c b).snd).prodMk
    (measurable_pi_iff.2 fun i => P599.normalMode_measurable.comp (hm i))).prodMk (measurable_pi_iff.2 fun i => ?_)
  exact (P597.measurable_convertTree r hr).comp (P599.normalTree_measurable.comp ((hm i).prodMk (ht i)))

/-- One Borel projector for both blocks. -/
theorem common_projector (h : Twins fun U V => U = V) (hp : IsBlockExtraction p F L) (hq : IsBlockExtraction q G N)
    {c c' : FiniteChartCode} (hc : c.Separable) (hc' : c'.Separable) {b : Fin c.blocks} {b' : Fin c'.blocks}
    (hs : SameLocal ⟨c,b⟩ ⟨c',b'⟩) {r s : ℝ} (hr : 0 < r) (hs' : 0 < s) :
    ∃ g : Observed → TreeArray, Measurable g ∧ (∀ᵐ v ∂recordLaw p L c b r, g v.1 = v.2) ∧
      ∀ᵐ v ∂recordLaw q N c' b' s, g v.1 = v.2 := by
  have f1 : ∀ n, IsFiniteMeasure (limitChartMeasure p c n) := fun n => (hp.2.2.2.2.2 c n).2.1
  have f2 : ∀ n, IsFiniteMeasure (limitChartMeasure q c' n) := fun n => (hq.2.2.2.2.2 c' n).2.1
  let A := recordLaw p L c b r
  let B := recordLaw q N c' b' s
  let μ : ℕ → Measure BlockRecord := fun n => (limitChartMeasure p c n).map (recordAt L c b r) +
    (limitChartMeasure q c' n).map (recordAt N c' b' s)
  have hsum : Measure.sum μ = A + B := (Measure.sum_add_sum _ _).symm
  have : Nonempty TreeArray := ⟨fun _ => S12.emptyPrimary⟩
  obtain ⟨g, hg, hgo⟩ := P1296.Gap8_of BlockRecord Observed TreeArray μ Prod.fst Prod.snd
    (fun n => inferInstance) measurable_fst measurable_snd (by
      intro ν hν hac ρ hρ
      obtain ⟨hρ1, h1, h2, ho⟩ := hρ
      rw [hsum] at hac
      have : SFinite A := by change SFinite (Measure.sum _); infer_instance
      have : SFinite B := by change SFinite (Measure.sum _); infer_instance
      obtain ⟨S, hS, a1, a2⟩ := split_sum ν A B hac
      have key : ∀ U V : Set BlockRecord, MeasurableSet U → MeasurableSet V →
          (∀ᵐ v ∂ρ.restrict (U ×ˢ V), ∀ i, v.1.2 i = v.2.2 i) → ∀ᵐ v ∂ρ, v.1 ∈ U → v.2 ∈ V → v.1.2 = v.2.2 := by
        intro U V hU hV k
        filter_upwards [ae_imp_of_ae_restrict k] with v hv e1 e2
        exact funext (hv ⟨e1,e2⟩)
      have mf : ∀ U V : Set BlockRecord, MeasurableSet U → MeasurableSet V →
          (ρ.restrict (U ×ˢ V)).map Prod.fst ≪ ν.restrict U := by
        intro U V hU hV
        refine Measure.AbsolutelyContinuous.mk fun E hE h0 => ?_
        rw [Measure.restrict_apply hE, ← h1, Measure.fst_apply (hE.inter hU)] at h0
        rw [Measure.map_apply measurable_fst hE, Measure.restrict_apply (measurable_fst hE)]
        refine measure_mono_null ?_ h0
        rintro v ⟨hv1, hv2⟩
        exact ⟨hv1,hv2.1⟩
      have ms : ∀ U V : Set BlockRecord, MeasurableSet U → MeasurableSet V →
          (ρ.restrict (U ×ˢ V)).map Prod.snd ≪ ν.restrict V := by
        intro U V hU hV
        refine Measure.AbsolutelyContinuous.mk fun E hE h0 => ?_
        rw [Measure.restrict_apply hE, ← h2, Measure.snd_apply (hE.inter hV)] at h0
        rw [Measure.map_apply measurable_snd hE, Measure.restrict_apply (measurable_snd hE)]
        refine measure_mono_null ?_ h0
        rintro v ⟨hv1, hv2⟩
        exact ⟨hv1,hv2.2⟩
      have ho' : ∀ W, ∀ᵐ v ∂ρ.restrict W, v.1.1 = v.2.1 := fun W => ae_restrict_of_ae ho
      have k1 := key S S hS hS (h Ω Ω p p F F L L hp hp c c hc hc b b (same_refl _) r r hr hr _ inferInstance
        ((mf S S hS hS).trans a1) ((ms S S hS hS).trans a1) (ho' _))
      have k2 := key S Sᶜ hS hS.compl (h Ω Ω' p q F G L N hp hq c c' hc hc' b b' hs r s hr hs' _ inferInstance
        ((mf S _ hS hS.compl).trans a1) ((ms S _ hS hS.compl).trans a2) (ho' _))
      have k3 := key Sᶜ S hS.compl hS (h Ω' Ω q p G F N L hq hp c' c hc' hc b' b (same_symm hs) s r hs' hr _
        inferInstance ((mf _ S hS.compl hS).trans a2) ((ms _ S hS.compl hS).trans a1) (ho' _))
      have k4 := key Sᶜ Sᶜ hS.compl hS.compl (h Ω' Ω' q q G G N N hq hq c' c' hc' hc' b' b' (same_refl _) s s hs' hs'
        _ inferInstance ((mf _ _ hS.compl hS.compl).trans a2) ((ms _ _ hS.compl hS.compl).trans a2) (ho' _))
      filter_upwards [k1, k2, k3, k4] with v e1 e2 e3 e4
      by_cases u1 : v.1 ∈ S <;> by_cases u2 : v.2 ∈ S
      · exact e1 u1 u2
      · exact e2 u1 u2
      · exact e3 u1 u2
      · exact e4 u1 u2)
  have hall : ∀ᵐ v ∂A + B, g v.1 = v.2 := by
    rw [← hsum]; exact Measure.ae_sum_iff.2 hgo
  exact ⟨g, hg, (ae_add_measure_iff.1 hall).1, (ae_add_measure_iff.1 hall).2⟩

end Common
end CriticalFK.P887
