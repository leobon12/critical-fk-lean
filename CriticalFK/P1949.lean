import CriticalFK.P1949Claim
import CriticalFK.P1949Lattice
import CriticalFK.P1587Measurable
import CriticalFK.P1768Plan

/-! P1949: **the costs of a disk do not see the touching point** (`P1768.DiskLaw`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1949
open I01 P1768 P1586

/-- Perimeter of a first node. -/
def perN (n : Node) : ℝ := n.elim (fun _ => 0) P598.perimOf
theorem perN_measurable : Measurable perN := Measurable.sumElim measurable_const P1587.perim_measurable

/-- What a content shows from its source. -/
def seenC (C : Content) : Seen :=
  ((fun i => if i = 0 then perN (C.1 []) else 0,fun _ => stepWordPath 0 []),labN (C.1 []),bareT C.1)

theorem seenC_measurable : Measurable seenC := by
  have h0 : Measurable fun C : Content => C.1 [] := (measurable_pi_apply _).comp measurable_fst
  refine Measurable.prodMk (Measurable.prodMk (measurable_pi_iff.2 fun i => ?_) measurable_const)
    ((labN_continuous.measurable.comp h0).prodMk (bareT_continuous.measurable.comp measurable_fst))
  by_cases hi : i = 0
  · simp only [hi, ite_true]; exact perN_measurable.comp h0
  · simp only [hi, ite_false]; exact measurable_const

/-- The turned content of a disk shows the same as its entry data. -/
theorem seen_turned {v : SurfaceInput} {a : S12.Address} {q : S12.PrimaryNode} (hq : P598.nodeAt v a = some q)
    (hS : Strong ((P1587.diskEntry v a).2.2 0 [])) : seenC (turned (content v a)) = seenE (P1587.diskEntry v a) := by
  have e0 : (P1587.diskEntry v a).2.2 0 = P598.treeBelow a v.1 := rfl
  have e1 := P1587.tree_nil hq
  have hr : (turned (content v a)).1 [] = .inr (turnNode (Encodable.encode ([] : S12.Address),q.2)) := by
    change Function.update (P598.treeBelow a v.1) [] ((P598.treeBelow a v.1 []).map id turnNode) [] = _
    rw [Function.update_self, e1]; rfl
  refine Prod.ext (Prod.ext (funext fun i => ?_) rfl) (Prod.ext ?_ ?_)
  · change (if i = 0 then perN ((turned (content v a)).1 []) else 0) = if i = 0 then P1587.perimAt v a else 0
    rw [hr, P1587.perimAt, hq]; rfl
  · change labN ((turned (content v a)).1 []) = labN ((P1587.diskEntry v a).2.2 0 [])
    rw [hr, e0, e1]
    funext k
    obtain ⟨y,hy,hl⟩ := hS.1 k
    rw [e0, e1] at hl
    have hl' : q.2.2.2.2.2.2.2.1 k = .inr y := hl
    change circ 0 ((q.2.2.2.2.2.2.2.1 k).map id _) = circ q.2.2.2.1 (q.2.2.2.2.2.2.2.1 k)
    rw [hl']
    change wheel ((if 0 ≤ y ∧ y < 1 then Int.fract (y - q.2.2.2.1) else y) - 0) = wheel (y - q.2.2.2.1)
    rw [ite_eq_left (show 0 ≤ y ∧ y < 1 from hy), sub_zero, wheel_fract]
  · change bareT (turned (content v a)).1 = bareT (P598.treeBelow a v.1)
    funext d
    unfold bareT
    by_cases hd : d = []
    · subst hd
      rw [Function.update_self, Function.update_self, hr, e1]; rfl
    · rw [Function.update_of_ne hd, Function.update_of_ne hd]
      exact Function.update_of_ne hd _ _

theorem costKernel_congr {ρ ρ' : Measure Block} [IsFiniteMeasure ρ] [IsFiniteMeasure ρ'] (h : ρ = ρ') : costKernel ρ = costKernel ρ' := by
  subst h; rfl

/-- One reference law for all disks of one extraction. -/
def discLaw {Ω : Type} (L : BlockLimits Ω) : Measure Block :=
  if h : ∃ q : Σ c : FiniteChartCode, Fin c.blocks, OneDisk q.1 q.2 ∧ blockLattice q.1 q.2 = ⊤ then L.reference h.choose.1 h.choose.2 else 0

theorem diskLaw_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hE : PrimaryExtractionExists) (hM : MosaicLimitsExist)
    (hR : L7_15_readers) (hd : L7_15_dense_actual) (hf : U7_4_factorization_actual) (h16 : L7_16_actual) (hcomplete : CompletionLimitExists)
    (h72 : E7_2_embedded_actual) : DiskLaw := by
  intro Ψ hm hΨ Ω _ x T L hx
  have hex : IsBlockExtraction x.primary (stageReaders (readerOf Ψ) T) L := IsSurfaceBlocks.block hx
  have hfin : ∀ c b, IsProbabilityMeasure (L.reference c b) := fun c b => (hex.2.2.1 c b).1
  have hF : ∀ (c : FiniteChartCode) (b : Fin c.blocks) (j : ℕ), stageReaders (readerOf Ψ) T j c b =
      readerOf Ψ ((fun j => (fun a => T.passage a j,fun a => T.length a j)) j) c b := fun _ _ _ => rfl
  have hdisc : IsFiniteMeasure (discLaw L) := by unfold discLaw; split <;> infer_instance
  have hsame : ∀ (c : FiniteChartCode) (b : Fin c.blocks), OneDisk c b → blockLattice c b = ⊤ → L.reference c b = discLaw L := by
    intro c b ⟨i,h⟩ hL
    have hq : ∃ q : Σ c : FiniteChartCode, Fin c.blocks, OneDisk q.1 q.2 ∧ blockLattice q.1 q.2 = ⊤ := ⟨⟨c,b⟩,⟨i,h⟩,hL⟩
    unfold discLaw
    rw [dite_eq_left hq]
    obtain ⟨⟨i',h'⟩,hL'⟩ := hq.choose_spec
    refine P563.weakLimit_unique (hex.2.2.1 c b).2 ?_
    have := (hex.2.2.1 hq.choose.1 hq.choose.2).2
    refine Eq.mp (congrArg (fun μ => S03.WeakLimit μ _) (funext fun j => ?_)) this
    exact (pair_same h h' hL hL' Ψ _ _).symm
  obtain ⟨N,hNm,-,hN⟩ := h72 L.reference
  refine ⟨(costKernel (discLaw L)).comap seenC seenC_measurable,inferInstance,?_⟩
  intro c hc b ⟨i,h⟩ bound a ha ha0 S hS hSn hSe
  by_cases h0 : limitChartMeasure x.primary c bound = 0
  · simp [h0]
  have href := hsame c b ⟨i,h⟩ (lattice_full h1 h3 hE hM hex.1 hc.1 h h0)
  have hQ := finite_limitChart (c := c) hex bound
  have hY : AEMeasurable (markedInput x) (limitChartMeasure x.primary c bound) :=
    ((((P589.SurfaceInputMeasurable_of .free Ω x hx.1).2).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
      measurable_snd.aemeasurable).mono_measure Measure.restrict_le_self
  have hstrong := entry_ae h hm hΨ (hF c b) hR hf h16 hcomplete hd h1 h3 hex hc bound
  have hlive : ∀ᵐ z ∂limitChartMeasure x.primary c bound, ∀ v, (x.primary.limit z.1).tree a = .inr v → 0 < v.2.2.2.2.1 :=
    (P1785.fine_ae h1 h3 hex.1 c bound).mono fun z g v hv => (P1160.node_good g.typ.conv.good hv).life_pos
  have hrule := (hN .free Ω x T _ L hx rfl c hc (fun n hn => by cases hn)).2 bound
  have hview := fun (V : Set (ℕ → ℝ≥0∞)) (hV : MeasurableSet V) (n : EntryData → ℝ≥0∞) (hn : Measurable n) hh =>
    kernel_view h hm hΨ (hF c b) hR hf h16 hcomplete hd h1 h3 hex hc bound hV (n := n) hn hh
  rw [costKernel_congr href] at hview
  set Q := limitChartMeasure x.primary c bound
  have mcost : Measurable fun z => costsOf (L.actual c b z).2 := costsOf_measurable.comp (payload_measurable hex b)
  -- the product rule for this block and an event of the costs
  have rule : ∀ (A : Set ((SurfaceInput × MosaicMarks) × ChartCut c)), MeasurableSet A → ∀ V : Set (ℕ → ℝ≥0∞), MeasurableSet V →
      Q {z | (markedInput x z,L.cut c z) ∈ A ∧ costsOf (L.actual c b z).2 ∈ V} =
        ∫⁻ z in {z | (markedInput x z,L.cut c z) ∈ A}, N c b (entryData c b (L.cut c z)) (costsOf ⁻¹' V) ∂Q := by
    intro A hA V hV
    have h2 := hrule A hA (fun b' => if b' = b then costsOf ⁻¹' V else univ) fun b' => by
      by_cases hb : b' = b
      · simp only [hb, ite_true]; exact costsOf_measurable hV
      · simp only [hb, ite_false]; exact .univ
    have h3 : {z | (markedInput x z,L.cut c z) ∈ A ∧ ∀ b', (L.actual c b' z).2 ∈ (if b' = b then costsOf ⁻¹' V else univ : Set BlockPayload)} =
        {z | (markedInput x z,L.cut c z) ∈ A ∧ costsOf (L.actual c b z).2 ∈ V} := by
      ext z
      refine and_congr_right fun _ => ⟨fun h => by simpa using h b,fun h b' => ?_⟩
      by_cases hb : b' = b
      · subst hb; simpa using h
      · simp [hb]
    rw [h3] at h2
    refine h2.trans (lintegral_congr fun z => ?_)
    rw [Finset.prod_eq_single b]
    · simp
    · intro b' _ hb
      have := hNm c b'
      simp [hb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  let κ := ((costKernel (discLaw L)).comap seenC seenC_measurable).comap (fun m : SurfaceInput × MosaicMarks => turned (content m.1 a)) (seen_measurable a)
  have : IsFiniteMeasure ((Q.restrict (markedInput x ⁻¹' S)).map (fun z => (markedInput x z,costsOf (L.actual c b z).2))) :=
    Measure.isFiniteMeasure_map _ _
  refine Measure.ext_prod fun {B V} hB hV => ?_
  have hBS := hB.inter hS
  have hYr : AEMeasurable (markedInput x) (Q.restrict (markedInput x ⁻¹' S)) := hY.mono_measure Measure.restrict_le_self
  rw [Measure.map_apply_of_aemeasurable (hYr.prodMk mcost.aemeasurable) (hB.prod hV), Measure.compProd_apply_prod hB hV,
    ← Measure.restrict_map_of_aemeasurable hY hS, Measure.restrict_restrict hB, Measure.restrict_map_of_aemeasurable hY hBS,
    lintegral_map' (Kernel.measurable_coe _ hV).aemeasurable (hY.mono_measure Measure.restrict_le_self),
    Measure.restrict_apply₀' (hY.nullMeasurableSet_preimage hS)]
  have e1 : (fun z => (markedInput x z,costsOf (L.actual c b z).2)) ⁻¹' B ×ˢ V ∩ markedInput x ⁻¹' S =
      {z | (markedInput x z,L.cut c z) ∈ (B ∩ S) ×ˢ (univ : Set (ChartCut c)) ∧ costsOf (L.actual c b z).2 ∈ V} := by
    ext z
    constructor
    · rintro ⟨⟨h1,h2⟩,h3⟩; exact ⟨⟨⟨h1,h3⟩,trivial⟩,h2⟩
    · rintro ⟨⟨⟨h1,h3⟩,-⟩,h2⟩; exact ⟨⟨h1,h2⟩,h3⟩
  rw [e1, rule _ (hBS.prod .univ) V hV]
  have e2 : {z | (markedInput x z,L.cut c z) ∈ (B ∩ S) ×ˢ (univ : Set (ChartCut c))} = markedInput x ⁻¹' (B ∩ S) := by
    ext z; exact and_iff_left trivial
  rw [e2]
  have hv := hview V hV (fun e => N c b e (costsOf ⁻¹' V)) (Kernel.measurable_coe _ (costsOf_measurable hV)) fun D hD => by
    have mD : MeasurableSet {q : (SurfaceInput × MosaicMarks) × ChartCut c | entryData c b q.2 ∈ D} :=
      ((P599.entryData_measurable c b).comp measurable_snd) hD
    exact rule _ mD V hV
  refine lintegral_congr_ae ((ae_restrict_iff'₀ (hY.nullMeasurableSet_preimage hBS)).2 ?_)
  filter_upwards [hv, hSe, hstrong, hlive] with z z1 z2 z3 z4 hz
  have hzS : markedInput x z ∈ S := hz.2
  have he := z2 hzS
  obtain ⟨q,q1,q2,q3,q4⟩ := hSn _ hzS
  have hfr : entryData c b (L.cut c z) ∈ Fresh := by
    rw [he]
    refine ⟨fun k => ?_,?_⟩
    · change (if k = 0 then P1587.modeAt (surfaceInput x z.1) a else freshMode).1 = true
      by_cases hk : k = 0
      · rw [ite_eq_left hk, P1587.modeAt, show P598.nodeAt (surfaceInput x z.1) a = some q from q1]
        change (P598.modeOf q).1 = true
        rw [P1587.fresh_mode q4]
      · rw [ite_eq_right hk]; rfl
    · refine lt_min ?_ ?_
      · change 0 < P1587.perimAt (surfaceInput x z.1) a
        rw [P1587.perimAt, show P598.nodeAt (surfaceInput x z.1) a = some q from q1]
        exact q3
      · change 0 < durN (P598.treeBelow a (surfaceInput x z.1).1 [])
        rw [P1587.tree_nil (v := surfaceInput x z.1) q1]
        refine dur_pos.2 (z4 q ?_).ne'
        have q5 : P598.nodeAt (surfaceInput x z.1) a = some q := q1
        unfold P598.nodeAt at q5
        change (surfaceInput x z.1).1 a = _
        cases hw : (surfaceInput x z.1).1 a with
        | inl w => rw [hw] at q5; cases q5
        | inr w => rw [hw] at q5; rw [Option.some.inj q5]
  have hs' := z3 (fun k => (normal_fst _).symm.trans (hfr.1 k))
  have hs := hs'.2 (hs'.1.1 hfr.2)
  have h5 := z1 hfr
  rw [h5]
  have h6 : seenC (turned (content (surfaceInput x z.1) a)) = seenE (entryData c b (L.cut c z)) := by
    rw [he]; exact seen_turned q1 (by rw [← he]; exact hs.2.1)
  rw [← h6]
  rfl

end CriticalFK.P1949

/-- **`P1768.Gap2`**, from named earlier statements. -/
theorem CriticalFK.P1949.Gap2_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hE : CriticalFK.I01.PrimaryExtractionExists)
    (hM : CriticalFK.I01.MosaicLimitsExist) (hR : CriticalFK.I01.L7_15_readers) (hd : CriticalFK.I01.L7_15_dense_actual)
    (hf : CriticalFK.I01.U7_4_factorization_actual) (h16 : CriticalFK.I01.L7_16_actual) (hcomplete : CriticalFK.I01.CompletionLimitExists)
    (h72 : CriticalFK.I01.E7_2_embedded_actual) : CriticalFK.P1768.Gap2 :=
  CriticalFK.P1949.diskLaw_of h1 h3 hE hM hR hd hf h16 hcomplete h72
#print axioms CriticalFK.P1949.Gap2_of
