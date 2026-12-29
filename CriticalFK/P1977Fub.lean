import CriticalFK.P1977Fix
import CriticalFK.P1977Law
import CriticalFK.P1977Chart
import MoT.S05M6

/-! P1977, part 9: **random charts.** The fixed-chart theorem holds for almost every pair (chart, field) under a product law (`random_ae`). The field of the domain is the
restriction of a plane field H, the bad set is the projection of a Borel set of triples (chart, field, H), hence null-measurable, and its sections are null. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open MoT hiding Q
open scoped ENNReal Classical
namespace CriticalFK.P1977
open S10 S11 P223 P227 P1945

/-- **Fubini with an unmeasured condition on the first variable.** -/
theorem ae_prod_of {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {κ : Measure X} {ν : Measure Y} [SFinite κ] [SFinite ν] {G : Set (X × Y)}
    (hG : NullMeasurableSet G (κ.prod ν)) {S : X → Prop} (h : ∀ x, S x → ∀ᵐ y ∂ν, (x,y) ∈ G) : ∀ᵐ p ∂κ.prod ν, S p.1 → p ∈ G := by
  obtain ⟨G', h1, h2, h3⟩ := hG.exists_measurable_subset_ae_eq
  have a1 : ∀ᵐ x ∂κ, ∀ᵐ y ∂ν, (x,y) ∈ G → (x,y) ∈ G' :=
    Measure.ae_ae_of_ae_prod (h3.mono fun p hp hg => (iff_of_eq hp).2 hg)
  have mW : MeasurableSet {x | ν (Prod.mk x ⁻¹' G'ᶜ) = 0} := (measurable_measure_prodMk_left h2.compl) (measurableSet_singleton 0)
  have a2 : ∀ᵐ x ∂κ, S x → ν (Prod.mk x ⁻¹' G'ᶜ) = 0 := by
    filter_upwards [a1] with x hx hs
    have : ∀ᵐ y ∂ν, (x,y) ∈ G' := by filter_upwards [hx, h x hs] with y b1 b2 using b1 b2
    exact this
  have a3 : κ.prod ν ({x | ν (Prod.mk x ⁻¹' G'ᶜ) = 0} ×ˢ univ ∩ G'ᶜ) = 0 := by
    rw [Measure.measure_prod_null ((mW.prod MeasurableSet.univ).inter h2.compl)]
    refine .of_forall fun x => ?_
    by_cases hx : ν (Prod.mk x ⁻¹' G'ᶜ) = 0
    · exact measure_mono_null (fun y hy => hy.2) hx
    · refine measure_mono_null (fun y hy => ?_) (measure_empty (μ := ν))
      exact hx hy.1.1
  have a4 : ∀ᵐ p ∂κ.prod ν, p ∉ {x | ν (Prod.mk x ⁻¹' G'ᶜ) = 0} ×ˢ univ ∩ G'ᶜ := measure_eq_zero_iff_ae_notMem.1 a3
  filter_upwards [a4, Measure.quasiMeasurePreserving_fst.ae a2] with p b1 b2 hs
  by_contra hp
  exact b1 ⟨⟨b2 hs, trivial⟩, fun h => hp (h1 h)⟩

/-! ### Measurability -/

section
variable {Ω : Type} [MeasurableSpace Ω] {q : Ω → QuantumChart} {D : Ω → Window} {k : Ω → Fld dWin} {H : Ω → PlaneField}
  (hq : Measurable q) (hD : Measurable D) (hk : Measurable k) (hH : Measurable H)

include hq hD hk hH in
theorem meas_goodM (h1 : U6_1a) (m : ℝ) : MeasurableSet {ω | GoodM (q ω) (D ω) m (k ω) (restrictField (D ω) (H ω))} := by
  have hs := P214.famMeas_of h1
  have L1 : Measurable fun ω => halfLayer dWin 0 (k ω) := (half_tv h1).1.comp hk
  have L2 : Measurable fun ω => halfLayer (D ω) m (restrictField (D ω) (H ω)) := P214.meas_layer hs hD measurable_const hH fun _ => le_top
  have c1 : ∀ i, Measurable fun ω => cell dWin (halfLayer dWin 0 (k ω)) i := fun i => P211.meas_cell measurable_const L1 i
  have c2 : ∀ j, Measurable fun ω => cell (D ω) (halfLayer (D ω) m (restrictField (D ω) (H ω))) j := fun j => P211.meas_cell hD L2 j
  have s1 : ∀ i, Measurable fun ω => sub dWin 0 (k ω) i := fun i =>
    P214.meas_layer hs (c1 i) (((P202.measurable_label_apply i).comp L1).div_const _) hk fun ω => P202.cell_le' _ _ _
  have s2 : ∀ j, Measurable fun ω => sub (D ω) m (restrictField (D ω) (H ω)) j := fun j => by
    have e : (fun ω => sub (D ω) m (restrictField (D ω) (H ω)) j) = fun ω =>
        halfLayer (cell (D ω) (halfLayer (D ω) m (restrictField (D ω) (H ω))) j) ((halfLayer (D ω) m (restrictField (D ω) (H ω))).label j / heightGap)
          (restrictField (cell (D ω) (halfLayer (D ω) m (restrictField (D ω) (H ω))) j) (H ω)) := by
      funext ω
      unfold sub
      rw [S03S2.rest_rest (P202.cell_le' _ _ _) le_top]
    rw [e]
    exact P214.meas_layer hs (c2 j) (((P202.measurable_label_apply j).comp L2).div_const _) hH fun ω => le_top
  refine (meas_relM hq measurable_const hD L1 L2 _).inter ?_
  show MeasurableSet {ω | ∀ i j, CellIndex dWin (halfLayer dWin 0 (k ω)) i → CellIndex (D ω) (halfLayer (D ω) m (restrictField (D ω) (H ω))) j → _ → _}
  simp only [ofPred_forall]
  refine .iInter fun i => .iInter fun j => ?_
  exact P212.meas_imp ((measurable_const.prodMk L1) (P202.measurableSet_cellIndex i)) (P212.meas_imp ((hD.prodMk L2) (P202.measurableSet_cellIndex j))
    (P212.meas_imp (meas_meet hq (c1 i) (c2 j)) (meas_relM hq (c1 i) (c2 j) (s1 i) (s2 j) _)))

/-- The window on which the chart is read. -/
def win' (q : QuantumChart) : Window := if Nice q then offPole q else ⊥

theorem win_eq {q : QuantumChart} (h : Nice q) : win' q = offPole q := ite_eq_left h

theorem meas_win' : Measurable win' := Measurable.ite meas_nice measurable_offPole measurable_const

theorem conf_win (q : QuantumChart) : Conf q.coord (win' q) ⊤ := by
  by_cases h : Nice q
  · rw [win_eq h]; exact conf_of h
  · rw [show win' q = ⊥ from ite_eq_right h]
    exact ⟨fun _ h => absurd h id, fun _ h => absurd h id, fun _ h => absurd h id⟩

theorem win_le (q : QuantumChart) : win' q ≤ dWin := by
  by_cases h : Nice q
  · rw [win_eq h]; exact offPole_le
  · rw [show win' q = ⊥ from ite_eq_right h]; exact bot_le

/-- The chart reads the plane field H as k. -/
def Reading (q : QuantumChart) (k : Fld dWin) (H : PlaneField) : Prop :=
  Nice q ∧ (⟨win' q, restrictField (win' q) k⟩ : Patch) = ⟨win' q, chg 0 (win' q) q.coord H⟩

theorem reading_iff {q : QuantumChart} {k : Fld dWin} {H : PlaneField} (h : Nice q) :
    Reading q k H ↔ restrictField (offPole q) k = chg 0 (offPole q) q.coord H := by
  unfold Reading
  rw [win_eq h]
  constructor
  · rintro ⟨-, h2⟩; injection h2
  · exact fun h2 => ⟨h, by rw [h2]⟩

include hq hk hH in
theorem meas_reading (c : ℝ) : MeasurableSet {ω | Reading (q ω) (shift (k ω) c) (H ω)} := by
  have mk : Measurable fun ω => shift (k ω) c := (P211.meas_shift c).comp hk
  have mV : Measurable fun ω => win' (q ω) := meas_win'.comp hq
  have p2 : Measurable fun ω => (⟨win' (q ω), chg 0 (win' (q ω)) (q ω).coord (H ω)⟩ : Patch) := by
    refine S05M6.measurable_chg_patch 0 (p := fun ω => (⟨⊤, H ω⟩ : Patch)) ((Lib.N30_2PatchReplay.measurable_patch_mk ⊤).comp hH) mV (fun ω => conf_win _) fun z => ?_
    have h1 : MeasurableSet {ω | z ∈ points (win' (q ω))} := (mV.prodMk (measurable_const (a := z))) P201.meas_mem2
    exact Measurable.ite h1 (IGBlueprint.Lib.N34_4.OfChordMeas.measurable_value.comp (measurable_embed'.comp (hq.prodMk measurable_const))) measurable_const
  have p1 : Measurable fun ω => (⟨win' (q ω), restrictField (win' (q ω)) (shift (k ω) c)⟩ : Patch) := by
    have h2 := S05M6.measurable_chg_patch 0 (p := fun ω => (⟨dWin, shift (k ω) c⟩ : Patch)) (V := fun ω => win' (q ω)) (F := fun _ => id)
      ((Lib.N30_2PatchReplay.measurable_patch_mk dWin).comp mk) mV (fun ω => S03S2.conf_incl (win_le _)) fun z => by
        have h1 : MeasurableSet {ω | z ∈ points (win' (q ω))} := (mV.prodMk (measurable_const (a := z))) P201.meas_mem2
        exact Measurable.ite h1 measurable_const measurable_const
    have e : (fun ω => (⟨win' (q ω), restrictField (win' (q ω)) (shift (k ω) c)⟩ : Patch)) = fun ω => ⟨win' (q ω), chg 0 (win' (q ω)) id (shift (k ω) c)⟩ := by
      funext ω; rw [S03S2.chg_incl 0 (win_le _)]
    rw [e]; exact h2
  have := Lib.N2_3.standardBorelSpace_pcode
  have h3 := measurableSet_eq_fun (Lib.N2_3.measurable_pcode.comp p1) (Lib.N2_3.measurable_pcode.comp p2)
  refine (hq meas_nice).inter ((congrArg MeasurableSet (Set.ext fun ω => ?_)).mp h3)
  exact ⟨fun h => by
      have h4 := congrArg Lib.N2_3.pdec h
      simp only [Function.comp, Lib.N2_3.pdec_pcode] at h4
      exact h4, fun h => congrArg Lib.N2_3.pcode h⟩
end

/-! ### The random chart -/

/-- **Random charts.** -/
theorem random_ae (h1 : U6_1a) (κ : Measure QuantumChart) [IsProbabilityMeasure κ] (m : ℝ) :
    ∀ᵐ p ∂κ.prod (gffLaw dWin fun _ => (0:ℝ) * heightGap), ∀ D, Tame p.1 D → ∀ T : Fld D, Seen p.1 T (shift p.2 (m * heightGap)) → GoodM p.1 D m p.2 T := by
  have := P227.quantum_standard
  have := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  have := LQGMetric.standardBorelSpace_distOn dWin
  have hP := P202.isProbability_gff P214.adm_disk ((0:ℝ) * heightGap)
  set ν := gffLaw dWin fun _ => (0:ℝ) * heightGap with hν
  have hr := region_ae κ
  let D' := hr.mk region
  have mD : Measurable D' := hr.measurable_mk
  let c := m * heightGap
  have mq : Measurable fun x : (QuantumChart × Fld dWin) × PlaneField => x.1.1 := measurable_fst.fst
  have mk : Measurable fun x : (QuantumChart × Fld dWin) × PlaneField => x.1.2 := measurable_fst.snd
  have mH : Measurable fun x : (QuantumChart × Fld dWin) × PlaneField => x.2 := measurable_snd
  have r1 : MeasurableSet {x : (QuantumChart × Fld dWin) × PlaneField | Reading x.1.1 (shift x.1.2 c) x.2} := meas_reading mq mk mH c
  have r2 : MeasurableSet {x : (QuantumChart × Fld dWin) × PlaneField | GoodM x.1.1 (D' x.1.1) m x.1.2 (restrictField (D' x.1.1) x.2)} :=
    meas_goodM mq (mD.comp mq) mk mH h1 m
  have e1 := InteractingSLE.nullMeasurableSet_setOf_exists r1 (κ.prod ν)
  have e2 := InteractingSLE.nullMeasurableSet_setOf_exists (r1.inter r2.compl) (κ.prod ν)
  have seen : ∀ {q : QuantumChart} {D : Window} (h : Tame q D) (k : Fld dWin) (H : PlaneField), Reading q k H ↔ Seen q (restrictField D H) k := fun {q D} h k H => by
    rw [reading_iff (nice_of h.fits)]
    unfold Seen
    rw [S03S2.chg_rest 0 (P231.coord_into h.fits) le_top]
  have key := ae_prod_of (e1.inter e2.compl) (S := fun q => (∃ D, Tame q D) ∧ region q = D' q) (fun q => by
    rintro ⟨⟨D, h⟩, hD⟩
    rw [region_eq h.fits] at hD
    have a1 := fixed_ae h1 h m
    have a2 := (seen_law h c).2 _ (plane_ae (seen_law h c).1 c)
    rw [show c = (0:ℝ) * heightGap + m * heightGap by simp [c], ← P211.gff_up P214.adm_disk] at a2
    filter_upwards [a1, ae_of_ae_map (P211.meas_shift _).aemeasurable a2] with k b1 b2
    constructor
    · obtain ⟨H, hH⟩ := b2 _ (field_seen h.fits _)
      refine ⟨H, (seen h _ H).2 ?_⟩
      rw [hH]; exact field_seen h.fits _
    · rintro ⟨H, c1, c2⟩
      have c2 : ¬GoodM q (D' q) m k (restrictField (D' q) H) := c2
      rw [← hD] at c2
      exact c2 (b1 _ ((seen h _ H).1 c1)))
  filter_upwards [key, Measure.quasiMeasurePreserving_fst.ae hr.ae_eq_mk] with p hp hR D h T hT
  obtain ⟨⟨H, c1⟩, c2⟩ := hp ⟨⟨D, h⟩, hR⟩
  have c1 : Reading p.1 (shift p.2 c) H := c1
  have e := (field_eq h.fits hT).symm.trans (field_eq h.fits ((seen h _ H).1 c1))
  by_contra hb
  refine c2 ⟨H, c1, ?_⟩
  show ¬GoodM p.1 (D' p.1) m p.2 (restrictField (D' p.1) H)
  rw [← show D = D' p.1 from (region_eq h.fits).symm.trans hR, ← e]
  exact hb

end CriticalFK.P1977
