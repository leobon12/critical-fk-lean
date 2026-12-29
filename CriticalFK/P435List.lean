import CriticalFK.P435Mark
import CriticalFK.P435Read

/-! P435, second cut, part 9: the readings of the list of ALL pieces of a cut on one side, as integrals over the surface which was cut. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open CriticalFK.P291 (CG rf rf_apply sgn sgn_ne Lst)
open MoT.S15B2 (On on_order on_apart)
open MoT.S05M5 (Occ ob len_occ)
open MoT.POIA (nexp nexp_add nexp_le_one measurable_nexp nexp_zero nexp_ne_top)
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P435

variable {c : Curve} {s : Side} {p q : Piece} {V : HField} {Θ : HField → ℝ≥0∞} {e : CutData}

theorem ob_eq (r : RawChain HField) (i : Occ r) : ob r i = fieldAt r i := (MoT.S13V.fieldAt_eq (S05M5.eq_some r i)).symm

/-- Two pieces in order: every outer point of the first is closer to 0. -/
theorem og_before (hc : Good c) (hp : On c s p) (hq : On c s q) {G K : ℝ → ℝ} (hG : Og s p G) (hK : Og s q K)
    (h : p.a s.opp < q.a s.opp) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : G x < K y := by
  have hU : p.U ≠ q.U := fun e => h.ne (MoT.S15B2.on_same hc hp hq e).1
  have h1 : p.a s < q.a s := (on_order hc hp hq s).2 h
  have h2 := S13P1.outer_disjoint hc hp hq hU
  rw [S13P1.outer_eq hp, S13P1.outer_eq hq] at h2
  obtain ⟨w, mw, hw⟩ := S13X.ray_dist s
  have hqa := S13P1.mem_a hq s
  have hpb := S13P1.mem_b hp s
  have hqb := S13P1.mem_b hq s
  have h3 : p.b s ≤ q.a s := by
    by_contra hlt
    push Not at hlt
    obtain ⟨t, ht1, ht2⟩ := exists_between (lt_min hlt (MoT.S15B2.on_runs hq s).2.1)
    have ht : t ∈ Ico (0 : ℝ) 1 := ⟨hqa.1.trans ht1.le, (ht2.trans_le (min_le_left _ _)).trans_le hpb.2⟩
    exact disjoint_left.1 h2 ⟨t, ⟨h1.trans ht1, ht2.trans_le (min_le_left _ _)⟩, (hw t ht).2⟩
      ⟨t, ⟨ht1, ht2.trans_le (min_le_right _ _)⟩, (hw t ht).2⟩
  have h4 : s.sign * G x ∈ outerImage p.F s (Ioi 0) := ⟨x, hx, hG.eq x hx⟩
  have h5 : s.sign * K y ∈ outerImage q.F s (Ioi 0) := ⟨y, hy, hK.eq y hy⟩
  rw [S13P1.outer_eq hp] at h4
  rw [S13P1.outer_eq hq] at h5
  obtain ⟨t, ht, e⟩ := h4
  obtain ⟨u, hu, e'⟩ := h5
  have it : t ∈ Ico (0 : ℝ) 1 := ⟨(S13P1.mem_a hp s).1.trans ht.1.le, ht.2.trans_le hpb.2⟩
  have iu : u ∈ Ico (0 : ℝ) 1 := ⟨hqa.1.trans hu.1.le, hu.2.trans_le hqb.2⟩
  have e1 : w t = G x := mul_left_cancel₀ (sgn_ne s) (S13O.realPt_inj ((hw t it).2.symm.trans e))
  have e2 : w u = K y := mul_left_cancel₀ (sgn_ne s) (S13O.realPt_inj ((hw u iu).2.symm.trans e'))
  rw [← e1, ← e2]
  exact mw it iu ((ht.2.trans_le h3).trans hu.1)

section Fam
variable (hL : Lst (V, c) s e) {G : Occ e.out → ℝ → ℝ} (hG : ∀ i : Occ e.out, Og s (e.piece i) (G i))
include hL

theorem exists_fam : ∃ G : Occ e.out → ℝ → ℝ, ∀ i : Occ e.out, Og s (e.piece i) (G i) :=
  ⟨fun i => (exists_og (hL.piece i i.2)).choose, fun i => (exists_og (hL.piece i i.2)).choose_spec⟩

theorem fam_fld (i : Occ e.out) : ob e.out i = chg 2 hWin (localCoord (e.piece i).F) V := (ob_eq _ i).trans (hL.fld i i.2)

theorem fam_dom {i j : Occ e.out} (h : (e.piece i).U = (e.piece j).U) : i = j :=
  Subtype.ext (hL.list.inj i j i.2 j.2 ((hL.idx i i.2).trans (hL.idx j j.2).symm) h)

theorem fam_index (hq : On c s q) : ∃ i : Occ e.out, (e.piece i).U = q.U := by
  have hz : (S41.Cut.raw (V, c) 0).isSome := by rw [P291.raw_zero]; rfl
  obtain ⟨m, hm, -, hU⟩ := hL.list.all 0 hz q (by rw [(P291.raw_crv _ hz).2]; exact hq)
  exact ⟨⟨m, hm⟩, hU⟩

theorem fam_ne {i j : Occ e.out} (h : i ≠ j) : lab e.out i < lab e.out j ∨ lab e.out j < lab e.out i := by
  rw [hL.ord i j i.2 j.2, hL.ord j i j.2 i.2]
  rcases on_apart hL.good (hL.piece i i.2) (hL.piece j j.2) (fun e => h (fam_dom hL e)) with h1 | h1
  · exact Or.inl ((MoT.S15B2.on_runs (hL.piece i i.2) _).2.1.trans_le h1)
  · exact Or.inr ((MoT.S15B2.on_runs (hL.piece j j.2) _).2.1.trans_le h1)

include hG

theorem fam_lt {i j : Occ e.out} (h : lab e.out i < lab e.out j) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : G i x < G j y :=
  og_before hL.good (hL.piece i i.2) (hL.piece j j.2) (hG i) (hG j) ((hL.ord i j i.2 j.2).1 h) hx hy

theorem fam_disj : Pairwise (Function.onFun Disjoint fun i => G i '' Ioi 0) := fun i j hne => by
  refine disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e'⟩
  rcases fam_ne hL hne with h | h
  · exact (fam_lt hL hG h hx hy).ne' e'
  · exact (fam_lt hL hG h hy hx).ne e'

theorem fam_mem {q : Piece} {x : ℝ} (hq : On c s q) (hx : s.sign * x ∈ outerImage q.F s (Ioi 0)) : ∃ i, x ∈ G i '' Ioi 0 := by
  obtain ⟨i, hi⟩ := fam_index hL hq
  rw [← S13P1.outer_same hL.good (hL.piece i i.2) hq hi, (hG i).outer _ subset_rfl] at hx
  obtain ⟨y, hy, e'⟩ := hx
  exact ⟨i, (mul_left_cancel₀ (sgn_ne s) e') ▸ hy⟩

theorem fam_cover {x : ℝ} (hx : 0 < x) (hn : s.sign * x ∉ c.realTrace) : ∃ i, x ∈ G i '' Ioi 0 := by
  obtain ⟨q, hq, h⟩ := P291.cover_outer hL.good (s := s) (v := s.sign * x) (by show 0 < s.sign * (s.sign * x); rwa [sgn]) hn
  exact fam_mem hL hG hq h

theorem fam_sum {μ : Measure ℝ} (h0 : ∀ᵐ x ∂μ, 0 < x) (h1 : ∀ᵐ x ∂μ, s.sign * x ∉ c.realTrace) (Φ : ℝ → ℝ≥0∞) :
    ∫⁻ x, Φ x ∂μ = ∑' i, ∫⁻ x in G i '' Ioi 0, Φ x ∂μ := by
  rw [← lintegral_iUnion (fun i => (hG i).meas subset_rfl measurableSet_Ioi) (fam_disj hL hG), Measure.restrict_eq_self_of_ae_mem]
  filter_upwards [h0, h1] with x hx hn
  exact mem_iUnion.2 (fam_cover hL hG hx hn)

theorem fam_mass {μ : Measure ℝ} (h0 : ∀ᵐ x ∂μ, 0 < x) (h1 : ∀ᵐ x ∂μ, s.sign * x ∉ c.realTrace) {B : Set ℝ} (hB : MeasurableSet B) :
    μ B = ∑' i, μ (G i '' Ioi 0 ∩ B) := by
  have h := fam_sum hL hG h0 h1 (B.indicator 1)
  rw [lintegral_indicator_one hB] at h
  rw [h]
  refine tsum_congr fun i => ?_
  rw [lintegral_indicator_one hB, Measure.restrict_apply hB, inter_comm]

variable (H : Ry s V) (hz : ∀ᵐ x ∂el s V, s.sign * x ∉ c.realTrace)
include H hz

/-- **The length up to an outer point of a piece.** -/
theorem fam_pre (i : Occ e.out) {y : ℝ} (hy : 0 < y) :
    eu s (G i y) V = S05M5.pre (et s) e.out i + eu s y (ob e.out i) := by
  have hr := fun i => (hG i).ry (hL.piece i i.2) H
  have e1 : ∀ j, el s V (G j '' Ioi 0) = et s (ob e.out j) := fun j => by
    rw [← (hr j).2 _ subset_rfl measurableSet_Ioi, fam_fld hL j]
    exact measure_congr (eventuallyEqSet_univ.2 (el_pos s _))
  have e2 : el s V (G i '' Ioi 0 ∩ Iio (G i y)) = eu s y (ob e.out i) := by
    have : G i '' Ioi 0 ∩ Iio (G i y) = G i '' Ioo 0 y := by
      ext x; constructor
      · rintro ⟨⟨t, ht, rfl⟩, h⟩; exact ⟨t, ⟨ht, ((hG i).mono.lt_iff_lt ht hy).1 h⟩, rfl⟩
      · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht.1, rfl⟩, (hG i).mono ht.1 hy ht.2⟩
    rw [this, ← (hr i).2 _ (fun x hx => hx.1) measurableSet_Ioo, fam_fld hL i]
    unfold eu
    refine measure_congr ?_
    filter_upwards [el_pos s (chg 2 hWin (localCoord (e.piece i).F) V)] with x hx
    exact propext ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
  have e3 : eu s y (ob e.out i) = ∑' j, if j = i then eu s y (ob e.out i) else 0 := (tsum_ite_eq i fun _ => _).symm
  rw [S05M5.pre_occ, e3, ← ENNReal.tsum_add]
  show el s V (Iio (G i y)) = _
  rw [fam_mass hL hG (el_pos s V) hz measurableSet_Iio]
  refine tsum_congr fun j => ?_
  by_cases hj : j = i
  · subst hj; rw [e2, ite_eq_left rfl, ite_eq_right (lt_irrefl _), zero_add]
  rw [ite_eq_right hj, add_zero]
  rcases fam_ne hL hj with h | h
  · rw [ite_eq_left h, ← e1 j]
    congr 1
    refine inter_eq_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩; exact fam_lt hL hG h hx hy
  · rw [ite_eq_right (not_lt.2 h.le)]
    convert measure_empty (μ := el s V)
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨⟨x, hx, rfl⟩, h'⟩; exact lt_asymm (fam_lt hL hG h hy hx) h'

/-- **The readings by length.** -/
theorem fam_run (k : ℕ) (hΘ : Measurable Θ) :
    rawRun (et s) k (bt s k Θ) e.out = ∫⁻ x, nexp (k * eu s x V) * pv s c V Θ x ∂el s V := by
  rw [fam_sum hL hG (el_pos s V) hz]
  unfold rawRun
  rw [tsum_occ e.out fun n hn => by rw [len_none hn, mul_zero]]
  refine tsum_congr fun i => ?_
  rw [len_occ, bt, ← lintegral_const_mul' _ _ (nexp_ne_top _), fam_fld hL i]
  have m1 : Measurable fun y => nexp (k * S05M5.pre (et s) e.out i) *
      (nexp (k * eu s y (chg 2 hWin (localCoord (e.piece i).F) V)) * Θ (dp y (chg 2 hWin (localCoord (e.piece i).F) V))) :=
    (Measurable.comp (g := fun q : HField × ℝ => nexp (k * eu s q.2 q.1) * Θ (dp q.2 q.1)) (f := fun y => (chg 2 hWin (localCoord (e.piece i).F) V, y))
      (measurable_btF s k hΘ) measurable_prodMk_left).const_mul _
  refine (hG i).lint (hL.piece i i.2) H m1 fun y hy => ?_
  rw [fam_pre hL hG H hz i hy, (hG i).pv hL.good (hL.piece i i.2) hy, dp_eq hy, mul_add, nexp_add, mul_assoc, fam_fld hL i]

theorem fam_chn : Chn s e.out ∧ ∑' n, S05M5.len (et s) e.out n = et s V := by
  have h1 : ∑' n, S05M5.len (et s) e.out n = et s V := by
    have h := fam_run hL hG H hz 0 (Θ := fun _ => 1) measurable_const
    have e4 : bt s 0 (fun _ => 1) = et s := by funext g; simp [bt, et]
    rw [e4] at h
    rw [show et s V = ∫⁻ _, 1 ∂el s V by simp [et], show (∑' n, S05M5.len (et s) e.out n) = rawRun (et s) 0 (et s) e.out by simp [rawRun], h,
      fam_sum hL hG (el_pos s V) hz, fam_sum hL hG (el_pos s V) hz (fun _ => 1)]
    refine tsum_congr fun i => setLIntegral_congr_fun ((hG i).meas subset_rfl measurableSet_Ioi) ?_
    rintro _ ⟨y, hy, rfl⟩
    show nexp _ * pv s c V _ (G i y) = 1
    rw [(hG i).pv hL.good (hL.piece i i.2) hy, Nat.cast_zero, zero_mul, nexp_zero, one_mul]
  refine ⟨⟨fun i => ?_, h1 ▸ measure_lt_top _ _, fun i j h => ?_⟩, h1⟩
  · rw [fam_fld hL i]; exact ((hG i).ry (hL.piece i i.2) H).1
  · by_contra hne
    rcases fam_ne hL hne with h' | h' <;> rw [h] at h' <;> exact lt_irrefl _ h'

end Fam

/-- **The readings by length of a cut.** -/
theorem lst_run (hL : Lst (V, c) s e) (H : Ry s V) (hz : ∀ᵐ x ∂el s V, s.sign * x ∉ c.realTrace) : Chn s e.out ∧
    (∑' n, S05M5.len (et s) e.out n = et s V) ∧ ∀ k : ℕ, ∀ Θ : HField → ℝ≥0∞, Measurable Θ →
      rawRun (et s) k (bt s k Θ) e.out = ∫⁻ x, nexp (k * eu s x V) * pv s c V Θ x ∂el s V := by
  obtain ⟨G, hG⟩ := exists_fam hL
  exact ⟨(fam_chn hL hG H hz).1, (fam_chn hL hG H hz).2, fun k Θ hΘ => fam_run hL hG H hz k hΘ⟩

/-- **The total length, leaving out one bad mark.** -/
theorem lst_skip (hL : Lst (V, c) s e) {q : ℝ} (hq : 0 < q) (H : Rq s q V)
    (hz : S04.boundaryCritical hWin (edg s q) V c.realTrace = 0) :
    (∀ i : Occ e.out, ∃ q', 0 < q' ∧ Rq s q' (ob e.out i)) ∧
      ∑' n, S05M5.len (sk s) e.out n = P291.unit * S04.boundaryCritical hWin (edg s q) V univ := by
  obtain ⟨G, hG⟩ := exists_fam hL
  have h := fun i : Occ e.out => (hG i).rq (hL.piece i i.2) hq H
  refine ⟨fun i => ?_, ?_⟩
  · obtain ⟨q', h1, h2, -⟩ := h i
    rw [fam_fld hL i]; exact ⟨q', h1, h2⟩
  set ν := S04.boundaryCritical hWin (edg s q) V with hν
  have e0 : ∀ B, (ν.map (rf s)) B = ν ((rf s) ⁻¹' B) := fun B => (rf s).measurableEmbedding.map_apply ν B
  have a0 : ∀ᵐ x ∂ν.map (rf s), 0 < x := by
    refine mem_ae_iff.2 ?_
    rw [e0]
    have hsub : (rf s) ⁻¹' {x | 0 < x}ᶜ ⊆ (edg s q)ᶜ := fun x hx hx' => hx hx'.1
    exact measure_mono_null hsub (P88.critical_fin (U := hWin) (edg s q) V).1
  have a1 : ∀ᵐ x ∂ν.map (rf s), s.sign * x ∉ c.realTrace := by
    refine mem_ae_iff.2 ?_
    rw [e0]
    refine measure_mono_null (fun x hx => ?_) hz
    have : s.sign * (s.sign * x) ∈ c.realTrace := by by_contra h; exact hx h
    rwa [sgn] at this
  have h3 := fam_mass hL hG a0 a1 MeasurableSet.univ
  rw [e0, preimage_univ] at h3
  rw [h3, ← ENNReal.tsum_mul_left, tsum_occ e.out fun n hn => len_none hn]
  refine tsum_congr fun i => ?_
  obtain ⟨q', h1, h2, h4⟩ := h i
  rw [len_occ, fam_fld hL i, h2.sk_eq h1, h4, inter_univ, e0, (hG i).outer _ subset_rfl, image_rf]

theorem ind_cont {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {S : Set X} (hS : MeasurableSet S) {k : X → Y} (hk : ContinuousOn k S) {F : Y → ℝ≥0∞} (hF : Measurable F) :
    Measurable (S.indicator fun x => F (k x)) := by
  have h1 : Measurable fun x : S => F (k x) := hF.comp hk.domRestrict.measurable
  refine measurable_of_restrict_of_restrict_compl hS ?_ ?_
  · convert h1 using 1; ext x; exact indicator_of_mem x.2 _
  · convert (measurable_const (a := (0 : ℝ≥0∞))) using 1; ext x; exact indicator_of_notMem x.2 _

/-- **The reading of the first piece by area.** -/
theorem lst_fst (hL : Lst (V, c) s e) (A : Af V) (hΘ : Measurable Θ) :
    rawFst (wr Θ) e.out = ∫⁻ z, av s c V Θ z ∂ar V ∧ Measurable (av s c V Θ) ∧ ∀ i : Occ e.out, Af (ob e.out i) := by
  have cf : ∀ i : Occ e.out, Conf (localCoord (e.piece i).F) hWin hWin := fun i => (S13O.piece_fin (c := fun _ => c) (hL.piece i i.2)).1
  have hF : ∀ i : Occ e.out, Fs c s (e.piece i) ↔ ¬∃ m, (e.out m).isSome ∧ lab e.out m < lab e.out i := by
    intro i
    constructor
    · rintro h ⟨m, hm, hl⟩; exact h _ (hL.piece m hm) ((hL.ord m i hm i.2).1 hl)
    · intro h q hq hlt
      obtain ⟨j, hj⟩ := fam_index hL hq
      refine h ⟨j, j.2, (hL.ord j i j.2 i.2).2 ?_⟩
      rwa [(MoT.S15B2.on_same hL.good (hL.piece j j.2) hq hj).1]
  refine and_assoc.1 ⟨?_, fun i => by rw [fam_fld hL i]; exact A.chart (cf i)⟩
  unfold rawFst
  rw [tsum_occ e.out fun n hn => by rw [len_none hn, ite_self]]
  by_cases hex : ∃ i : Occ e.out, Fs c s (e.piece i)
  · obtain ⟨i, hi⟩ := hex
    have hp := hL.piece i i.2
    set f := localCoord (e.piece i).F with hf
    have hinj : P87.Inj H H f (src f) := P87.source_inj (cf i)
    have hdom : ∀ z, pt z ∈ (e.piece i).U ↔ z ∈ f '' H := fun z => by
      have := S13P1.image_dom hp
      change f '' H = _ at this
      rw [this]; rfl
    have hav : ∀ z, av s c V Θ z = (f '' H).indicator (fun z => Θ (dp ‖src f z‖ (chg 2 hWin f V))) z := fun z => by
      by_cases hz : z ∈ f '' H
      · rw [indicator_of_mem hz]
        obtain ⟨w, hw, rfl⟩ := hz
        rw [av_of hL.good hp hi hw, hinj.left w hw, dp_eq (norm_pos_of hw)]
      · rw [indicator_of_notMem hz]
        refine av_zero fun q hq hfq hzq => hz ((hdom z).1 ?_)
        have : q.U = (e.piece i).U := by
          by_contra hne
          rcases on_apart hL.good hq hp hne with h1 | h1
          · exact hi q hq ((MoT.S15B2.on_runs hq _).2.1.trans_le h1)
          · exact hfq _ hp ((MoT.S15B2.on_runs hp _).2.1.trans_le h1)
        rw [← this]; exact hzq
    have mS : MeasurableSet (f '' H) := hinj.openI.measurableSet
    refine ⟨?_, by rw [show av s c V Θ = _ from funext hav]; exact ind_cont mS hinj.contI (measurable_wrF hΘ (chg 2 hWin f V))⟩
    rw [tsum_eq_single i fun j hj => ?_, ite_eq_right ((hF i).1 hi), len_occ, fam_fld hL i, A.wr_chart (cf i) hΘ, lintegral_congr hav, lintegral_indicator mS]
    · refine setLIntegral_congr_fun mS ?_
      rintro _ ⟨w, hw, rfl⟩
      show Θ (dl _ _) = Θ (dp _ _)
      rw [hinj.left w hw, dp_eq (norm_pos_of hw)]
    · rcases fam_ne hL hj with h | h
      · exact absurd ⟨j, j.2, h⟩ ((hF i).1 hi)
      · exact ite_eq_left ⟨i, i.2, h⟩
  · have hav : ∀ z, av s c V Θ z = 0 := fun z => av_zero fun q hq hfq _ => hex (by
      obtain ⟨j, hj⟩ := fam_index hL hq
      refine ⟨j, fun r hr hlt => hfq r hr ?_⟩
      rwa [← (MoT.S15B2.on_same hL.good (hL.piece j j.2) hq hj).1])
    refine ⟨?_, by rw [show av s c V Θ = fun _ => 0 from funext hav]; exact measurable_const⟩
    simp only [hav, lintegral_zero, ENNReal.tsum_eq_zero]
    intro i
    exact ite_eq_left (by_contra fun h => hex ⟨i, (hF i).2 h⟩)

end CriticalFK.P435
