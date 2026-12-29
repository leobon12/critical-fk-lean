import CriticalFK.P435RhsLim
import CriticalFK.P435Read
import CriticalFK.P284Factor

/-! P435, second cut, part 31: the readings determine the pair of chains; both families are good. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open MoT.S05M5 (Occ ob occMap ob_map lab_map len_occ sameChain_of_iso)
open MoT.POIA (nexp nexp_le_one measurable_nexp)
open MoT.S15B2 (On)
open CriticalFK.P291 (Lst)
open IGBlueprint.Lib.N5_3Fin (Good)
open CriticalFK.P434 (LineOk)
open CriticalFK.S41 (len bank D2 D3 beadBy chainBy chainLen lineTouching diskBy)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P435

/-- A chain with one good bead. -/
def Lone (x : Chain (Bead 2)) : Prop := ∃ (r : RawChain HField) (i : Occ r), (∀ j : Occ r, j = i) ∧ Af (ob r i) ∧ plainBeads 2 r = x
/-- A good chain on the right. -/
def Str (x : Chain (Bead 2)) : Prop := ∃ r : RawChain HField, Chn .right r ∧ plainBeads 2 r = x

theorem aa_lone (Θ : Tst) {r : RawChain HField} {i : Occ r} (h : ∀ j : Occ r, j = i) (A : Af (ob r i)) : aa Θ (plainBeads 2 r) = wr Θ.1 (ob r i) := by
  rw [aa_plain Θ fun j => by rw [h j]; exact A]
  unfold rawFst
  rw [tsum_occ r fun n hn => by rw [len_none hn, ite_self], tsum_eq_single i fun j hj => absurd (h j) hj, ite_eq_right, len_occ]
  rintro ⟨m, hm, hl⟩
  have e : (⟨m, hm⟩ : Occ r) = i := h _
  rw [← e] at hl
  exact lt_irrefl _ hl

theorem wr_sm_lim {g : HField} (A : Af g) (l : List Cj) : Tendsto (fun m => wr (sm m (tl l)) g) atTop (𝓝 (Nr * wr (tl l) g)) := by
  have e : Nr * wr (tl l) g = ∫⁻ w, Nr * tl l (dp ‖w‖ g) ∂ar g := (lintegral_const_mul _ (measurable_wrF (measurable_tl l) g)).symm
  rw [e]
  refine tendsto_lintegral_of_dominated_convergence (fun _ => 1) (fun m => measurable_wrF (ct_sm m (ct_tl l)).meas g)
    (fun m => ae_of_all _ fun w => (ct_sm m (ct_tl l)).le _) ?_ (ae_of_all _ fun w => sm_lim (ct_tl l) _)
  rw [lintegral_const, one_mul, ar_eq A]; exact A.fin.ne

/-- **The left chain is determined.** -/
theorem lone_ext {x x' : Chain (Bead 2)} (H : Lone x) (H' : Lone x') (h : ∀ q, aa (smt q) x = aa (smt q) x') : x = x' := by
  obtain ⟨r, i, h1, A, rfl⟩ := H
  obtain ⟨r', i', h1', A', rfl⟩ := H'
  have e : ∀ l, wr (tl l) (ob r i) = wr (tl l) (ob r' i') := fun l => by
    have k : ∀ m, wr (sm m (tl l)) (ob r i) = wr (sm m (tl l)) (ob r' i') := fun m => by
      have := h (m, l); rwa [aa_lone _ h1 A, aa_lone _ h1' A'] at this
    have k1 := wr_sm_lim A l
    rw [funext k] at k1
    have k2 := tendsto_nhds_unique k1 (wr_sm_lim A' l)
    exact (ENNReal.mul_right_inj Nr_pos Nr_ne).1 k2
  have hb := bead_ext A A' A.at_ne e
  have hu : ∀ j : Occ (r.map (Bead.of 2)), j = occMap (Bead.of 2) r i := fun j => by
    obtain ⟨j, rfl⟩ := (occMap (Bead.of 2) r).surjective j; rw [h1 j]
  have hu' : ∀ j : Occ (r'.map (Bead.of 2)), j = occMap (Bead.of 2) r' i' := fun j => by
    obtain ⟨j, rfl⟩ := (occMap (Bead.of 2) r').surjective j; rw [h1' j]
  refine Quotient.sound (sameChain_of_iso ⟨fun _ => occMap (Bead.of 2) r' i', fun _ => occMap (Bead.of 2) r i, fun j => (hu j).symm, fun j => (hu' j).symm⟩
    (fun j => ?_) fun j k => ?_)
  · rw [hu j, ob_map]; exact hb.trans (ob_map _ _ _).symm
  · rw [hu j, hu k]; exact iff_of_false (lt_irrefl _) (lt_irrefl _)

/-- **The right chain is determined.** -/
theorem str_ext {x x' : Chain (Bead 2)} (H : Str x) (H' : Str x') (h : ∀ q : ℕ × List Cj, bb .right (q.1, ⟨tl q.2, ct_tl q.2⟩) x = bb .right (q.1, ⟨tl q.2, ct_tl q.2⟩) x') :
    x = x' := by
  obtain ⟨r, C, rfl⟩ := H
  obtain ⟨r', C', rfl⟩ := H'
  refine chain_ext C C' fun k l => ?_
  have := h (k, l)
  rwa [bb_plain _ _ C.ray, bb_plain _ _ C'.ray] at this

/-! ## Bounds of the readings -/

theorem aa_bd (Θ : Tst) {x : Chain (Bead 2)} (H : Lone x) : aa Θ x ≤ aa one x ∧ aa one x ≠ 0 ∧ aa one x ≠ ⊤ := by
  obtain ⟨r, i, h1, A, rfl⟩ := H
  rw [aa_lone _ h1 A, aa_lone _ h1 A, wr_one]
  refine ⟨wr_le Θ.2.le _, A.at_ne, ?_⟩
  unfold at'; rw [ar_eq A]; exact A.fin.ne

theorem bt_le (s : Side) (k : ℕ) {Θ : HField → ℝ≥0∞} (h : ∀ g, Θ g ≤ 1) (g : HField) : bt s k Θ g ≤ et s g := by
  unfold bt et
  calc _ ≤ ∫⁻ _, 1 ∂el s g := lintegral_mono fun y => mul_le_one' (nexp_le_one _) (h _)
    _ = _ := by rw [lintegral_const, one_mul]

theorem bb_bd (q : ℕ × Tst) {x : Chain (Bead 2)} (H : Str x) : bb .right q x ≤ bb .right (0, one) x ∧ bb .right (0, one) x ≠ ⊤ := by
  obtain ⟨r, C, rfl⟩ := H
  rw [bb_total .right C.ray, bb_plain _ q C.ray]
  refine ⟨ENNReal.tsum_le_tsum fun n => (mul_le_of_le_one_left' (nexp_le_one _)).trans ?_, C.tot.ne⟩
  by_cases hn : (r n).isSome
  · rw [len_occ (bt .right q.1 q.2.1) r ⟨n, hn⟩, len_occ (et .right) r ⟨n, hn⟩]; exact bt_le _ _ q.2.2.le _
  · rw [len_none hn, len_none hn]

/-! ## The families are good -/

/-- What is known of almost every pair. -/
structure Pr (x : Chain (Bead 2) × Chain (Bead 2)) : Prop where
  lone : Lone x.1
  str : Str x.2
  l0 : bb .left (0, one) x.1 ≠ 0
  l1 : bb .left (0, one) x.1 ≠ ⊤
  r0 : bb .right (0, one) x.2 ≠ 0

/-- The curve misses the marks on the bank. -/
def Mis (s : Side) (p : HField × Curve) : Prop := ∀ᵐ x ∂el s p.1, s.sign * x ∉ p.2.realTrace

theorem ae_mis (s : Side) : ∀ᵐ p ∂D3.prod (lineTouching .right), Mis s p := by
  have prl : IsProbabilityMeasure (lineTouching .right) := prob_line .right
  have m : MeasurableSet {q : (HField × Curve) × ℝ | s.sign * q.2 ∈ q.1.2.realTrace} :=
    (((measurable_const_mul s.sign).comp measurable_snd).prodMk measurable_fst.snd) S12N.meas_real
  have m1 : ∀ c : Curve, MeasurableSet {x : ℝ | s.sign * x ∈ c.realTrace} := fun c =>
    ((measurable_const_mul s.sign).prodMk measurable_const) S12N.meas_real
  have h := measurable_lint (T := HField × Curve) (κ := fun q => el s q.1) ((measurable_el s).comp measurable_fst) (fun _ => inferInstance)
    (f := {q : (HField × Curve) × ℝ | s.sign * q.2 ∈ q.1.2.realTrace}.indicator 1) (measurable_one.indicator m)
  have e : {p : HField × Curve | Mis s p} = (fun q : HField × Curve => ∫⁻ x, {q : (HField × Curve) × ℝ | s.sign * q.2 ∈ q.1.2.realTrace}.indicator 1 (q, x) ∂el s q.1) ⁻¹' {0} := by
    ext p
    show (∀ᵐ x ∂el s p.1, s.sign * x ∉ p.2.realTrace) ↔ ∫⁻ x, _ ∂_ = 0
    rw [show (∫⁻ x, {q : (HField × Curve) × ℝ | s.sign * q.2 ∈ q.1.2.realTrace}.indicator 1 (p, x) ∂el s p.1) = el s p.1 {x : ℝ | s.sign * x ∈ p.2.realTrace} from
      (lintegral_congr fun x => rfl).trans (lintegral_indicator_one (m1 p.2)), ae_iff]
    simp only [not_not]
  have hS : MeasurableSet {p : HField × Curve | Mis s p} := by rw [e]; exact h (measurableSet_singleton _)
  refine (Measure.ae_prod_mem_iff_ae_ae_mem hS).2 (ae_of_all _ fun k => ?_)
  exact miss_real (ν := lineTouching .right) (P291.line_miss (l := 0) (r := -1) (by norm_num) (by norm_num)).2 s (el s k) (el_pos _ _)

/-- On the side which the line does not touch there is one piece. -/
theorem one_piece {c : Curve} (h : LineOk c) {k : HField} {E : CutData} (hE : Lst (k, c) .left E) : ∃ i : Occ E.out, ∀ j : Occ E.out, j = i := by
  have hav : avoid 4 = 0 := P289.avoid4
  obtain ⟨-, ⟨A₁, ⟨q₁, hq₁, hs₁, -⟩, hA⟩, -⟩ := h.geom.one .left (by rw [hav]; exact le_refl (0 : ℝ))
  obtain ⟨p, hp, -, -⟩ := S13C1.pocket_piece_times h.good hq₁
  rw [hs₁] at hp
  obtain ⟨i, -⟩ := fam_index hE (show On c .left p from hp)
  have k : ∀ j : Occ E.out, (E.piece j).U = pt '' A₁ := fun j => by
    obtain ⟨q, h1, h2, h3, -⟩ := P289.pocket_of_piece h.good (hE.piece j j.2)
    rw [← h3, ← hA _ ⟨q, h1, h2, rfl⟩]; rfl
  exact ⟨i, fun j => fam_dom hE ((k j).trans (k i).symm)⟩

/-- Pairs of the cut. -/
theorem pr_cut : ∀ᵐ p ∂D3.prod (lineTouching .right), Good p.2 ∧ Pr (S41.Cut.sides 2 p) := by
  have prl : IsProbabilityMeasure (lineTouching .right) := prob_line .right
  have s3 := sig3
  obtain ⟨G, -, -, g3, g4⟩ := exists_bd
  have h1 : ∀ᵐ p ∂D3.prod (lineTouching .right), LineOk p.2 := (Measure.quasiMeasurePreserving_snd (μ := D3)).ae P434.ae_lineOk
  have h2 : ∀ᵐ p ∂D3.prod (lineTouching .right), Bd p.1 := (Measure.quasiMeasurePreserving_fst (μ := D3) (ν := lineTouching .right)).ae (g3.mono g4)
  filter_upwards [h1, h2, ae_mis .left, ae_mis .right] with p b1 B b2 b3
  obtain ⟨k, c⟩ := p
  have b1 : LineOk c := b1
  have B : Bd k := B
  obtain ⟨d, hd⟩ := P289.exists_isCut b1.good 2 k
  have hL : Lst (k, c) .left (d .left) := P291.lst b1.good b1.geom.null (hd .left)
  have hR : Lst (k, c) .right (d .right) := P291.lst b1.good b1.geom.null (hd .right)
  obtain ⟨c1, c2, -⟩ := lst_run hL (B.ry .left) b2
  obtain ⟨c3, c4, -⟩ := lst_run hR (B.ry .right) b3
  obtain ⟨i, hi⟩ := one_piece b1 hL
  have e1 : (S41.Cut.sides 2 (k, c)).1 = plainBeads 2 (d .left).out := P291.side_eq (p := (k, c)) b1.good hd .left
  have e2 : (S41.Cut.sides 2 (k, c)).2 = plainBeads 2 (d .right).out := P291.side_eq (p := (k, c)) b1.good hd .right
  refine ⟨b1.good, ⟨_, i, hi, (lst_fst hL B.area one.2.meas).2.2 i, e1.symm⟩, ⟨_, c3, e2.symm⟩, ?_, ?_, ?_⟩
  · rw [e1, bb_total .left c1.ray, c2, B.et]; exact (B.pos _).ne'
  · rw [e1, bb_total .left c1.ray, c2, B.et]; exact (B.fin _).ne
  · rw [e2, bb_total .right c3.ray, c4, B.et]; exact (B.pos _).ne'

end CriticalFK.P435
