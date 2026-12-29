import CriticalFK.P291Good
import CriticalFK.P158Law
import CriticalFK.P104Cov
import CriticalFK.P88Main

/-! P470, part 1: the boundary length of the critical disk in ALL charts at once. Almost every disk has two charts (with different
poles) in which the length exists on the whole line; then it exists in every chart, and it is carried by every automorphism. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.P470
open S04 P291
open P88 (moved act autM autI ofMat)
open MoT.S34J1 (lineMob)
open QuantumZipper.CA (realMobius)

/-- The critical length on the whole line, in initial units. -/
abbrev cru (k : HField) : Measure ℝ := S04.boundaryCritical hWin univ k

/-- The length exists on the whole line and has no atoms. -/
def Whole (k : HField) : Prop := CG univ k ∧ ∀ x, cru k {x} = 0

theorem flat {I : Set ℝ} (hI : IsOpen I) : FlatEdge hWin I := MoT.S34J1.flat hI

variable {a b c d : ℝ} {k : HField}

theorem den_open (c d : ℝ) : IsOpen {x : ℝ | c * x + d ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const

theorem moved_mat (hdet : a * d - b * c = 1) (k : HField) :
    moved 2 (ofMat hdet) k = chg 2 hWin (realMobius a b c d) k :=
  S03S2.chg_congr' 2 (P88.act_ofMat hdet) k

theorem det_pos (hdet : a * d - b * c = 1) : 0 < a * d - b * c := by rw [hdet]; exact one_pos

/-- One chart sees the line without one point. -/
theorem cg_part (H : CG univ k) (hdet : a * d - b * c = 1) : CG {x : ℝ | c * x + d ≠ 0} (moved 2 (ofMat hdet) k) ∧
    ∀ B ⊆ {x : ℝ | c * x + d ≠ 0}, MeasurableSet B →
      S04.boundaryCritical hWin {x : ℝ | c * x + d ≠ 0} (moved 2 (ofMat hdet) k) B = cru k (lineMob a b c d '' B) := by
  rw [moved_mat hdet]
  exact cg_chart (flat isOpen_univ) H (MoT.S34J1.edgeChart_mob (det_pos hdet))

theorem cru_sub {I : Set ℝ} (hI : IsOpen I) (H : CG univ k) : S04.boundaryCritical hWin I k = (cru k).restrict I := by
  have h := P62.Boundary.limit_restrict (V := hWin) le_rfl (flat hI) (subset_univ I) (H.spec isOpen_univ) H.event
  rw [P62.Boundary.restrict_self] at h
  exact crit_eq hI h

theorem cg_union {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J) (hu : I ∪ J = univ) (h1 : CG I k) (h2 : CG J k) : CG univ k := by
  have hg : ∀ n, Sk03.EdgeGood (sq n) univ k := fun n => MoT.S34J1.edge_union hI hJ hu (h1.good n) (h2.good n)
  refine ⟨hg, ?_⟩
  let K : ℕ → Set ℝ := fun n => if n = 0 then I else J
  have hK : ∀ n, IsOpen (K n) := fun n => by by_cases hn : n = 0 <;> simp only [K, hn, ite_true, ite_false] <;> assumption
  have hC : ∀ n, CG (K n) k := fun n => by by_cases hn : n = 0 <;> simp only [K, hn, ite_true, ite_false] <;> assumption
  exact ⟨_, P62.Boundary.glue_limits (W := fun _ => hWin) (J := K) isOpen_univ (fun _ => le_rfl) (fun n => flat (hK n))
    (fun x _ => by
      rcases (hu ▸ mem_univ x : x ∈ I ∪ J) with hx | hx
      exacts [mem_iUnion.2 ⟨0, by simpa [K] using hx⟩, mem_iUnion.2 ⟨1, by simpa [K] using hx⟩])
    (fun n => (sq_mem n).2) (fun n => ⟨(hg n).lim, (hg n).bands⟩)
    (fun i n => by rw [P62.Boundary.restrict_self]; exact (hC i).event n)
    (fun i => by rw [P62.Boundary.restrict_self]; exact (hC i).spec (hK i))⟩

/-- **Two good charts with different poles.** -/
def Rim (k : HField) : Prop := ∃ g h : DiskAut, autMap g 1 ≠ autMap h 1 ∧ Whole (moved 2 g k) ∧ Whole (moved 2 h k)

/-- The pole of a chart. -/
theorem pole_of (hdet : a * d - b * c = 1) {g : DiskAut} (hg : autI g = ofMat hdet) {x : ℝ} (hx : c * x + d = 0) :
    S04.cayley x = autMap g 1 := by
  have h := P88.ofMat_real hdet x
  have h0 := P88.real_ne (P88.not_both hdet x)
  have h1 : autMap (ofMat hdet) (S04.cayley x) = 1 := mul_right_cancel₀ h0 (h.trans (by rw [hx]; simp))
  rw [← hg] at h1
  rw [← h1, P88.autMap_autI g (P91.cayley_mem x).le]

theorem image_single (hdet : a * d - b * c = 1) (H : Whole k) {x : ℝ} (hx : c * x + d ≠ 0) (hI : CG univ (moved 2 (ofMat hdet) k)) :
    cru (moved 2 (ofMat hdet) k) {x} = 0 := by
  have h := (cg_part H.1 hdet).2 {x} (singleton_subset_iff.2 hx) (measurableSet_singleton x)
  rw [cru_sub (den_open c d) hI, Measure.restrict_apply (measurableSet_singleton x),
    inter_eq_left.2 (singleton_subset_iff.2 hx), image_singleton] at h
  rw [h]; exact H.2 _

theorem Rim.whole (H : Rim k) : Whole k := by
  obtain ⟨g, h, hne, hg, hh⟩ := H
  obtain ⟨a, b, c, d, hdet, e⟩ := P88.exists_mat (autI g)
  obtain ⟨a', b', c', d', hdet', e'⟩ := P88.exists_mat (autI h)
  have k1 : moved 2 (ofMat hdet) (moved 2 g k) = k := by rw [← e]; exact P104.moved_one k g
  have k2 : moved 2 (ofMat hdet') (moved 2 h k) = k := by rw [← e']; exact P104.moved_one k h
  have hu : ∀ x : ℝ, c * x + d ≠ 0 ∨ c' * x + d' ≠ 0 := fun x => by
    by_contra hx
    push Not at hx
    exact hne ((pole_of hdet e hx.1).symm.trans (pole_of hdet' e' hx.2))
  have c1 := (cg_part hg.1 hdet).1
  have c2 := (cg_part hh.1 hdet').1
  rw [k1] at c1; rw [k2] at c2
  have hW : CG univ k := cg_union (den_open c d) (den_open c' d') (eq_univ_of_forall hu) c1 c2
  refine ⟨hW, fun x => ?_⟩
  rcases hu x with hx | hx
  · have := image_single hdet hg hx (by rw [k1]; exact hW); rwa [k1] at this
  · have := image_single hdet' hh hx (by rw [k2]; exact hW); rwa [k2] at this

theorem Rim.moved (H : Rim k) (f : DiskAut) : Rim (moved 2 f k) := by
  obtain ⟨g, h, hne, hg, hh⟩ := H
  refine ⟨autM (autI f) g, autM (autI f) h, fun e => hne ?_, ?_, ?_⟩
  · rw [P88.autM_map _ _ (by simp), P88.autM_map _ _ (by simp)] at e
    have := congrArg (autMap f) e
    rwa [P88.autMap_autI f (P88.autMap_le g (by simp)), P88.autMap_autI f (P88.autMap_le h (by simp))] at this
  · rw [P88.moved_moved, P88.autM_cancel]; exact hg
  · rw [P88.moved_moved, P88.autM_cancel]; exact hh

/-- **The length on the line in a new chart.** -/
theorem Rim.line (H : Rim k) (hdet : a * d - b * c = 1) : cru (P88.moved 2 (ofMat hdet) k) = (cru k).map (lineMob d (-b) (-c) a) := by
  have hW := H.whole
  have hW' := (H.moved (ofMat hdet)).whole
  have null : ∀ {m : Measure ℝ} (_ : ∀ x, m {x} = 0) {p q : ℝ} (_ : p ≠ 0 ∨ q ≠ 0), m {x | p * x + q = 0} = 0 := fun {m} hm {p q} h0 => by
    haveI : NullSingletonClass m := ⟨hm⟩
    refine Set.Subsingleton.measure_zero (fun x hx y hy => ?_) m
    have hx' : p * x + q = 0 := hx
    have hy' : p * y + q = 0 := hy
    have hp : p ≠ 0 := fun hp => by
      rw [hp] at hx'; exact h0.elim (fun h => h hp) fun h => h (by linarith)
    exact mul_left_cancel₀ hp (by linarith)
  refine Measure.ext fun B hB => ?_
  rw [Measure.map_apply (MoT.S34J1.lineMob_meas _ _ _ _) hB]
  have h1 : cru (P88.moved 2 (ofMat hdet) k) B = cru (P88.moved 2 (ofMat hdet) k) (B ∩ {x | c * x + d ≠ 0}) := by
    refine measure_congr ?_
    have : ∀ᵐ x ∂cru (P88.moved 2 (ofMat hdet) k), c * x + d ≠ 0 := by
      rw [ae_iff]; simpa using null hW'.2 (p := c) (q := d) (by
        by_contra h; push Not at h; rw [h.1, h.2] at hdet; simp at hdet)
    filter_upwards [this] with x hx
    exact propext ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩
  have h2 : cru k (lineMob d (-b) (-c) a ⁻¹' B) = cru k (lineMob d (-b) (-c) a ⁻¹' B ∩ {y | -c * y + a ≠ 0}) := by
    refine measure_congr ?_
    have : ∀ᵐ x ∂cru k, -c * x + a ≠ 0 := by
      rw [ae_iff]; simpa using null hW.2 (p := -c) (q := a) (by
        by_contra h; push Not at h; rw [h.2, neg_eq_zero.1 h.1] at hdet; simp at hdet)
    filter_upwards [this] with x hx
    exact propext ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩
  have h3 := (cg_part hW.1 hdet).2 (B ∩ {x | c * x + d ≠ 0}) inter_subset_right (hB.inter (den_open c d).measurableSet)
  rw [cru_sub (den_open c d) hW'.1, Measure.restrict_apply (hB.inter (den_open c d).measurableSet), inter_assoc, inter_self,
    MoT.S34J1.image_mob (det_pos hdet)] at h3
  rw [h1, h2]; exact h3

/-! ### The length on the circle -/

/-- The unit of length. -/
def cL : ℝ≥0∞ := ENNReal.ofReal (boundaryScale 2)

theorem len_circle (H : Whole k) : P104.LM 2 k = cL • (cru k).map fun x : ℝ => S04.cayley x := by
  have e0 : halfLength 2 k = cL • (cru k).restrict {0}ᶜ := by
    unfold halfLength boundaryInitial
    rw [ite_eq_left rfl, cru_sub isOpen_compl_singleton H.1]; rfl
  have e1 : (cru k).restrict {0}ᶜ = cru k := Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; simpa using H.2 0)
  unfold P104.LM
  rw [e0, e1, Measure.map_smul _ P91.measurable_bd.aemeasurable]
  congr 1
  refine Measure.map_congr ?_
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun x hx => ?_) (H.2 0)
  by_contra hx0
  exact hx (P91.bd_ne hx0)

/-- **The length is carried by every automorphism.** -/
theorem Rim.cov (H : Rim k) (g : DiskAut) : (P104.LM 2 (P88.moved 2 g k)).map (autMap g) = P104.LM 2 k := by
  obtain ⟨a, b, c, d, hdet, rfl⟩ := P88.exists_mat g
  have hm := P88.measurable_autMap (ofMat hdet)
  have ml : Measurable (lineMob d (-b) (-c) a) := MoT.S34J1.lineMob_meas _ _ _ _
  rw [len_circle (H.moved _).whole, len_circle H.whole, Measure.map_smul _ hm.aemeasurable, H.line hdet,
    Measure.map_map P104.meas_cay ml, Measure.map_map hm (P104.meas_cay.comp ml)]
  congr 1
  refine Measure.map_congr ?_
  have h0 : cru k {x : ℝ | -c * x + a = 0} = 0 := by
    haveI : NullSingletonClass (cru k) := ⟨H.whole.2⟩
    refine Set.Subsingleton.measure_zero (fun x hx y hy => ?_) _
    have hx' : -c * x + a = 0 := hx
    have hy' : -c * y + a = 0 := hy
    have hc : c ≠ 0 := fun hc => by rw [hc] at hx' hdet; have : a = 0 := by linarith
                                    rw [this] at hdet; simp at hdet
    exact mul_left_cancel₀ (neg_ne_zero.2 hc) (by linarith)
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun x hx => ?_) h0
  by_contra hx0
  refine hx ?_
  obtain ⟨h2, h3⟩ := MoT.S34J1.inv_den (p := d) (q := -b) (r := -c) (s := a) (by linarith) hx0
  rw [neg_neg] at h2; rw [neg_neg, neg_neg] at h3
  show autMap (ofMat hdet) (S04.cayley (lineMob d (-b) (-c) a x)) = S04.cayley x
  rw [P88.ofMat_edge hdet h2]
  exact congrArg (fun t : ℝ => S04.cayley (t : ℂ)) h3

/-! ### Almost every disk -/

/-- The half turn. -/
def halfTurn : DiskAut := ⟨(0, -1), by simp⟩
theorem halfTurn_one : autMap halfTurn 1 = -1 := by simp [halfTurn, autMap]

theorem whole_ae {s : ℝ} (hs : 0 < s) : ∀ᵐ p ∂automorphismLaw.prod (diskHalfLaw 2 s), Whole (P88.moved 2 p.1 p.2) := by
  have hP : IsProbabilityMeasure (diskHalfLaw 2 s) := P88.half_prob (Or.inr rfl) s
  obtain ⟨m1, m2, -⟩ := P158.l44 s hs
  have hk := P88.half_good (Or.inr rfl) hs (m2.mono fun d hd => hd.1)
  have hE : LocGFFEdge hWin univ (P88.movedLaw 2 s) := P88.moved_edge hs m1 hk univ
  have hP' : IsProbabilityMeasure (P88.movedLaw 2 s) := P88.moved_prob
  have h1 : ∀ᵐ k ∂P88.movedLaw 2 s, Whole k := by
    filter_upwards [cg_ae (flat isOpen_univ) hE, (P149.local_chaos.1 hWin univ (flat isOpen_univ)).2 _ hP' hE] with k h2 h3
    exact ⟨h2, h3.1⟩
  exact ae_of_ae_map (P88.measurable_moved 2).aemeasurable h1

theorem rim_ae {s : ℝ} (hs : 0 < s) : ∀ᵐ k ∂diskHalfLaw 2 s, Rim k := by
  have hP : IsProbabilityMeasure (diskHalfLaw 2 s) := P88.half_prob (Or.inr rfl) s
  have h1 := whole_ae hs
  rw [← Measure.prod_swap] at h1
  have h2 := Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_swap.aemeasurable h1)
  filter_upwards [h2] with k hk
  have hk : ∀ᵐ g ∂automorphismLaw, Whole (P88.moved 2 g k) := hk
  obtain ⟨g, g1, g2⟩ := (hk.and ((P88.qmp_right halfTurn).ae hk)).exists
  refine ⟨g, autM g halfTurn, fun e => ?_, g1, g2⟩
  rw [P88.autM_map _ _ (by simp), halfTurn_one] at e
  have := congrArg (autMap (autI g)) e
  rw [P88.autI_autMap g (by simp), P88.autI_autMap g (by simp)] at this
  norm_num at this

end CriticalFK.P470
