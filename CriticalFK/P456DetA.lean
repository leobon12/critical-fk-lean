import CriticalFK.P456Nest

/-! # P456. The path along one bead, and the sums over the beads before one bead -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P456
open P143 (shift back leftNeBot back_leftLim back_sub)
open S42 (Nest LChain onLine)
open MoT (lab)

variable {d g s u r : ℝ≥0} {x x0 : SP} {e y : E} {b : Bool} {B : ℝ} {k : ℕ}

/-! ## The inside of one excursion -/

lemma tsub1 (hd : g ≤ d) (hu : u ≤ d - g) : d - (d - g - u) = g + u := by
  rw [tsub_tsub]
  exact tsub_tsub_cancel_of_le ((add_le_add_right hu g).trans_eq (add_tsub_cancel_of_le hd))
lemma tsub2 {T : ℝ≥0} (hd : d ≤ T) : T - (T - d + u) = d - u := by
  rw [← tsub_tsub, tsub_tsub_cancel_of_le hd]

lemma GE.exc_eq (h : GE y) (hd : d ∈ D y.2) :
    (exc d y.2).2 = (((back d y.2).val 0 - mn d (back d y.2), ((d - gm d y.2 : ℝ≥0) : ℝ)), cut (d - gm d y.2) (mn d (back d y.2)) (back d y.2)) :=
  (h.at hd).back_at.pre_eq

lemma GE.exc_mn (h : GE y) (hd : d ∈ D y.2) : mn d (back d y.2) = mn d y.2 - y.2.val d := ((h.at hd).back (h.at hd).back_at).2

lemma GE.exc_a (h : GE y) (hd : d ∈ D y.2) : (exc d y.2).2.1.1 = Function.leftLim y.2.val d - mn d y.2 := by
  rw [h.exc_eq hd]
  change (back d y.2).val 0 - mn d (back d y.2) = _
  rw [h.exc_mn hd, back_lt hd.1, tsub_zero]; ring

lemma GE.exc_Tn (h : GE y) (hd : d ∈ D y.2) : (exc d y.2).2.1.2.toNNReal = d - gm d y.2 := by
  rw [h.exc_eq hd]; exact Real.toNNReal_coe

lemma GE.exc_val (h : GE y) (hd : d ∈ D y.2) (hu : u < d - gm d y.2) :
    (exc d y.2).2.2.val u = Function.leftLim y.2.val (d - u) - mn d y.2 := by
  rw [h.exc_eq hd]
  change (cut _ _ _).val u = _
  rw [cut_ag _ _ _ u hu, back_lt (hu.trans_le tsub_le_self), h.exc_mn hd]; ring

lemma GE.exc_left (h : GE y) (hd : d ∈ D y.2) (h0 : 0 < u) (hu : u ≤ d - gm d y.2) :
    Function.leftLim (exc d y.2).2.2.val u = y.2.val (d - u) - mn d y.2 := by
  rw [h.exc_eq hd]
  change Function.leftLim (cut _ _ _).val u = _
  rw [(cut_ag _ _ _).left h0 hu, back_leftLim h0 (hu.trans tsub_le_self), h.exc_mn hd]; ring

/-! ## The path along a bead -/

/-- The path `x0` after the time `s` is `B` plus the inside `y`, read forwards or backwards. -/
structure Inv (x0 : SP) (b : Bool) (y : E) (s : ℝ≥0) (B : ℝ) : Prop where
  val : ∀ u < y.1.2.toNNReal, x0.val (s + u) = B + if b then Function.leftLim y.2.val (y.1.2.toNNReal - u) else y.2.val u
  left : ∀ u, 0 < u → u ≤ y.1.2.toNNReal → Function.leftLim x0.val (s + u) = B + if b then y.2.val (y.1.2.toNNReal - u) else Function.leftLim y.2.val u

lemma Inv.root (x0 : SP) (p : ℝ × ℝ) : Inv x0 false (p, x0) 0 0 := by
  constructor <;> intros <;> simp

/-- Time from the start of a piece to the start of one of its beads. -/
def ofs (b : Bool) (y : E) (d : ℝ≥0) : ℝ≥0 := if b then y.1.2.toNNReal - d else gm d y.2

lemma GE.D_lt' (h : GE y) (hd : d ∈ D y.2) : d < y.1.2.toNNReal := Real.lt_toNNReal_iff_coe_lt.2 (h.D_lt hd)

lemma ofs_coe (h : GE y) (hd : d ∈ D y.2) (b : Bool) : ((ofs b y d : ℝ≥0) : ℝ) = (rb b y.1.2 (bd y.2 d)).1 := by
  cases b
  · rfl
  · change ((y.1.2.toNNReal - d : ℝ≥0) : ℝ) = y.1.2 - (gm d y.2 : ℝ) - (exc d y.2).2.1.2
    rw [NNReal.coe_sub (h.D_lt' hd).le, Real.coe_toNNReal _ h.pT.le, h.exc_T hd]; ring

lemma Inv.child (h : Inv x0 b y s B) (hy : GE y) (hd : d ∈ D y.2) : Inv x0 (!b) (exc d y.2).2 (s + ofs b y d) (B + mn d y.2) := by
  have hA := hy.at hd
  have hT := hy.D_lt' hd
  have hg := hA.lt.le
  have ht : ∀ {u}, u ≤ d - gm d y.2 → gm d y.2 + u ≤ d := fun hu => (add_le_add_right hu _).trans_eq (add_tsub_cancel_of_le hg)
  cases b
  · constructor
    · intro u hu
      rw [hy.exc_Tn hd] at hu ⊢
      have h1 := ht hu.le
      have e1 : d - gm d y.2 - u ≤ d - gm d y.2 := tsub_le_self
      have h2 := h.val (gm d y.2 + u) (h1.trans_lt hT)
      simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false, ofs] at h2 ⊢
      rw [hy.exc_left hd (tsub_pos_of_lt hu) e1, tsub1 hg hu.le, add_assoc, h2]; ring
    · intro u h0 hu
      rw [hy.exc_Tn hd] at hu ⊢
      have h1 := ht hu
      have h2 := h.left (gm d y.2 + u) (h0.trans_le le_add_self) (h1.trans hT.le)
      simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false, ofs] at h2 ⊢
      rw [hy.exc_val hd (tsub_lt_self (h0.trans_le hu) h0), tsub1 hg hu, add_assoc, h2]; ring
  · constructor
    · intro u hu
      rw [hy.exc_Tn hd] at hu
      have h3 : u < d := hu.trans_le tsub_le_self
      have h4 : y.1.2.toNNReal - d + u < y.1.2.toNNReal := (add_lt_add_right h3 _).trans_eq (tsub_add_cancel_of_le hT.le)
      have h2 := h.val _ h4
      simp only [Bool.not_true, if_true, Bool.false_eq_true, if_false, ofs] at h2 ⊢
      rw [hy.exc_val hd hu, add_assoc, h2, tsub2 hT.le]; ring
    · intro u h0 hu
      rw [hy.exc_Tn hd] at hu
      have h3 : u ≤ d := hu.trans tsub_le_self
      have h4 : y.1.2.toNNReal - d + u ≤ y.1.2.toNNReal := (add_le_add_right h3 _).trans_eq (tsub_add_cancel_of_le hT.le)
      have h2 := h.left _ (h0.trans_le le_add_self) h4
      simp only [Bool.not_true, if_true, Bool.false_eq_true, if_false, ofs] at h2 ⊢
      rw [hy.exc_left hd h0 hu, add_assoc, h2, tsub2 hT.le]; ring

/-- Along a bead the path stays above the base. -/
lemma Inv.above (h : Inv x0 b y s B) (hy : GE y) (hu : u < y.1.2.toNNReal) : B ≤ x0.val (s + u) := by
  rw [h.val u hu]
  refine le_add_of_nonneg_right ?_
  split_ifs
  · have := leftNeBot (tsub_pos_of_lt hu)
    exact ge_of_tendsto' (y.2.2.tendsto_nhdsLT_leftLim _) fun r => hy.nonneg r
  · exact hy.nonneg u

/-- Values at the ends of an excursion: forwards. -/
lemma Inv.ends_f (h : Inv x0 false y s B) (hy : GE y) (hd : d ∈ D y.2) : x0.val (s + gm d y.2) = B + mn d y.2 ∧
    Function.leftLim x0.val (s + d) = B + Function.leftLim y.2.val d ∧ x0.val (s + d) = B + y.2.val d := by
  have hA := hy.at hd
  have hT := hy.D_lt' hd
  refine ⟨(h.val _ (hA.lt.trans hT)).trans (congrArg _ hA.val), h.left _ hd.1 hT.le, h.val _ hT⟩

/-- Values at the ends of an excursion: backwards. -/
lemma Inv.ends_b (h : Inv x0 true y s B) (hy : GE y) (hd : d ∈ D y.2) :
    Function.leftLim x0.val (s + (y.1.2.toNNReal - d)) = B + y.2.val d ∧ x0.val (s + (y.1.2.toNNReal - d)) = B + Function.leftLim y.2.val d ∧
    x0.val (s + (y.1.2.toNNReal - gm d y.2)) = B + mn d y.2 := by
  have hA := hy.at hd
  have hT := hy.D_lt' hd
  have hT' := hA.lt.trans hT
  refine ⟨(h.left _ (tsub_pos_of_lt hT) tsub_le_self).trans ?_, (h.val _ (tsub_lt_self (hd.1.trans hT) hd.1)).trans ?_,
    (h.val _ (tsub_lt_self (hd.1.trans hT) hA.pos)).trans ?_⟩
  · rw [ite_eq_left rfl, tsub_tsub_cancel_of_le hT.le]
  · rw [ite_eq_left rfl, tsub_tsub_cancel_of_le hT.le]
  · rw [ite_eq_left rfl, tsub_tsub_cancel_of_le hT'.le, hA.left]

/-! ## Sums over a row -/

/-- Sums over the list of the beads inside `y`. -/
lemma sum_rw (hy : GP y) (b : Bool) (φ : X3 → ℝ≥0∞) : ∑' k, (rw' b y k).elim 0 φ = ∑' d : D y.2, φ (prj (rb b y.1.2 (bd y.2 d))) := by
  have h1 := tsum_can (ok_R0 hy.ge hy.dis) fun z => φ (prj (rb b y.1.2 z))
  have h2 := sum_en hy.ge.ad fun d => φ (prj (rb b y.1.2 (bd y.2 d)))
  refine Eq.trans (tsum_congr fun k => ?_) (h1.trans (Eq.trans (tsum_congr fun n => ?_) h2))
  · unfold rw' dec dec0
    cases can sz (R0 y) k <;> rfl
  · unfold R0
    cases en y.2 n <;> rfl

lemma outer_rw (hy : GP y) (b : Bool) : S42.outer (rw' b y) = ENNReal.ofReal y.1.1 := by
  refine (sum_rw hy b fun p => ENNReal.ofReal p.2.1).trans (Eq.trans (tsum_congr fun d => ?_) hy.ge.sum_l')
  change ENNReal.ofReal (rb b y.1.2 (bd y.2 d)).2.1 = _
  rw [rb_snd]; rfl
lemma trunk_rw (hy : GP y) (b : Bool) : S42.trunk (rw' b y) = ENNReal.ofReal y.1.2 := by
  refine (sum_rw hy b fun p => ENNReal.ofReal p.2.2).trans (Eq.trans (tsum_congr fun d => ?_) hy.ge.sum_t')
  change ENNReal.ofReal (rb b y.1.2 (bd y.2 d)).2.2.1.2 = _
  rw [rb_snd]; rfl

/-- Sums over the beads with a smaller label. -/
lemma sum_before (hy : GP y) (b : Bool) (hk : dec0 y k = some (bd y.2 d)) (f : ℝ × ℝ → ℝ≥0∞) :
    ∑' j, (if lab (rw' b y) j < lab (rw' b y) k then rw' b y j else none).elim 0 (fun p => f p.2) =
      ∑' d' : D y.2, if (rb b y.1.2 (bd y.2 d')).1 < (rb b y.1.2 (bd y.2 d)).1 then f (prj (bd y.2 d')).2 else 0 := by
  have hk' : rw' b y k = some (prj (rb b y.1.2 (bd y.2 d))) := by unfold rw' dec; rw [hk]; rfl
  have hl : lab (rw' b y) k = (rb b y.1.2 (bd y.2 d)).1 := by unfold lab; rw [hk']; rfl
  rw [hl]
  refine Eq.trans (tsum_congr fun j => ?_) ((sum_rw hy b fun p => if p.1 < (rb b y.1.2 (bd y.2 d)).1 then f p.2 else 0).trans (tsum_congr fun d' => ?_))
  · cases hj : rw' b y j with
    | none => split_ifs <;> rfl
    | some p =>
      have : lab (rw' b y) j = p.1 := by unfold lab; rw [hj]; rfl
      rw [this, Option.elim_some]
      split_ifs <;> rfl
  · have e1 : (prj (rb b y.1.2 (bd y.2 d'))).2 = (prj (bd y.2 d')).2 := by
      change ((rb b y.1.2 (bd y.2 d')).2.1, (rb b y.1.2 (bd y.2 d')).2.2.1.2) = _
      rw [rb_snd]; rfl
    rw [e1]; rfl

/-- The beads before `d` are those of one of the two parts. -/
lemma sum_part (hy : GP y) (hd : d ∈ D y.2) (b : Bool) (f : ℝ × ℝ → ℝ≥0∞) :
    ∑' d' : D y.2, (if (rb b y.1.2 (bd y.2 d')).1 < (rb b y.1.2 (bd y.2 d)).1 then f (prj (bd y.2 d')).2 else 0) =
      if b then ∑' u : D (aft d y).2, f (prj (bd (aft d y).2 u)).2 else ∑' u : D (bef d y).2, f (prj (bd (bef d y).2 u)).2 := by
  obtain ⟨p1, -, p3⟩ := hy.parts d hd
  have hE := hy.ge.end_eq hd
  have hg : (bef d y).1.2 = gm d y.2 := rfl
  have h3 := hy.ge.sum_split hd fun z => if (rb b y.1.2 z).1 < (rb b y.1.2 (bd y.2 d)).1 then f (prj z).2 else 0
  refine h3.trans ?_
  rw [ite_eq_right (lt_irrefl _), zero_add]
  have ea : ∀ u : D (aft d y).2, (prj ((d : ℝ) + (bd (aft d y).2 u).1, (bd (aft d y).2 u).2)).2 = (prj (bd (aft d y).2 u)).2 := fun _ => rfl
  have pa : ∀ u : D (aft d y).2, 0 < (exc (u : ℝ≥0) (aft d y).2).2.1.2 := fun u => p3.exc_t_pos u.2
  have pb : ∀ u : D (bef d y).2, (gm (u : ℝ≥0) (bef d y).2 : ℝ) + (exc (u : ℝ≥0) (bef d y).2).2.1.2 < gm d y.2 := fun u => by
    rw [p1.exc_T u.2, ← hg]
    have := p1.D_lt u.2
    linarith
  have pb' : ∀ u : D (bef d y).2, 0 < (exc (u : ℝ≥0) (bef d y).2).2.1.2 := fun u => p1.exc_t_pos u.2
  have g0 : ∀ u : D (aft d y).2, (0 : ℝ) ≤ gm (u : ℝ≥0) (aft d y).2 := fun u => NNReal.coe_nonneg _
  have t0 : 0 < (exc d y.2).2.1.2 := hy.ge.exc_t_pos hd
  rw [hg] at hE
  cases b
  · rw [ite_eq_right Bool.false_ne_true]
    have a1 : ∀ u : D (bef d y).2, (rb false y.1.2 (bd (bef d y).2 u)).1 < (rb false y.1.2 (bd y.2 d)).1 := fun u => by
      change (gm (u : ℝ≥0) (bef d y).2 : ℝ) < gm d y.2
      linarith [pb u, pb' u]
    have a2 : ∀ u : D (aft d y).2, ¬ (rb false y.1.2 ((d : ℝ) + (bd (aft d y).2 u).1, (bd (aft d y).2 u).2)).1 < (rb false y.1.2 (bd y.2 d)).1 := fun u => by
      change ¬ (d : ℝ) + gm (u : ℝ≥0) (aft d y).2 < gm d y.2
      linarith [g0 u]
    rw [tsum_congr fun u => ite_eq_left (a1 u), tsum_congr fun u => ite_eq_right (a2 u), tsum_zero, add_zero]
  · rw [ite_eq_left rfl]
    have a1 : ∀ u : D (bef d y).2, ¬ (rb true y.1.2 (bd (bef d y).2 u)).1 < (rb true y.1.2 (bd y.2 d)).1 := fun u => by
      change ¬ y.1.2 - (gm (u : ℝ≥0) (bef d y).2 : ℝ) - (exc (u : ℝ≥0) (bef d y).2).2.1.2 < y.1.2 - gm d y.2 - (exc d y.2).2.1.2
      linarith [pb u]
    have a2 : ∀ u : D (aft d y).2, (rb true y.1.2 ((d : ℝ) + (bd (aft d y).2 u).1, (bd (aft d y).2 u).2)).1 < (rb true y.1.2 (bd y.2 d)).1 := fun u => by
      change y.1.2 - ((d : ℝ) + gm (u : ℝ≥0) (aft d y).2) - (exc (u : ℝ≥0) (aft d y).2).2.1.2 < y.1.2 - gm d y.2 - (exc d y.2).2.1.2
      linarith [g0 u, pa u]
    rw [tsum_congr fun u => ite_eq_right (a1 u), tsum_congr fun u => ite_eq_left (a2 u), tsum_zero, zero_add]
    rfl

lemma tB_rw (hy : GP y) (hd : d ∈ D y.2) (b : Bool) (hk : dec0 y k = some (bd y.2 d)) : S42.trunkBefore (rw' b y) k = ofs b y d := by
  obtain ⟨p1, -, p3⟩ := hy.parts d hd
  have h1 := (sum_before hy b hk fun p => ENNReal.ofReal p.2).trans (sum_part hy hd b fun p => ENNReal.ofReal p.2)
  change (∑' j, (if lab (rw' b y) j < lab (rw' b y) k then rw' b y j else none).elim 0 fun p => ENNReal.ofReal p.2.2).toReal = _
  rw [h1]
  cases b
  · rw [ite_eq_right Bool.false_ne_true]
    refine (congrArg ENNReal.toReal p1.sum_t').trans ?_
    rw [ENNReal.toReal_ofReal p1.pT.le]; rfl
  · rw [ite_eq_left rfl]
    refine (congrArg ENNReal.toReal p3.sum_t').trans ?_
    rw [ENNReal.toReal_ofReal p3.pT.le]
    change y.1.2 - (d : ℝ) = ((y.1.2.toNNReal - d : ℝ≥0) : ℝ)
    rw [NNReal.coe_sub (hy.ge.D_lt' hd).le, Real.coe_toNNReal _ hy.ge.pT.le]

lemma oB_rw (hy : GP y) (hd : d ∈ D y.2) (b : Bool) (hk : dec0 y k = some (bd y.2 d)) :
    S42.outerBefore (rw' b y) k = if b then y.2.val d else y.1.1 - mn d y.2 := by
  obtain ⟨p1, -, p3⟩ := hy.parts d hd
  have h1 := (sum_before hy b hk fun p => ENNReal.ofReal p.1).trans (sum_part hy hd b fun p => ENNReal.ofReal p.1)
  change (∑' j, (if lab (rw' b y) j < lab (rw' b y) k then rw' b y j else none).elim 0 fun p => ENNReal.ofReal p.2.1).toReal = _
  rw [h1]
  cases b
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
    refine (congrArg ENNReal.toReal p1.sum_l').trans ?_
    rw [ENNReal.toReal_ofReal p1.pa.le]
    change y.2.val 0 - mn d y.2 = _
    rw [hy.ge.a0]
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    refine (congrArg ENNReal.toReal p3.sum_l').trans ?_
    rw [ENNReal.toReal_ofReal p3.pa.le]; rfl

/-- Different beads have different labels. -/
lemma label_inj (hy : GP y) {d d' : ℝ≥0} (hd : d ∈ D y.2) (hd' : d' ∈ D y.2) (b : Bool)
    (h : (rb b y.1.2 (bd y.2 d)).1 = (rb b y.1.2 (bd y.2 d')).1) : d = d' := by
  rw [← ofs_coe hy.ge hd, ← ofs_coe hy.ge hd', NNReal.coe_inj] at h
  cases b
  · change gm d y.2 = gm d' y.2 at h
    have key : ∀ {d d' : ℝ≥0}, d ∈ D y.2 → d' ∈ D y.2 → d < d' → gm d y.2 ≠ gm d' y.2 := fun hd hd' hl =>
      ((hy.ge.at hd).lt.trans_le (D_start hd hd' hl (hy.ge.at hd'))).ne
    rcases lt_trichotomy d d' with hl | hl | hl
    · exact absurd h (key hd hd' hl)
    · exact hl
    · exact absurd h.symm (key hd' hd hl)
  · change y.1.2.toNNReal - d = y.1.2.toNNReal - d' at h
    exact (tsub_right_inj (hy.ge.D_lt' hd).le (hy.ge.D_lt' hd').le).1 h

end CriticalFK.P456
