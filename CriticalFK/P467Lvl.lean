import CriticalFK.P467Dil
import CriticalFK.P467Cut
import CriticalFK.P467Fam
import CriticalFK.S44StatementsNest
import IGBlueprint.Lib.N63_3FinCov
import IGBlueprint.Lib.N43_3FinField
import IGBlueprint.Lib.N34_5FinDskId
import IGBlueprint.Lib.N42_1FinInit
import MoT.S13FA
import MoT.S08JH

/-! P467, part 13: the two instances of `OneCut`: the trunk in the disk (C1) and the line in a bead (C2). The line of a bead is the line of
`S41.Q5_line` for the field `±ψ - const`, and the fields in the pieces go through the same affine map. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P467
open S41 S44

theorem lam_four : lam 4 = S10.heightGap := by
  have h : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  show Real.pi / Real.sqrt 4 = Real.pi / 2
  rw [h]

theorem flow2 : flowing 2 := by norm_num [flowing]
instance (u v : ℝ) : IsProbabilityMeasure (heights u v).law := N42_1Fin.prob_law flow2 (P289.heights_valid u v)
instance (s : Side) (n : ℕ) : IsProbabilityMeasure (beadData s n).law := by unfold beadData; infer_instance

/-! ## The line as a function of the field -/

theorem line_graph {ρL ρR : ℝ} (hL : -2 < ρL) (hR : -2 < ρR) : (lineData ρL ρR).line 4 0 0 = graphPath 4 (Word.adjacent ρL ρR) := by
  have ho := P289.lw_ordered ρL ρR
  obtain ⟨hs, hline⟩ := N79Transfer.field_law P289.pos4 (b := lineData ρL ρR) (P289.heights_valid _ _) 0 0
    (N5_2.ready_of_legal (P289.lw_legal hL hR))
  have e : (lineData ρL ρR).line 4 0 0 = graphPath 4 (P289.lw ρL ρR) := by
    funext h
    rw [hline h, P289.shift_zero]
    simpa using N7_1L.map_translate_zero (graphPath 4 (P289.lw ρL ρR) h)
  rw [e]
  exact (S13F.graph_congr (N27_4.paired_eq_of_cum P289.pos4 (N3_2.ordered_adj ρL ρR) ho (P289.lw_cum ρL ρR))).symm

theorem force_gt {l : ℝ} (h : Force l) : -2 < l := by rcases h with rfl | rfl <;> norm_num

theorem line_cond {l r : ℝ} (hl : Force l) (hr : Force r) : Measurable (graphPath 4 (Word.adjacent l r)) ∧
    (lineData l r).law.map (graphPath 4 (Word.adjacent l r)) = adjLaw 4 l r ∧
    Conditional (lineData l r).law (graphPath 4 (Word.adjacent l r)) id (PieceFields l r) := by
  have e := line_graph (force_gt hl) (force_gt hr)
  obtain ⟨-, h1, h2⟩ := P289.Q5_line_of l r hl hr
  rw [e] at h1 h2
  exact ⟨e ▸ (P289.line_pair (force_gt hl) (force_gt hr)).1, h1.2, h2⟩

/-! ## Affine maps of the field -/

/-- `ψ ↦ ±ψ + c`. -/
def aff (b : Bool) (c : ℝ) (ψ : HField) : HField := shift (if b then ψ else -ψ) c

theorem measurable_aff (b : Bool) (c : ℝ) : Measurable (aff b c) := by
  cases b
  · exact (N7_4Fin.measurable_shift c).comp N7_1F.measurable_neg_fld
  · exact N7_4Fin.measurable_shift c

theorem psi_aff {s : Side} {c : Curve} {p : Piece} (hp : PieceAt s c p) (b : Bool) (a : ℝ) (ψ : HField) : psiIn p (aff b a ψ) = aff b a (psiIn p ψ) := by
  have C := P286.conf_piece hp
  have h1 : ∀ g : HField, psiIn p (shift g a) = shift (psiIn p g) a := fun g => by
    have := S08J.chg_shift (γ := 0) C g a
    rwa [chg_zero, chg_zero] at this
  unfold aff
  rw [h1]
  cases b
  · have h2 := N34_5FinDsk.pull_neg (b := fun _ => (0 : ℝ)) C.diff C.inj C.maps continuousOn_const ψ
    simp only [neg_zero] at h2
    exact congrArg (fun g => shift g a) h2
  · rfl

/-- The values under an affine map. -/
theorem aff_law (b : Bool) (c u v u' v' : ℝ) (hu : u' = (if b then u else -u) + c) (hv : v' = (if b then v else -v) + c) :
    (heights u v).law.map (aff b c) = (heights u' v').law := by
  subst hu hv
  have h1 : ∀ u v : ℝ, (heights u v).law.map (fun g => shift g c) = (heights (u + c) (v + c)).law := fun u v => by
    rw [N63_3Fin.law_shift (P289.heights_valid u v)]
    congr 1
    unfold Steps.withHeight heights
    congr 1
    funext x; simp only; split_ifs <;> rfl
  cases b
  · have h2 : (heights u v).law.map (fun g => -g) = (heights (-u) (-v)).law :=
      N43_3Fin.law_neg (P289.heights_valid u v) (P289.heights_valid _ _) fun x _ _ => by unfold heights; simp only; split_ifs <;> rfl
    have h3 := h1 (-u) (-v)
    rw [← h2, Measure.map_map (N7_4Fin.measurable_shift c) N7_1F.measurable_neg_fld] at h3
    exact h3
  · exact h1 u v

/-- A constant boundary value. -/
theorem const_law (v : ℝ) : (heights v v).law = gffLaw hWin (fun _ => v) := by
  have h := N43_3Fin.mean_of (P289.heights_valid v v) (g := fun _ => v) (S := ∅) finite_empty (m := fun _ => v)
    ⟨InnerProductSpace.harmonicOnNhd_const v, ⟨|v|, fun _ _ => le_rfl⟩, fun x _ => tendsto_const_nhds⟩
    fun x _ _ => by unfold heights; simp
  exact N79_2.gffLaw_congr h

/-- Conditional laws go through a change of the field. -/
theorem cond_trans {P Q : Measure HField} {T U : HField → HField} (mT : Measurable T) (mU : Measurable U) (hTU : ∀ ψ, U (T ψ) = ψ) (hQ : P.map T = Q)
    {L : HField → Curve} (mL : Measurable L) {R R' : Curve → Measure HField → Prop} (hR : ∀ c K, IsProbabilityMeasure K → R c K → R' c (K.map U))
    (h : Conditional Q L id R) : Conditional P (fun ψ => L (T ψ)) id R' := by
  obtain ⟨K, ⟨-, -, k3, k4, k5⟩, hK⟩ := h
  have e : P.map (fun ψ => L (T ψ)) = Q.map L := by rw [← hQ, Measure.map_map mL mT]; rfl
  refine ⟨fun c => (K c).map U, ⟨(mL.comp mT).aemeasurable, measurable_id.aemeasurable, ?_, ?_, fun A B hA hB => ?_⟩, ?_⟩
  · rw [e]; exact (Measure.measurable_map U mU).comp_aemeasurable k3
  · rw [e]; exact k4.mono fun c hc => (Measure.isProbabilityMeasure_map_iff mU.aemeasurable).2 inferInstance
  · have h1 := k5 A (U ⁻¹' B) hA (mU hB)
    have mS : MeasurableSet {ω : HField | L ω ∈ A ∧ id ω ∈ U ⁻¹' B} := (mL hA).inter (mU hB)
    have mk : AEMeasurable (fun c => K c (U ⁻¹' B)) (Q.map L) := (Measure.measurable_coe (mU hB)).comp_aemeasurable k3
    have mk' : AEMeasurable (fun ψ => K (L ψ) (U ⁻¹' B)) (Q.restrict (L ⁻¹' A)) := (mk.comp_measurable mL).restrict
    rw [← hQ, Measure.map_apply mT (by rw [hQ] at *; exact mS), Measure.restrict_map mT (mL hA)] at h1
    rw [← hQ, Measure.restrict_map mT (mL hA)] at mk'
    rw [lintegral_map' mk' mT.aemeasurable] at h1
    refine Eq.trans ?_ (h1.trans (lintegral_congr fun ψ => (Measure.map_apply mU hB).symm))
    congr 1
    ext ψ
    show _ ∧ ψ ∈ B ↔ _ ∧ U (T ψ) ∈ B
    rw [hTU]
  · rw [e]; filter_upwards [hK, k4] with c h1 h2 using hR c _ h2 h1

theorem indep_map {ι : Type} {K : Measure HField} {U : HField → HField} (mU : Measurable U) {X : ι → HField → HField} (mX : ∀ i, Measurable (X i))
    (h : iIndepFun (fun i ψ => X i (U ψ)) K) : iIndepFun X (K.map U) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro S A hA
  have h1 := h S hA
  rw [Measure.map_apply mU (Finset.measurableSet_biInter S fun i hi => mX i (hA i hi))]
  refine Eq.trans ?_ (h1.trans (Finset.prod_congr rfl fun i hi => (Measure.map_apply mU (mX i (hA i hi))).symm))
  congr 1
  ext ψ; simp

theorem meas_psi {s : Side} {c : Curve} {p : Piece} (hp : PieceAt s c p) : Measurable (psiIn p) := by
  have := measurable_chg 0 (P286.conf_piece hp)
  rwa [show (chg 0 hWin (localCoord p.F) : HField → HField) = psiIn p from funext fun ψ => chg_zero _ ψ] at this

/-- The fields in the pieces go through an affine map. -/
theorem fields_aff {l r : ℝ} {pd : Side → Steps} (b : Bool) (a : ℝ) (hpd : ∀ s, (pieceData l r s).law.map (aff b a) = (pd s).law) (c : Curve) (K : Measure HField)
    (h : PieceFields l r c K) : PF pd c (K.map (aff b a)) := by
  have mU := measurable_aff b a
  have := h.1
  refine ⟨(Measure.isProbabilityMeasure_map_iff mU.aemeasurable).2 inferInstance, fun s p hp => ⟨(meas_psi hp).aemeasurable, ?_⟩, fun n s p hp hi => indep_map mU (fun i => meas_psi (hp i)) ?_⟩
  · rw [Measure.map_map (meas_psi hp) mU, ← hpd s, ← (h.2.1 s p hp).2, Measure.map_map mU (meas_psi hp)]
    exact congrArg (fun f => K.map f) (funext fun ψ => psi_aff hp b a ψ)
  · have e : (fun (i : Fin n) (ψ : HField) => psiIn (p i) (aff b a ψ)) = fun i => aff b a ∘ psiIn (p i) := funext fun i => funext fun ψ => psi_aff (hp i) b a ψ
    rw [e]
    exact (h.2.2 n s p hp hi).comp (fun _ => aff b a) fun _ => mU

/-! ## The trunk -/

theorem root_cut (c1 : CriticalFK.S41.C1) : OneCut D2 (gffLaw hWin (fun _ => 0)) S44.line (fun s => beadData s 1) Side.opp (fun _ => 3) := by
  have hF : Force (-1) := Or.inr rfl
  obtain ⟨m, e, h⟩ := line_cond hF hF
  have e0 : (lineData (-1) (-1)).law = gffLaw hWin (fun _ => 0) := by
    rw [← const_law]; unfold lineData; norm_num
  rw [e0] at e h
  have h2 := c1.1
  unfold Q6_law at h2
  rw [trunkLaw_two] at h2
  have sf : SFinite D2 := by unfold D2 beadLaw; infer_instance
  refine ⟨inferInstance, by rw [← const_law]; infer_instance, m, ?_, ?_, fun s => inferInstance, ?_⟩
  · show ∀ᵐ c ∂(gffLaw hWin fun _ => 0).map (graphPath 4 _), _
    rw [e]; exact ae_Gc hF hF
  · have h3 := cond_trans (P := gffLaw hWin (fun _ => 0)) (T := id) (U := aff true 0) measurable_id (measurable_aff true 0) (fun ψ => N25_2Pin.shift_zero ψ) Measure.map_id m
      (R' := PF fun s => beadData s 1) (fun c K _ hK => fields_aff true 0 (fun s => ?_) c K hK) h
    · exact h3
    · have h1 : ¬ Even 1 := by norm_num
      cases s
      · exact aff_law true 0 _ _ _ _ (by simp [Side.select]) (by simp [Side.select, Side.sign, lam_four])
      · exact aff_law true 0 _ _ _ _ (by simp [Side.select, Side.sign, lam_four]) (by simp [Side.select])
  · refine ⟨_, _, D1, D1, ?_, fam_chain .right .right, fam_chain .left .left⟩
    show CutIdentity D2 ((gffLaw hWin fun _ => 0).map (graphPath 4 _)) _ _
    rw [e]; exact h2

/-! ## The line in a bead -/

/-- Data of the pieces in a bead of level `n`: the disk with a constant value on the old side, beads of the next level at the trunk. -/
def childData (s : Side) (n : ℕ) (s' : Side) : Steps := if s' = s then heights (cellValue s n) (cellValue s n) else beadData s (n + 1)
instance (s : Side) (n : ℕ) (s' : Side) : IsProbabilityMeasure (childData s n s').law := by unfold childData; split_ifs <;> infer_instance

theorem ae_D3 : ∀ᵐ h ∂D3, h ∈ G0 := ae_G (Or.inr rfl)

/-- The change of the field for the line of a bead. -/
def lc (s : Side) (n : ℕ) : ℝ := if Even n then -(s.sign * S10.heightGap) else s.sign * S10.heightGap

theorem inner_aff (s : Side) (n : ℕ) (ψ : HField) : innerField s n ψ = aff (decide (Even n)) (lc s n) ψ := by
  show (if Even n then _ else _) = _
  by_cases hE : Even n
  · simp only [aff, lc, hE, decide_true, ite_true]
  · simp only [aff, lc, hE, decide_false, ite_false, Bool.false_eq_true]
    refine N25_2.fld_ext fun φ => ?_
    show -(shift ψ _ φ) = _
    rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply]
    show _ = -(ψ φ) + _
    ring

theorem aff_inner (s : Side) (n : ℕ) (ψ : HField) : aff (decide (Even n)) (s.sign * S10.heightGap) (aff (decide (Even n)) (lc s n) ψ) = ψ := by
  refine N25_2.fld_ext fun φ => ?_
  unfold aff
  rw [N25_2Pin.shift_apply]
  by_cases hE : Even n
  · simp only [lc, hE, decide_true, ite_true]
    rw [N25_2Pin.shift_apply]; ring
  · simp only [lc, hE, decide_false, ite_false, Bool.false_eq_true]
    show -(shift (-ψ) _ φ) + _ = _
    rw [N25_2Pin.shift_apply]
    show -(-(ψ φ) + _) + _ = _
    ring

theorem force_left (s : Side) : Force (s.select 0 (-1)) := by cases s; exacts [Or.inl rfl, Or.inr rfl]
theorem force_right (s : Side) : Force (s.select (-1) 0) := by cases s; exacts [Or.inr rfl, Or.inl rfl]

theorem node_eq (s : Side) {n : ℕ} (hn : n ≠ 0) :
    nodeLine s n = fun ψ => graphPath 4 (Word.adjacent (s.select 0 (-1)) (s.select (-1) 0)) (aff (decide (Even n)) (lc s n) ψ) := by
  funext ψ; unfold nodeLine; rw [ite_eq_right hn, inner_aff]

theorem inner_law (s : Side) (n : ℕ) :
    (beadData s n).law.map (aff (decide (Even n)) (lc s n)) = (lineData (s.select 0 (-1)) (s.select (-1) 0)).law := by
  unfold beadData lineData
  refine aff_law _ _ _ _ _ _ ?_ ?_ <;> by_cases hE : Even n <;> cases s <;> simp [lc, hE, Side.select, Side.sign, lam_four] <;> ring

theorem measurable_node (s : Side) (n : ℕ) : Measurable (nodeLine s n) := by
  by_cases hn : n = 0
  · subst hn
    have : nodeLine s 0 = graphPath 4 (Word.adjacent (-1) (-1)) := by funext ψ; simp [nodeLine, line]
    rw [this]; exact (line_cond (Or.inr rfl) (Or.inr rfl)).1
  · rw [node_eq s hn]; exact (line_cond (force_left s) (force_right s)).1.comp (measurable_aff _ _)

theorem line_law (s : Side) {n : ℕ} (hn : n ≠ 0) : (beadData s n).law.map (nodeLine s n) = adjLaw 4 (s.select 0 (-1)) (s.select (-1) 0) := by
  obtain ⟨m, e, -⟩ := line_cond (force_left s) (force_right s)
  rw [node_eq s hn, ← e, ← inner_law s n, Measure.map_map m (measurable_aff _ _)]; rfl

theorem bead_cut (c2 : CriticalFK.S41.C2) (s : Side) {n : ℕ} (hn : n ≠ 0) :
    OneCut (D3.map nrm) (beadData s n).law (nodeLine s n) (childData s n) (fun _ => s.opp) (fun s' => if s' = s then 2 else 3) := by
  have hl := force_left s
  have hr := force_right s
  obtain ⟨m, e, h⟩ := line_cond hl hr
  have hS := (c2 false s.opp).1
  have eq3 : lineLaw false s.opp = adjLaw 4 (s.select 0 (-1)) (s.select (-1) 0) := by cases s <;> rfl
  unfold SecondCut at hS
  rw [eq3] at hS
  have hS' := cut_nrm hl hr ae_D3 hS
  have := P430.sigmaFinite_D3
  refine ⟨inferInstance, inferInstance, measurable_node s n, by rw [line_law s hn]; exact ae_Gc hl hr, ?_, fun s' => inferInstance, ?_⟩
  · rw [node_eq s hn]
    refine cond_trans (measurable_aff _ _) (measurable_aff _ _) (aff_inner s n) (inner_law s n) m (fun k K _ hK => fields_aff _ _ (fun s' => ?_) k K hK) h
    by_cases hE : Even n
    · have hE' : ¬ Even (n + 1) := by rw [Nat.even_add_one]; exact not_not.2 hE
      cases s <;> cases s' <;>
        (simp only [childData, pieceData, beadData, cellValue, hE, hE', ite_true, ite_false, reduceCtorEq]
         refine aff_law _ _ _ _ _ _ ?_ ?_ <;> simp [Side.select, Side.sign, lam_four] <;> ring)
    · have hE' : Even (n + 1) := by rw [Nat.even_add_one]; exact hE
      cases s <;> cases s' <;>
        (simp only [childData, pieceData, beadData, cellValue, hE, hE', ite_true, ite_false, reduceCtorEq]
         refine aff_law _ _ _ _ _ _ ?_ ?_ <;> simp [Side.select, Side.sign, lam_four] <;> ring)
  · rw [line_law s hn]
    cases s
    · exact ⟨_, _, _, _, hS', fam_disk .right .right, fam_chain .left .right⟩
    · exact ⟨_, _, _, _, hS', fam_chain .right .left, fam_disk .left .left⟩

/-- In the canonical chart, almost every bead with its line satisfies (M). -/
theorem bead_good (c2 : CriticalFK.S41.C2) (s : Side) {n : ℕ} (hn : n ≠ 0) :
    ∀ᵐ q ∂(D3.map nrm).prod ((beadData s n).law.map (nodeLine s n)), GoodCut 2 q := by
  have hl : Force (s.select 0 (-1)) := by cases s; exacts [Or.inl rfl, Or.inr rfl]
  have hr : Force (s.select (-1) 0) := by cases s; exacts [Or.inr rfl, Or.inl rfl]
  have := P430.sigmaFinite_D3
  have hS := c2 false s.opp
  have eq3 : lineLaw false s.opp = adjLaw 4 (s.select 0 (-1)) (s.select (-1) 0) := by cases s <;> rfl
  unfold SecondCut at hS
  rw [eq3] at hS
  rw [line_law s hn]
  obtain ⟨A, -, a2, a3, a4, -⟩ := P291.exists_fine 3
  refine good_nrm hl hr ae_D3 (a3.mono fun h hh => ⟨a2 _ hh, fun a ha => a2 _ ((a4 a ha h).2 hh)⟩) hS.2 ?_
  have h0 : ∀ᵐ q ∂D3.prod (adjLaw 4 (s.select 0 (-1)) (s.select (-1) 0)), (Cut.sides 2 q).1 ∈ T0 s.opp ∧ (Cut.sides 2 q).2 ∈ T0 s.opp := by
    cases s
    · exact cut_good hS.1 (fam_disk .right .right) (fam_chain .left .right)
    · exact cut_good hS.1 (fam_chain .right .left) (fam_disk .left .left)
  filter_upwards [h0] with q hq s'
  cases s'
  exacts [hq.1.1, hq.2.1]

end CriticalFK.P467
