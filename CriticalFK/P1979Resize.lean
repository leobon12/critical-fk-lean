import CriticalFK.P1979Defs
import CriticalFK.P1945Event
import CriticalFK.P230Valid
import CriticalFK.P1864Det

/-! P1979: **another common length for the same scene** (no measures). `resize s S` has the same field, the same germs and the same places; the charts are multiplied by
s/len, the real field is moved by the logarithm of this number. So it has the same callers at the same addresses (`cell_iff`, `number_eq`, `callers_resize`, `shape_resize`),
the charts which are picked are those of S, scaled (`pick_eq`), and the closing points have the same labels (`touch_eq`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1979
open P1854
open K13 (depth)
open S11 (QuantumChart ValidQuantumChart)

/-! ### Scaled charts -/

theorem scale_scale {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (d : S04.DiskState) : S08.scaleDisk a (S08.scaleDisk b d) = S08.scaleDisk (a * b) d := by
  rw [P494.scaleDisk_eq hb, P494.scaleDisk_eq ha, P494.scaleDisk_eq (mul_pos ha hb)]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show shift (shift d.1 _) _ = shift d.1 _
    rw [P494.shift_shift, Real.log_mul ha.ne' hb.ne']; congr 1; ring
  · show a.toNNReal • b.toNNReal • d.2.1 = _
    rw [smul_smul, ← Real.toNNReal_mul ha.le]
  · show (Real.sqrt a).toNNReal • (Real.sqrt b).toNNReal • d.2.2 = _
    rw [smul_smul, ← Real.toNNReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul ha.le]

/-- The chart with all lengths multiplied by r. -/
def grow (r : ℝ) (Q : QuantumChart) : QuantumChart := ⟨S08.scaleDisk (r ^ 2) Q.disk,Q.chart⟩

theorem unitField_scale {r : ℝ} (hr : 0 < r) (d : S04.DiskState) : S05.unitField 2 (S08.scaleDisk (r ^ 2) d) = shift (S05.unitField 2 d) (Real.log r) := by
  have hlog : Real.log (r ^ 2) / 2 = Real.log r := by rw [Real.log_pow]; push_cast; ring
  rw [P494.scaleDisk_eq (pow_pos hr 2), hlog]
  exact P65.chg_shift 2 P189.conf_logUncayley _ _

variable {S : Scene} {τ : Tapes} {A : Adr} {n : ℕ} {s : ℝ}

theorem real_resize (s : ℝ) (S : Scene) : (resize s S).real = shift S.real (Real.log s - Real.log S.len) := by
  show shift (ST2.localField 2 (K13.framed S.face.1.1).1.1) (S.face.2 + (Real.log s - Real.log S.len)) = shift (shift _ S.face.2) _
  rw [IGBlueprint.Lib.N25_2Pin.shift_shift]

theorem valid_grow (hs : 0 < s) (h0 : 0 < S.len) {Q : QuantumChart} (h : ValidQuantumChart depth (oneBase S Q) 0 n) :
    ValidQuantumChart depth (oneBase (resize s S) (grow (s / S.len) Q)) 0 n := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hf : P223.Fits Q (S11.slotCaller depth (oneBase S Q) 0 n).node.domain := ⟨h1, h2⟩
  have hc : MoT.Conf Q.coord (P223.offPole Q) ⊤ := hf.coord_conf
  have e1 : (oneBase (resize s S) (grow (s / S.len) Q)).liouville 0 = shift ((oneBase S Q).liouville 0) (Real.log (s / S.len)) := by
    rw [Real.log_div hs.ne' h0.ne']; exact real_resize s S
  have e2 : S05.unitField 2 (grow (s / S.len) Q).disk = shift (S05.unitField 2 Q.disk) (Real.log (s / S.len)) := unitField_scale (div_pos hs h0) _
  refine ⟨h1, h2, ?_⟩
  show (grow (s / S.len) Q).Pulls 2 ((oneBase (resize s S) (grow (s / S.len) Q)).liouville 0) (S05.unitField 2 (grow (s / S.len) Q).disk)
  rw [e1, e2]
  have hle : P223.offPole Q ≤ dWin := by
    intro z hz
    have hz' : z ∈ IGBlueprint.D \ Q.poles := by rw [← P223.points_offPole]; exact hz
    exact interior_maximal Subset.rfl (Metric.isOpen_ball : IsOpen IGBlueprint.D) hz'.1
  refine ⟨?_, fun z hz => P230.noPointPart_shift (h4 z hz) _⟩
  have h5 := P230.pullAdd_shift hc.diff hc.inj hc.maps h3 (Real.log (s / S.len))
  exact (P54.restrict_shift hle (S05.unitField 2 Q.disk) (Real.log (s / S.len))).symm ▸ h5

theorem chart_resize (hs : 0 < s) (h0 : 0 < S.len) (hL : lenAt S τ A ≠ 0) : chartAt (resize s S) τ A = grow (s / S.len) (chartAt S τ A) := by
  have e : diskAt (resize s S) τ A = S08.scaleDisk ((s / S.len) ^ 2) (diskAt S τ A) := by
    show S08.scaleDisk ((s * (giftAt S τ A).size) ^ 2) (giftAt S τ A).disk.1 = S08.scaleDisk _ (S08.scaleDisk ((S.len * (giftAt S τ A).size) ^ 2) _)
    have hp : 0 < (S.len * (giftAt S τ A).size) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hL).symm
    rw [scale_scale (pow_pos (div_pos hs h0) 2) hp, ← mul_pow, ← mul_assoc, div_mul_cancel₀ _ h0.ne']
  show (⟨diskAt (resize s S) τ A,_⟩ : QuantumChart) = ⟨_,_⟩
  rw [e]; rfl

/-! ### Cells -/

theorem cell_up (hs : 0 < s) (h0 : 0 < S.len) (hL : lenAt S τ A ≠ 0) (h : Cell S τ A n) : Cell (resize s S) τ A n := by
  have e := chart_resize hs h0 hL
  refine ⟨h.bare, ?_, ?_⟩
  · have v := valid_grow hs h0 (cell_valid h)
    rw [← e] at v; exact v
  · refine Eq.trans ?_ h.scalar
    show (chartAt (resize s S) τ A).pull 0 (K13.caller S.bare n).node.field = (chartAt S τ A).pull 0 (K13.caller S.bare n).node.field
    rw [e]; rfl

theorem resize_back : resize S.len (resize s S) = S := by
  have e : S.face.2 + (Real.log s - Real.log S.len) + (Real.log S.len - Real.log s) = S.face.2 := by ring
  show ((((S.face.1,S.face.2 + (Real.log s - Real.log S.len) + (Real.log S.len - Real.log s)) : K13.Sphered),S.field,S.wall),(S.len,S.germ,S.side)) = S
  rw [e]

theorem len_resize (hs : 0 < s) (hL : lenAt S τ A ≠ 0) : lenAt (resize s S) τ A ≠ 0 :=
  mul_ne_zero hs.ne' (right_ne_zero_of_mul hL)

theorem cell_iff (hs : 0 < s) (h0 : 0 < S.len) (hL : lenAt S τ A ≠ 0) : Cell (resize s S) τ A n ↔ Cell S τ A n := by
  refine ⟨fun h => ?_, cell_up hs h0 hL⟩
  have h1 := cell_up (S := resize s S) (s := S.len) h0 hs (len_resize hs hL) h
  rwa [resize_back] at h1

theorem named_iff (hs : 0 < s) (h0 : 0 < S.len) (hL : lenAt S τ A ≠ 0) : Named (resize s S) τ A n ↔ Named S τ A n :=
  ⟨fun h => ⟨(cell_iff hs h0 hL).1 h.toCell, h.kind, h.least⟩, fun h => ⟨(cell_iff hs h0 hL).2 h.toCell, h.kind, h.least⟩⟩

theorem born_len (hN : NodesAt S τ) (h : BornAt S τ A) : lenAt S τ A ≠ 0 := fun e => by
  have := len_ne (born_good hN h).1
  rw [e] at this; norm_num at this

section
variable (hs : 0 < s) (h0 : 0 < S.len) (hN : NodesAt S τ)
include hs h0 hN

theorem number_eq (A : Adr) : number (resize s S) τ A = number S τ A := by
  refine Option.ext fun n => ?_
  have k : ∀ S' : Scene, number S' τ A = some n ↔ BornAt S' τ A ∧ Named S' τ A n := fun S' => eq_comm.trans P1945.number_iff
  rw [k, k]
  exact and_congr_right fun hb => named_iff hs h0 (born_len hN hb)

theorem first_eq (n : ℕ) : firstCell (resize s S) τ n = firstCell S τ n := by
  have c : ∀ B, (BornAt (resize s S) τ B ∧ Cell (resize s S) τ B n) ↔ BornAt S τ B ∧ Cell S τ B n := fun B =>
    and_congr_right fun hb => cell_iff hs h0 (born_len hN hb)
  refine Option.ext fun B => ?_
  refine P1945.first_iff.trans (Iff.trans ?_ P1945.first_iff.symm)
  unfold P1945.isFirst
  simp only [mem_inter_iff, mem_iInter, mem_compl_iff, mem_ofPred_eq, c]

/-- Scaled, if it is not the empty chart. -/
def regrow (r : ℝ) (Q : QuantumChart) : QuantumChart := if (Q.disk.2.2 : Measure ℂ) univ = 0 then Q else grow r Q

theorem pick_eq (n : ℕ) : pick (resize s S) τ n = regrow (s / S.len) (pick S τ n) := by
  have e : ∀ S' : Scene, pick S' τ n = match firstCell S' τ n with | some A => chartAt S' τ A | none => ⟨(0,0,0),ContinuousMap.const _ pole⟩ := fun _ => rfl
  rw [e, e, first_eq hs h0 hN]
  cases h : firstCell S τ n with
  | none =>
    refine (ite_eq_left ?_).symm
    show ((0 : FiniteMeasure ℂ) : Measure ℂ) univ = 0
    simp
  | some A =>
    have hb := (P1945.first_iff.1 h).1.1
    have hg := (born_good hN hb).1.pos
    exact (chart_resize hs h0 (born_len hN hb)).trans (ite_eq_right (show ¬((diskAt S τ A).2.2 : Measure ℂ) univ = 0 from hg.ne')).symm

theorem callers_resize (h : CallersAt S τ) : CallersAt (resize s S) τ := by
  have i : ∀ {A n}, BornAt S τ A → (Named (resize s S) τ A n ↔ Named S τ A n) := fun hb => named_iff hs h0 (born_len hN hb)
  refine ⟨fun A hb => ?_, fun A B n hA hB h1 h2 => h.once A B n hA hB ((i hA).1 h1) ((i hB).1 h2), fun n hn => ?_, fun b => (i (rfl : BornAt S τ (b,[]))).2 (h.root b),
    fun b a k n hb hk hp => h.up b a k n hb ((i hb).1 hk) hp⟩
  · obtain ⟨n, hn⟩ := h.named A hb
    exact ⟨n, (i hb).2 hn⟩
  · obtain ⟨A, hA, hc⟩ := h.onto n hn
    exact ⟨A, hA, (cell_iff hs h0 (born_len hN hA)).2 hc⟩
end

theorem shape_resize (hs : 0 < s) (h : Shape S) : Shape (resize s S) := by
  refine ⟨hs, h.disk, h.weld, h.central, h.roots, fun τ b => (cell_iff hs h.len ?_).2 (h.cells τ b)⟩
  show S.len * 1 ≠ 0
  rw [mul_one]; exact h.len.ne'

/-! ### Labels -/

theorem turn_scale {r : ℝ} (hr : 0 < r) (d : S04.DiskState) (x y : ℂ) :
    S04.lengthTurn ((S08.scaleDisk (r ^ 2) d).2.2 : Measure ℂ) x y = S04.lengthTurn (d.2.2 : Measure ℂ) x y := by
  rw [P494.scaleDisk_eq (pow_pos hr 2), Real.sqrt_sq hr.le]
  unfold S04.lengthTurn
  show (((r.toNNReal • d.2.2 : FiniteMeasure ℂ) : Measure ℂ) _ / ((r.toNNReal • d.2.2 : FiniteMeasure ℂ) : Measure ℂ) univ).toReal = _
  rw [FiniteMeasure.toMeasure_smul, Measure.smul_apply, Measure.smul_apply]
  change (((r.toNNReal : ℝ≥0∞) * _) / ((r.toNNReal : ℝ≥0∞) * _)).toReal = _
  rw [ENNReal.mul_div_mul_left _ _ (by simpa using hr) ENNReal.coe_ne_top]

theorem touch_eq {S' : Scene} {τ' : Tapes} {s' : ℝ} (hs : 0 < s) (h0 : 0 < S.len) (hN : NodesAt S τ) (hs' : 0 < s') (h0' : 0 < S'.len) (hN' : NodesAt S' τ') (A : Adr) :
    touchLabel (resize s S) τ (resize s' S') τ' A = touchLabel S τ S' τ' A := by
  unfold touchLabel
  rw [number_eq hs h0 hN]
  cases number S τ A with
  | none => rfl
  | some n =>
    show S04.lengthTurn (pick (resize s' S') τ' n).disk.2.2 1 ((pick (resize s' S') τ' n).inverse (emb S τ A (giftAt S τ A).disk.2)) = _
    rw [pick_eq hs' h0' hN']
    unfold regrow
    split_ifs with h
    · rfl
    · exact turn_scale (div_pos hs' h0') _ _ _

/-! ### The turned scene -/

theorem unitLen_turn (S : Scene) (t : ℝ) : unitLen (S.turn t) = unitLen S := rfl
theorem unit_turn (S : Scene) (t : ℝ) : unit (S.turn t) = (unit S).turn t := rfl
theorem weight_turn (S : Scene) (t : ℝ) : weight (S.turn t) = weight S := rfl

end CriticalFK.P1979
