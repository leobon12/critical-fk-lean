import CriticalFK.P1977Step
import CriticalFK.P1864LayerAe
import CriticalFK.P1944Defs

/-! P1977, part 5: `RelM`, a measurable form of `Rel`; `GoodM`: the first two half-layers of the disk and of the domain correspond; `twin_of`: then the second
generations of the sweeps correspond (`P1944.Twin`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open MoT hiding Q
open scoped ENNReal Classical
namespace CriticalFK.P1977
open S10 S11 P223 P227

/-- The complement of a window, as a layer. -/
def co (O : Window) : Layer := ⟨⟨(points O)ᶜ, O.isOpen.isClosed_compl⟩, fun _ => 0⟩

theorem mem_co {O : Window} {z : ℂ} : z ∈ (co O).trace ↔ z ∉ points O := Iff.rfl

theorem measurable_co : Measurable co := by
  refine P212.measurable_layer_of (fun O hO => ?_) fun n => measurable_const
  have e : {V : Window | ((co V).trace ∩ O).Nonempty} = {V : Window | O ⊆ points V}ᶜ := by
    ext V
    show ((points V)ᶜ ∩ O).Nonempty ↔ ¬O ⊆ points V
    rw [not_subset]
    exact ⟨fun ⟨z, h1, h2⟩ => ⟨z, h2, h1⟩, fun ⟨z, h1, h2⟩ => ⟨z, h2, h1⟩⟩
  rw [e]; exact (P201.meas_sub hO).compl

/-- The measurable form of `Rel`. -/
def RelM (q : QuantumChart) (V W : Window) (A B : Layer) (s : ℝ) : Prop :=
  (To q (co (P201.off V A)) (co (P201.off W B)) ∧ From q (co (P201.off V A)) (co (P201.off W B))) ∧
    ∀ i, rationalPoint i ∈ IGBlueprint.D → q.embed (rationalPoint i) ≠ pole → rationalPoint i ∈ points (P201.off V A) →
      layerMean W B (q.coord (rationalPoint i)) = layerMean V A (rationalPoint i) + s

theorem mem_off {q : QuantumChart} {z : ℂ} : z ∈ points (offPole q) ↔ z ∈ IGBlueprint.D ∧ q.embed z ≠ pole := P1864.mem_offPole

theorem relM_iff {q : QuantumChart} {D V W : Window} (h : Fits q D) {A B : Layer} {s : ℝ} : RelM q V W A B s ↔ Rel q V W A B s := by
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h4 := layerIn_of h h1 h2
    have hw : WinIn q (P201.off V A) (P201.off W B) := fun z hz => not_iff_not.1 (h4 z hz)
    refine ⟨hw, fun z hz hzV => ?_⟩
    have hzW := (hw z hz).1 hzV
    have hcc : ContinuousAt q.coord z := ((P231.coord_into h).diff.differentiableAt ((offPole q).isOpen.mem_nhds hz)).continuousAt
    have e1 := P1864.mean_local (V := V) (A := A) hzV.1 hzV.2
    have e2 := hcc.eventually (P1864.mean_local (V := W) (A := B) hzW.1 hzW.2)
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 ((e1.and e2).and (((offPole q).isOpen.eventually_mem hz).and ((P201.off V A).isOpen.eventually_mem hzV)))
    obtain ⟨i, hi⟩ := P201.rat_dense (z := z) hε
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hb (y := rationalPoint i) hi
    have a5 := mem_off.1 a3
    rw [← a1, ← a2]; exact h3 i a5.1 a5.2 a4
  · intro r
    exact ⟨to_from fun z hz => not_congr (r.win z hz), fun i h1 h2 h3 => r.lab _ (mem_off.2 ⟨h1, h2⟩) h3⟩

section Meas
variable {Ω : Type} [MeasurableSpace Ω] {q : Ω → QuantumChart} (hq : Measurable q)
include hq

theorem meas_embed (i : ℕ) : Measurable fun ω => (q ω).embed (rationalPoint i) := measurable_embed'.comp (hq.prodMk measurable_const)
theorem meas_coord (i : ℕ) : Measurable fun ω => (q ω).coord (rationalPoint i) := IGBlueprint.Lib.N34_4.OfChordMeas.measurable_value.comp (meas_embed hq i)
theorem meas_nopole (i : ℕ) : MeasurableSet {ω | (q ω).embed (rationalPoint i) ≠ pole} := ((meas_embed hq i) (measurableSet_singleton pole)).compl

variable {V W : Ω → Window} (hV : Measurable V) (hW : Measurable W)
include hV hW

theorem meas_relM {A B : Ω → Layer} (hA : Measurable A) (hB : Measurable B) (s : ℝ) : MeasurableSet {ω | RelM (q ω) (V ω) (W ω) (A ω) (B ω) s} := by
  have oA : Measurable fun ω => P201.off (V ω) (A ω) := P201.meas_off.comp (hV.prodMk hA)
  have oB : Measurable fun ω => P201.off (W ω) (B ω) := P201.meas_off.comp (hW.prodMk hB)
  have cA := measurable_co.comp oA
  have cB := measurable_co.comp oB
  refine ((meas_to hq cA cB).inter (meas_from hq cA cB)).inter ?_
  show MeasurableSet {ω | ∀ i, rationalPoint i ∈ IGBlueprint.D → (q ω).embed (rationalPoint i) ≠ pole → rationalPoint i ∈ points (P201.off (V ω) (A ω)) →
      layerMean (W ω) (B ω) ((q ω).coord (rationalPoint i)) = layerMean (V ω) (A ω) (rationalPoint i) + s}
  simp only [ofPred_forall]
  refine .iInter fun i => .iInter fun _ => ?_
  have h1 : MeasurableSet {ω | rationalPoint i ∈ points (P201.off (V ω) (A ω))} := (oA.prodMk (measurable_const (a := rationalPoint i))) P201.meas_mem2
  exact P212.meas_imp (meas_nopole hq i) (P212.meas_imp h1 (measurableSet_eq_fun (P201.meas_lm hW hB (meas_coord hq i)) ((P201.meas_lm hV hA measurable_const).add_const s)))

/-- A point of the window V goes to W. -/
theorem meas_meet : MeasurableSet {ω | ∃ l, rationalPoint l ∈ points (V ω) ∧ rationalPoint l ∈ IGBlueprint.D ∧ (q ω).embed (rationalPoint l) ≠ pole ∧
    (q ω).coord (rationalPoint l) ∈ points (W ω)} := by
  simp only [ofPred_exists]
  refine .iUnion fun l => ?_
  have h1 : MeasurableSet {ω | rationalPoint l ∈ points (V ω)} := (hV.prodMk (measurable_const (a := rationalPoint l))) P201.meas_mem2
  have h2 : MeasurableSet {ω | (q ω).coord (rationalPoint l) ∈ points (W ω)} := (hW.prodMk (meas_coord hq l)) P201.meas_mem2
  exact h1.inter ((MeasurableSet.const _).inter ((meas_nopole hq l).inter h2))
end Meas

/-! ### Two layers -/

/-- The half-layer in the cell i of the half-layer. -/
def sub (U : Window) (c : ℝ) (T : Fld U) (i : ℕ) : Layer :=
  halfLayer (cell U (halfLayer U c T) i) ((halfLayer U c T).label i / heightGap) (restrictField (cell U (halfLayer U c T) i) T)

/-- **The first two half-layers correspond.** -/
def GoodM (q : QuantumChart) (D : Window) (m : ℝ) (k : Fld dWin) (T : Fld D) : Prop :=
  RelM q dWin D (halfLayer dWin 0 k) (halfLayer D m T) (m * heightGap) ∧
    ∀ i j, CellIndex dWin (halfLayer dWin 0 k) i → CellIndex D (halfLayer D m T) j →
      (∃ l, rationalPoint l ∈ points (cell dWin (halfLayer dWin 0 k) i) ∧ rationalPoint l ∈ IGBlueprint.D ∧ q.embed (rationalPoint l) ≠ pole ∧
        q.coord (rationalPoint l) ∈ points (cell D (halfLayer D m T) j)) →
      RelM q (cell dWin (halfLayer dWin 0 k) i) (cell D (halfLayer D m T) j) (sub dWin 0 k i) (sub D m T j) (m * heightGap)

theorem node_present {U : Window} {c : ℝ} {T : Fld U} {i l : ℕ} : (sweepNode U c T [i,l]).present = true ↔
    CellIndex U (halfLayer U c T) i ∧ ((halfLayer U c T).label i / heightGap ≠ c - 2 ∧ (halfLayer U c T).label i / heightGap ≠ c + 2) ∧
      CellIndex (cell U (halfLayer U c T) i) (sub U c T i) l := by
  constructor
  · intro h
    have h1 : (sweepNode U c T [i]).present = true ∧ (sweepNode U c T [i]).active = true ∧ CellIndex (cell U (halfLayer U c T) i) (sub U c T i) l := of_decide_eq_true h
    obtain ⟨h2, h3, h4⟩ := h1
    have h5 := of_decide_eq_true h3
    exact ⟨h5.1.2.2, h5.2, h4⟩
  · rintro ⟨h1, h2, h3⟩
    have h4 : (sweepNode U c T [i]).present = true := decide_eq_true ⟨rfl, rfl, h1⟩
    have h5 : (sweepNode U c T [i]).active = true := decide_eq_true ⟨⟨rfl, rfl, h1⟩, h2⟩
    exact decide_eq_true ⟨h4, h5, h3⟩

/-- A meeting point may be taken rational. -/
theorem meet_rat {q : QuantumChart} {D V W : Window} (h : Fits q D) (hm : ∃ z ∈ points V, z ∈ points (offPole q) ∧ q.coord z ∈ points W) :
    ∃ l, rationalPoint l ∈ points V ∧ rationalPoint l ∈ IGBlueprint.D ∧ q.embed (rationalPoint l) ≠ pole ∧ q.coord (rationalPoint l) ∈ points W := by
  obtain ⟨z, h1, h2, h3⟩ := hm
  have hcc : ContinuousAt q.coord z := ((P231.coord_into h).diff.differentiableAt ((offPole q).isOpen.mem_nhds h2)).continuousAt
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 ((V.isOpen.eventually_mem h1).and (((offPole q).isOpen.eventually_mem h2).and (hcc.eventually (W.isOpen.eventually_mem h3))))
  obtain ⟨l, hl⟩ := P201.rat_dense (z := z) hε
  obtain ⟨a, b, c⟩ := hb (y := rationalPoint l) hl
  exact ⟨l, a, (mem_off.1 b).1, (mem_off.1 b).2, c⟩

theorem two_of {s : List ℕ} (h : s.length = 2) : ∃ i l, s = [i,l] := by
  match s, h with
  | [i,l], _ => exact ⟨i, l, rfl⟩

theorem mean_of {a b m : ℝ} (h : b = a + m * heightGap) : b / heightGap = m + a / heightGap := by
  have hg := heightGap_pos.ne'
  rw [h]; field_simp; ring

/-- **From the layers to the second generation.** -/
theorem twin_of {q : QuantumChart} {D : Window} (h : Fits q D) {m : ℝ} {k : Fld dWin} {T : Fld D} (g : GoodM q D m k T) : P1944.Twin q k D m T := by
  obtain ⟨g1, g2⟩ := g
  have r1 := (relM_iff h).1 g1
  constructor
  · intro s hs hp
    obtain ⟨i, l, rfl⟩ := two_of hs
    obtain ⟨a1, a2, a3⟩ := node_present.1 hp
    obtain ⟨j, b1, b2, b3, b4⟩ := cell_fwd h le_rfl le_rfl r1 a1
    have r2 := (relM_iff h).1 (g2 i j a1 b1 (meet_rat h b2))
    obtain ⟨n, c1, -, c3, c4⟩ := cell_fwd h (P202.cell_le' _ _ _) (P202.cell_le' _ _ _) r2 a3
    refine ⟨[j,n], rfl, node_present.2 ⟨b1, ?_, c1⟩, c3, mean_of c4⟩
    rw [mean_of b4]
    exact ⟨fun e => a2.1 (by linarith), fun e => a2.2 (by linarith)⟩
  · intro s hs hp
    obtain ⟨j, n, rfl⟩ := two_of hs
    obtain ⟨a1, a2, a3⟩ := node_present.1 hp
    obtain ⟨i, b1, b2, b3, b4⟩ := cell_bwd h le_rfl le_rfl r1 a1
    have r2 := (relM_iff h).1 (g2 i j b1 a1 (meet_rat h b2))
    obtain ⟨l, c1, -, c3, c4⟩ := cell_bwd h (P202.cell_le' _ _ _) (P202.cell_le' _ _ _) r2 a3
    refine ⟨[i,l], rfl, node_present.2 ⟨b1, ?_, c1⟩, c3, mean_of c4⟩
    rw [mean_of b4] at a2
    exact ⟨fun e => a2.1 (by linarith), fun e => a2.2 (by linarith)⟩

end CriticalFK.P1977
