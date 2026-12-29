import CriticalFK.P1723Random
import CriticalFK.P127Field
import CriticalFK.P618Loop
import CriticalFK.P475Couple
import CriticalFK.P475Survive

/-! P1723: constants in the field, and the nested loops in one piece (deterministic). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1723
open S44 (levelLaw)
open P475 (wimg wimg_pts)

/-- A constant added to the field. -/
abbrev sg (a : ℝ) (u : Fld dWin) : Fld dWin := P38.fieldHeightEquiv dWin a u

theorem sg_sg (a b : ℝ) (u : Fld dWin) : sg a (sg b u) = sg (b + a) u := IGBlueprint.Lib.N25_2.fld_ext fun φ => by
  rw [P38.fieldHeightEquiv_apply, P38.fieldHeightEquiv_apply, P38.fieldHeightEquiv_apply]; ring

theorem sg_zero (u : Fld dWin) : sg 0 u = u := IGBlueprint.Lib.N25_2.fld_ext fun φ => by
  rw [P38.fieldHeightEquiv_apply]; ring

theorem pl_sg {f : ℂ → ℂ} (hf : MoT.Conf f dWin dWin) (a : ℝ) (u : Fld dWin) : pl f (sg a u) = sg a (pl f u) :=
  IGBlueprint.Lib.N21_2.pullAdd_shift_window hf.diff hf.inj hf.maps continuousOn_const u a

theorem pl_id (u : Fld dWin) : pl id u = u := by
  have h := IGBlueprint.Lib.N21_2.pullAdd_id_restrict (U := dWin) (V := dWin) le_rfl u
  rw [IGBlueprint.Lib.N21_2.restrictField_self] at h
  exact h

theorem pl_const {f : ℂ → ℂ} (hf : MoT.Conf f dWin dWin) (a : ℝ) (u : Fld dWin) : pullAdd dWin f (fun _ => a) u = sg a (pl f u) :=
  IGBlueprint.Lib.N79_1Fst.pullAdd_const hf.diff hf.inj hf.maps continuousOn_const a (fun _ => (zero_add a).symm) u

theorem pl_congr {f g : ℂ → ℂ} (h : EqOn f g (points dWin)) (u : Fld dWin) : pl f u = pl g u :=
  IGBlueprint.Lib.PullAddCongr.pullAdd_congr h _ u

theorem meas_sg {X : Type} [MeasurableSpace X] {a : X → ℝ} {u : X → Fld dWin} (ha : Measurable a) (hu : Measurable u) :
    Measurable fun x => sg (a x) (u x) := by
  refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
  have e : (fun x => (sg (a x) (u x)) φ) = fun x => u x φ + a x * ∫ z, φ z := funext fun x => P38.fieldHeightEquiv_apply _ _ _ _
  rw [e]
  exact ((LQGMetric.measurable_distOn_iff.1 hu) φ).add (ha.mul_const _)

/-! ## The field without its constant -/

/-- A test function with integral 1. -/
def tst : Test dWin := P127.exists_mass.choose
theorem tst_one : ∫ z, tst z = 1 := P127.exists_mass.choose_spec

/-- `T` is the field `u` plus a constant; then `gap T u` is this constant. -/
def gap (T u : Fld dWin) : ℝ := T tst - u tst

theorem gap_sg (a : ℝ) (u : Fld dWin) : gap (sg a u) u = a := by
  unfold gap; rw [P38.fieldHeightEquiv_apply, tst_one]; ring

/-- The field whose field in the chart is `u + b`: from `J`, if the field `T` of `J` in the chart is `u` plus a constant. -/
def fix (b : ℝ) (T J u : Fld dWin) : Fld dWin := if T = sg (gap T u) u then sg (b - gap T u) J else sg b u

theorem fix_eq (a : ℝ) (J u : Fld dWin) : fix a (sg a u) J u = J := by
  unfold fix; rw [gap_sg, ite_eq_left rfl, sub_self, sg_zero]

theorem pl_fix {f : ℂ → ℂ} (hf : MoT.Conf f dWin dWin) (b : ℝ) {J u : Fld dWin}
    (h : EqOn f id (points dWin) ∨ ∃ a, pl f J = sg a u) : sg b u = pl f (fix b (pl f J) J u) := by
  unfold fix
  split_ifs with k
  · rw [pl_sg hf]
    generalize gap (pl f J) u = d at k ⊢
    rw [k, sg_sg, add_sub_cancel]
  · rcases h with h | ⟨a, h⟩
    · rw [pl_congr h, pl_id]
    · exact absurd (by rw [h, gap_sg]) k

theorem meas_fix {X : Type} [MeasurableSpace X] (b : ℝ) {T J u : X → Fld dWin} (hT : Measurable T) (hJ : Measurable J) (hu : Measurable u) :
    Measurable fun x => fix b (T x) (J x) (u x) := by
  have s0 : StandardBorelSpace (Fld dWin) := LQGMetric.standardBorelSpace_distOn dWin
  have : MeasurableEq (Fld dWin) := by let := upgradeStandardBorel (Fld dWin); infer_instance
  have hg : Measurable fun x => gap (T x) (u x) :=
    ((LQGMetric.measurable_distOn_iff.1 hT) tst).sub ((LQGMetric.measurable_distOn_iff.1 hu) tst)
  exact Measurable.ite (measurableSet_eq_fun hT (meas_sg hg hu)) (meas_sg (measurable_const.sub hg) hJ) (meas_sg measurable_const hu)

/-! ## One piece -/

theorem conn_node {U : Window} {c : ℝ} {k : Fld U} {s : List ℕ} (hs : s ≠ []) (ha : P38.ActiveNode U c k s) :
    IsConnected (points (P38.nodeState U c k s).1) := by
  cases s with
  | nil => exact absurd rfl hs
  | cons i s =>
    have hi : S10.CellIndex (P38.nodeState U c k s).1 (P38.nodeLayer U c k s) i := ha.2
    have h' := (P201.cellIndex_iff _ _ _).1 hi
    show IsConnected (points (S10.cell (P38.nodeState U c k s).1 (P38.nodeLayer U c k s) i))
    rw [P201.cell_eq, P201.cel_idx h']
    exact isConnected_connectedComponentIn_iff.2 h'.1

theorem closure_node {k : Fld dWin} (h : P38.ChildClosureInside dWin 0 k) {s : List ℕ} (hs : s ≠ []) (ha : P38.ActiveNode dWin 0 k s) :
    closure (points (P38.nodeState dWin 0 k s).1) ⊆ points dWin := by
  cases s with
  | nil => exact absurd rfl hs
  | cons i s =>
    intro z hz
    have h1 : (OnePoint.some z : ST3.Sphere) ∈ closure (onSphere (P38.nodeState dWin 0 k (i :: s)).1) :=
      image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hz)
    obtain ⟨w, hw, e⟩ := P38.node_domain_subset_root dWin 0 k s |> fun hle => image_mono hle (h s i ha h1)
    rwa [← OnePoint.coe_injective e]

theorem frontier_chart {g : ℂ → ℂ} (hg : MoT.Conf g dWin dWin) {V : Set ℂ} (hV : IsOpen V) (hcl : closure V ⊆ points dWin) :
    frontier (g '' V) = g '' frontier V := by
  have hVD := subset_closure.trans hcl
  rw [(P475.conf_open hg hV hVD).frontier_eq, (P475.image_closure hg hcl).2, hV.frontier_eq, (hg.inj.mono hcl).image_sdiff_subset subset_closure]

/-- **The nested loops of a piece.** -/
theorem piece {F g : ℂ → ℂ} (hF : MoT.Conf F dWin dWin) (hg : MoT.Conf g dWin dWin) (hE : EqOn F g (points dWin)) {a : ℝ} {J u : Fld dWin}
    (hG : Good F a J) (hT : pl F J = sg a u) (hS : P475.Shift a u) {Γ : ST3.LoopCollection} (hN : S43.IsNestedReadout dWin 0 u Γ)
    (hI : P38.ChildClosureInside dWin 0 u) :
    ∃ e : {s : List ℕ // s ≠ [] ∧ S43.ActiveNode (wimg g) a (restrictField (wimg g) J) s} ≃ ST3.Occurrence Γ,
      ∀ s, points (S43.nodeState (wimg g) a (restrictField (wimg g) J) s.1).1 =
          g '' {z : ℂ | OnePoint.some z ∈ ST3.loopInterior (ST3.occurrenceLoop (e s))} ∧
        frontier (points (S43.nodeState (wimg g) a (restrictField (wimg g) J) s.1).1) =
          g '' {z : ℂ | OnePoint.some z ∈ (ST3.occurrenceLoop (e s)).trace} := by
  have hw : wimg F = wimg g := by unfold P475.wimg; rw [hE.image_eq]
  have ht := tree hF hG
  rw [hw, hT] at ht
  obtain ⟨e1, h1⟩ := ht
  let e2 : P38.ActiveIndex dWin a (sg a u) ≃ {s : List ℕ // s ≠ [] ∧ S43.ActiveNode dWin 0 u s} :=
    Equiv.subtypeEquivRight fun s => and_congr_right fun _ => (P38.s43_activeNode _ _ _ _).symm.trans (hS s).1
  obtain ⟨e3, h3⟩ := hN
  let e0 := P38.s43ActiveEquiv (wimg g) a (restrictField (wimg g) J)
  refine ⟨e0.trans (e1.symm.trans (e2.trans e3)), fun s => ?_⟩
  set r := e1.symm (e0 s) with hr
  have hrs : e1 r = e0 s := e1.apply_symm_apply _
  have hD : (P38.nodeState dWin a (sg a u) r).1 = (P38.nodeState dWin 0 u r).1 := by
    have := (hS r.1).2 (e2 r).2.2
    rw [P38.s43_nodeState, P38.s43_nodeState] at this
    exact this
  have ha : P38.ActiveNode dWin 0 u r := (P38.s43_activeNode _ _ _ _).1 (e2 r).2.2
  set D := (P38.nodeState dWin 0 u r).1 with hDd
  have hc : IsConnected (points D) := conn_node r.2.1 ha
  have hcl : closure (points D) ⊆ points dWin := closure_node hI r.2.1 ha
  have hb : Bornology.IsBounded (points D) := P465.bd.subset (subset_closure.trans hcl)
  have hP : points (S43.nodeState (wimg g) a (restrictField (wimg g) J) s.1).1 = g '' points D := by
    have k := h1 r
    rw [hrs, hD, (hE.mono (subset_closure.trans hcl)).image_eq] at k
    rw [P38.s43_nodeState]; exact k
  obtain ⟨hL, ht⟩ := h3 (e2 r)
  have ht' : (ST3.occurrenceLoop (e3 (e2 r))).trace = frontier (onSphere D) := by
    rw [ht, P38.s43_nodeState]; rfl
  show points _ = g '' {z : ℂ | OnePoint.some z ∈ ST3.loopInterior (ST3.occurrenceLoop (e3 (e2 r)))} ∧
    frontier (points _) = g '' {z : ℂ | OnePoint.some z ∈ (ST3.occurrenceLoop (e3 (e2 r))).trace}
  rw [hP, P618.loopInterior_eq hL hb hc ht', frontier_chart hg (V := points D) D.isOpen hcl]
  refine ⟨congrArg _ ?_, congrArg _ (P618.planeTrace_eq hb ht').symm⟩
  exact (preimage_image_eq _ OnePoint.coe_injective).symm

end CriticalFK.P1723
