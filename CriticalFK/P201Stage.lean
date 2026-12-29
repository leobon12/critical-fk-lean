import CriticalFK.P201Cells
import CriticalFK.P201Kernel

/-! P201: a layer `a` whose cells with a label in `Sel` and a name in `p` are filled by the layers
`g n`: the remaining open set and the mean, as measurable prescriptions. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace IGBlueprint CriticalFK.S10
open scoped Classical

namespace CriticalFK.P201

/-- A layer and one layer for every name. -/
abbrev Rec := Layer × (ℕ → Layer)

variable {U : Window} {Sel : Set ℝ} {B : ℝ} {p : ℕ → Prop}

/-- The cell `n` is filled at this stage. -/
def Act (Sel : Set ℝ) (p : ℕ → Prop) (a : Layer) (n : ℕ) : Prop := p n ∧ a.label n ∈ Sel

def clip (B x : ℝ) : ℝ := max (-B) (min B x)

theorem clip_abs (hB : 0 ≤ B) (x : ℝ) : |clip B x| ≤ B := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clip_eq {x : ℝ} (h : |x| ≤ B) : clip B x = x := by
  rw [clip, min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

theorem clip_meas : Measurable (clip B) := measurable_const.max (measurable_const.min measurable_id)

theorem ball_ix {W : Window} {n : ℕ} (h : bl n ≤ W) {z : ℂ} (hz : z ∈ bl n) :
    ix W z = ix W (ctr n) := by
  obtain ⟨h1, h2⟩ := ix_spec (h (ctr_mem n))
  refine ix_eq h1 ?_
  have e : (cmp W (ix W (ctr n)) : Set ℂ) = connectedComponentIn (W : Set ℂ) (ctr n) :=
    connectedComponentIn_eq h2
  show z ∈ (cmp W (ix W (ctr n)) : Set ℂ)
  rw [e]
  exact (bl_conn n).subset_connectedComponentIn (ctr_mem n) h hz

/-- What is left of the window after the filling. -/
def SW (U : Window) (Sel : Set ℝ) (p : ℕ → Prop) (x : Rec) : Window :=
  ⟨{z | z ∈ off U x.1 ∧ (Act Sel p x.1 (ix (off U x.1) z) → z ∉ (x.2 (ix (off U x.1) z)).trace)}, by
    refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    set i := ix (off U x.1) z with hi
    have h1 : z ∈ cel (off U x.1) i := mem_cel_ix hz.1
    by_cases hA : Act Sel p x.1 i
    · filter_upwards [(cel (off U x.1) i).isOpen.mem_nhds h1,
        (x.2 i).closed.isClosed.isOpen_compl.mem_nhds (hz.2 hA)] with w h2 h3
      obtain ⟨h4, h5, -⟩ := mem_cel.1 h2
      exact ⟨h4, fun _ => by rw [h5]; exact h3⟩
    · filter_upwards [(cel (off U x.1) i).isOpen.mem_nhds h1] with w h2
      obtain ⟨h4, h5, -⟩ := mem_cel.1 h2
      exact ⟨h4, fun h => absurd (h5 ▸ h) hA⟩⟩

theorem mem_SW {x : Rec} {z : ℂ} : z ∈ SW U Sel p x ↔ z ∈ off U x.1 ∧
    (Act Sel p x.1 (ix (off U x.1) z) → z ∉ (x.2 (ix (off U x.1) z)).trace) := Iff.rfl

theorem SW_le (x : Rec) : SW U Sel p x ≤ off U x.1 := fun _ h => h.1

/-- The mean after the filling. -/
def SM (U : Window) (Sel : Set ℝ) (B : ℝ) (p : ℕ → Prop) (x : Rec) (z : ℂ) : ℝ :=
  if z ∈ off U x.1 then
    if Act Sel p x.1 (ix (off U x.1) z) then
      clip B (layerMean (cel (off U x.1) (ix (off U x.1) z)) (x.2 (ix (off U x.1) z)) z)
    else clip B (x.1.label (ix (off U x.1) z))
  else 0

theorem SM_abs (hB : 0 ≤ B) (x : Rec) (z : ℂ) : |SM U Sel B p x z| ≤ B := by
  unfold SM; split_ifs
  · exact clip_abs hB _
  · exact clip_abs hB _
  · simpa using hB

section
variable {X : Type} [MeasurableSpace X]

theorem meas_lm0 {f : Window → Layer → ℂ → ℝ}
    (hf : Measurable fun q : (Window × Layer) × ℂ => f q.1.1 q.1.2 q.2) {V : X → Window} {A : X → Layer}
    {c : X → ℂ} (hV : Measurable V) (hA : Measurable A)
    (hc : Measurable c) : Measurable fun x => f (V x) (A x) (c x) :=
  hf.comp ((hV.prodMk hA).prodMk hc)

theorem meas_lm {V : X → Window} {A : X → Layer} {c : X → ℂ} (hV : Measurable V) (hA : Measurable A)
    (hc : Measurable c) : Measurable fun x => layerMean (V x) (A x) (c x) := by
  exact meas_lm0 meas_layerMean hV hA hc

theorem meas_ix2 {V : X → Window} {c : X → ℂ} (hV : Measurable V) (hc : Measurable c) :
    Measurable fun x => ix (V x) (c x) :=
  Measurable.comp (g := fun q : Window × ℂ => ix q.1 q.2) meas_ix (hV.prodMk hc)

theorem meas_mem3 {V : X → Window} {c : X → ℂ} (hV : Measurable V) (hc : Measurable c) :
    MeasurableSet {x | c x ∈ V x} := (hV.prodMk hc) meas_mem2

end

theorem meas_offU : Measurable fun a : Layer => off U a := meas_off.comp measurable_prodMk_left

theorem meas_act (hS : MeasurableSet Sel) (n : ℕ) : MeasurableSet {a : Layer | Act Sel p a n} := by
  by_cases h : p n
  · convert (meas_lab n) hS using 1
    ext a; exact ⟨fun h' => h'.2, fun h' => ⟨h, h'⟩⟩
  · convert MeasurableSet.empty using 1
    ext a; exact ⟨fun h' => absurd h'.1 h, fun h' => absurd h' (notMem_empty _)⟩

theorem meas_SW (hS : MeasurableSet Sel) : Measurable fun x : Rec => SW U Sel p x := by
  refine meas_win_iff fun n => ?_
  have h0 : Measurable fun x : Rec => off U x.1 := meas_offU.comp measurable_fst
  have e : {x : Rec | (bl n : Set ℂ) ⊆ points (SW U Sel p x)} =
      {x : Rec | (bl n : Set ℂ) ⊆ points (off U x.1)} ∩
        ⋂ i, ({x : Rec | ix (off U x.1) (ctr n) = i ∧ Act Sel p x.1 i ∧
          ((x.2 i).trace ∩ bl n).Nonempty})ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff]
    constructor
    · intro h
      have h1 : bl n ≤ off U x.1 := fun z hz => (h hz).1
      refine ⟨h1, fun i ⟨h2, h3, z, hz, hz'⟩ => ?_⟩
      have h4 := (h hz').2
      rw [ball_ix h1 hz', h2] at h4
      exact h4 h3 hz
    · rintro ⟨h1, h2⟩ z hz
      refine ⟨h1 hz, fun h3 h4 => ?_⟩
      rw [ball_ix h1 hz] at h3 h4
      exact h2 _ ⟨rfl, h3, z, h4, hz⟩
  rw [e]
  refine (h0 (meas_sub (bl n).isOpen)).inter (MeasurableSet.iInter fun i => MeasurableSet.compl ?_)
  have h1 : MeasurableSet {x : Rec | ix (off U x.1) (ctr n) = i} :=
    (meas_ix2 h0 measurable_const) (measurableSet_singleton i)
  have h2 : MeasurableSet {x : Rec | Act Sel p x.1 i} := measurable_fst (meas_act hS i)
  have h3 : Measurable fun x : Rec => x.2 i := (measurable_pi_apply i).comp measurable_snd
  have h4 : MeasurableSet {x : Rec | ((x.2 i).trace ∩ bl n).Nonempty} := h3 (meas_hit (bl n).isOpen)
  exact h1.inter (h2.inter h4)

theorem meas_SM (hS : MeasurableSet Sel) :
    Measurable fun q : Rec × ℂ => SM U Sel B p q.1 q.2 := by
  have h00 : Measurable fun q : Rec × ℂ => q.1.1 := measurable_fst.comp measurable_fst
  have h0 : Measurable fun q : Rec × ℂ => off U q.1.1 := meas_offU.comp h00
  have hi : Measurable fun q : Rec × ℂ => ix (off U q.1.1) q.2 := meas_ix2 h0 measurable_snd
  have hd : ∀ i, Measurable fun q : Rec × ℂ => if Act Sel p q.1.1 i then
      clip B (layerMean (cel (off U q.1.1) i) (q.1.2 i) q.2) else clip B (q.1.1.label i) := fun i => by
    have h1 : MeasurableSet {q : Rec × ℂ | Act Sel p q.1.1 i} := h00 (meas_act hS i)
    have h2 : Measurable fun q : Rec × ℂ => q.1.2 i :=
      (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
    have h3 : Measurable fun q : Rec × ℂ => cel (off U q.1.1) i := (meas_cel i).comp h0
    have h4 : Measurable fun q : Rec × ℂ => q.1.1.label i := (meas_lab i).comp h00
    exact Measurable.ite h1 (clip_meas.comp (meas_lm h3 h2 measurable_snd)) (clip_meas.comp h4)
  have h5 : MeasurableSet {q : Rec × ℂ | q.2 ∈ off U q.1.1} := meas_mem3 h0 measurable_snd
  exact Measurable.ite h5 (meas_diag hi hd) measurable_const

theorem meas_int {X : Type} [MeasurableSpace X] {f : X × ℂ → ℝ} (hf : Measurable f) (φ : Test U) :
    Measurable fun x => ∫ z, f (x, z) * φ z :=
  ((hf.mul (φ.continuous.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable

theorem presc_stage (hU : Bornology.IsBounded (points U)) (hS : MeasurableSet Sel) (hB : 0 ≤ B) :
    Presc U B (SM U Sel B p) (SW U Sel p) where
  mz x := (meas_SM hS).comp measurable_prodMk_left
  bd := SM_abs hB
  le x := (SW_le x).trans (off_le _ _)
  mm φ := meas_int (meas_SM hS) φ
  mg φ := by
    refine meas_eq ((meas_gv hU φ).comp (meas_SW (U := U) (p := p) hS)) fun x => ?_
    show _ = gv ((SW U Sel p x ⊓ U : Window) : Set ℂ) φ
    rw [inf_eq_left.2 ((SW_le x).trans (off_le _ _))]

/-- The case without filling: the layer itself. -/
theorem presc_layer (hU : Bornology.IsBounded (points U)) (hB : 0 ≤ B) :
    Presc U B (fun (a : Layer) z => clip B (layerMean U a z)) (fun a => off U a) where
  mz a := clip_meas.comp (meas_lm measurable_const measurable_const measurable_id)
  bd a z := clip_abs hB _
  le a := off_le _ _
  mm φ := meas_int (f := fun q : Layer × ℂ => clip B (layerMean U q.1 q.2)) (clip_meas.comp
    (meas_lm measurable_const measurable_fst measurable_snd)) φ
  mg φ := by
    refine meas_eq ((meas_gv hU φ).comp (meas_offU (U := U))) fun a => ?_
    show _ = gv ((off U a ⊓ U : Window) : Set ℂ) φ
    rw [inf_eq_left.2 (off_le _ _)]

end CriticalFK.P201
