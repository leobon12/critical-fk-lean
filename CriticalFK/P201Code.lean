import CriticalFK.P201Good

/-! P201: Borel codes of windows and of layers; the normal form of a layer (labels zero away from
the names of the cells); a coupling may be brought to normal form. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace IGBlueprint CriticalFK.S10
open scoped Classical

namespace CriticalFK.P201

/-- The code of a window: the members of the basis which it contains. -/
def cw (W : Window) : ℕ → Bool := fun n => decide ((bl n : Set ℂ) ⊆ points W)

/-- The window of a code. -/
def dw (s : ℕ → Bool) : Window := ⨆ n : {n : ℕ // s n = true}, bl n.1

theorem mem_dw {s : ℕ → Bool} {z : ℂ} : z ∈ dw s ↔ ∃ n, s n = true ∧ z ∈ bl n := by
  unfold dw; rw [Opens.mem_iSup]; simp

theorem dw_cw (W : Window) : dw (cw W) = W := by
  ext z
  show z ∈ dw (cw W) ↔ z ∈ W
  rw [mem_dw]
  constructor
  · rintro ⟨n, h1, h2⟩; exact of_decide_eq_true h1 h2
  · intro hz
    obtain ⟨n, h1, h2⟩ := exists_bl W.isOpen hz
    exact ⟨n, decide_eq_true h2, h1⟩

theorem meas_dec {X : Type} [MeasurableSpace X] {p : X → Prop} (h : MeasurableSet {x | p x}) :
    Measurable fun x => decide (p x) := by
  refine measurable_to_bool ?_
  have : (fun x => decide (p x)) ⁻¹' {true} = {x | p x} := by ext x; simp
  rw [this]; exact h

theorem meas_cw : Measurable cw :=
  measurable_pi_iff.2 fun n => meas_dec (meas_sub (bl n).isOpen)

theorem meas_cpt_iff {X : Type} [MeasurableSpace X] {f : X → Window}
    (h : ∀ K : Set ℂ, IsCompact K → MeasurableSet {x | K ⊆ points (f x)}) : Measurable f := by
  refine meas_win_iff fun n => ?_
  obtain ⟨K, hK, hKn⟩ : ∃ K : ℕ → Set ℂ, (∀ k, IsCompact (K k)) ∧ ⋃ k, K k = (bl n : Set ℂ) := by
    obtain ⟨K, h1, h2, h3⟩ := (bl n).isOpen.exists_iUnion_isClosed
    refine ⟨fun k => K k, fun k => Metric.isCompact_of_isClosed_isBounded (h1 k)
      ((bl_bdd n).subset (h2 k)), h3.1⟩
  have e : {x | (bl n : Set ℂ) ⊆ points (f x)} = ⋂ k, {x | K k ⊆ points (f x)} := by
    ext x; simp only [← hKn, iUnion_subset_iff, mem_ofPred_eq, mem_iInter]
  rw [e]
  exact MeasurableSet.iInter fun k => h _ (hK k)

theorem meas_dw : Measurable dw := by
  refine meas_cpt_iff fun K hK => ?_
  have e : {s | K ⊆ points (dw s)} =
      ⋃ t : {t : Finset ℕ // K ⊆ fu t}, ⋂ n ∈ t.1, {s : ℕ → Bool | s n = true} := by
    ext s
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, Subtype.exists, exists_prop]
    constructor
    · intro h
      obtain ⟨t, ht⟩ := hK.elim_finite_subcover
        (fun n : {n : ℕ // s n = true} => (bl n.1 : Set ℂ)) (fun n => (bl n.1).isOpen) (fun z hz => by
          obtain ⟨n, h1, h2⟩ := mem_dw.1 (h hz)
          exact mem_iUnion.2 ⟨⟨n, h1⟩, h2⟩)
      refine ⟨t.image Subtype.val, fun z hz => mem_fu.2 ?_, fun n hn => ?_⟩
      · obtain ⟨n, hn, h2⟩ := mem_iUnion₂.1 (ht hz)
        exact ⟨n.1, Finset.mem_image_of_mem _ hn, h2⟩
      · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
        exact m.2
    · rintro ⟨t, h1, h2⟩ z hz
      obtain ⟨n, hn, h3⟩ := mem_fu.1 (h1 hz)
      exact mem_dw.2 ⟨n, h2 n hn, h3⟩
  rw [e]
  refine MeasurableSet.iUnion fun t => Finset.measurableSet_biInter _ fun n _ => ?_
  exact (measurable_pi_apply (X := fun _ : ℕ => Bool) n) (measurableSet_singleton true)

/-! ### Layers -/

abbrev LCode := (ℕ → Bool) × (ℕ → ℝ)

/-- The complement of the trace as a window. -/
def cotr (A : Layer) : Window := ⟨A.traceᶜ, A.closed.isClosed.isOpen_compl⟩

def cl (A : Layer) : LCode := (cw (cotr A), A.label)

def dl (y : LCode) : Layer := ⟨⟨(dw y.1 : Set ℂ)ᶜ, (dw y.1).isOpen.isClosed_compl⟩, y.2⟩

theorem layer_ext {A B : Layer} (h1 : A.trace = B.trace) (h2 : A.label = B.label) : A = B := by
  cases A; cases B
  congr
  exact SetLike.coe_injective h1

theorem dl_cl (A : Layer) : dl (cl A) = A := by
  refine layer_ext ?_ rfl
  show (dw (cw (cotr A)) : Set ℂ)ᶜ = A.trace
  rw [dw_cw]; exact compl_compl _

theorem cotr_eq (A : Layer) : cotr A = off ⊤ A := by
  ext z; exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩

theorem meas_cotr : Measurable cotr := by
  have : cotr = fun A => off ⊤ A := funext cotr_eq
  rw [this]
  have h := meas_off.comp (measurable_const.prodMk measurable_id : Measurable fun A : Layer => ((⊤ : Window), A))
  exact h

theorem meas_cl : Measurable cl := (meas_cw.comp meas_cotr).prodMk meas_label

theorem meas_dl : Measurable dl := by
  refine meas_layer (fun n => ?_) fun n => (measurable_pi_apply n).comp measurable_snd
  have e : {y : LCode | ((dl y).trace ∩ bl n).Nonempty} =
      (Prod.fst ⁻¹' (dw ⁻¹' {V : Window | (bl n : Set ℂ) ⊆ points V}))ᶜ := by
    ext y
    show ((dw y.1 : Set ℂ)ᶜ ∩ bl n).Nonempty ↔ ¬ (bl n : Set ℂ) ⊆ dw y.1
    rw [not_subset]
    exact ⟨fun ⟨z, h1, h2⟩ => ⟨z, h2, h1⟩, fun ⟨z, h1, h2⟩ => ⟨z, h2, h1⟩⟩
  rw [e]
  exact (measurable_fst (meas_dw (meas_sub (bl n).isOpen))).compl

/-! ### Normal form -/

/-- Labels are zero away from the names of the cells. -/
def nrm (U : Window) (A : Layer) : Layer := ⟨A.closed, fun n => if CellIndex U A n then A.label n else 0⟩

variable {U : Window} {A B : Layer}

theorem nrm_trace : (nrm U A).trace = A.trace := rfl

theorem off_nrm : off U (nrm U A) = off U A := rfl

theorem nrm_label {n : ℕ} (h : CellIndex U A n) : (nrm U A).label n = A.label n := ite_eq_left h

theorem cellIndex_congr (h : A.trace = B.trace) (n : ℕ) : CellIndex U A n ↔ CellIndex U B n := by
  rw [cellIndex_iff, cellIndex_iff]
  have : off U A = off U B := by
    ext z; show z ∈ U ∧ z ∉ A.trace ↔ z ∈ U ∧ z ∉ B.trace; rw [h]
  rw [this]

theorem nrm_eq (h1 : A.trace = B.trace) (h2 : ∀ n, CellIndex U A n → A.label n = B.label n) :
    nrm U A = nrm U B := by
  refine layer_ext h1 (funext fun n => ?_)
  show (if CellIndex U A n then A.label n else 0) = if CellIndex U B n then B.label n else 0
  by_cases h : CellIndex U A n
  · rw [ite_eq_left h, ite_eq_left ((cellIndex_congr h1 n).1 h), h2 n h]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((cellIndex_congr h1 n).2 h')]

theorem nrm_nrm : nrm U (nrm U A) = nrm U A :=
  nrm_eq (nrm_trace) fun _ hn => nrm_label ((cellIndex_congr nrm_trace _).1 hn)

theorem nrm_mean (z : ℂ) : layerMean U (nrm U A) z = layerMean U A z := by
  rw [layerMean_eq, layerMean_eq, off_nrm]
  by_cases h : z ∈ off U A
  · rw [ite_eq_left h, ite_eq_left h, nrm_label ((cellIndex_iff _ _ _).2 (ix_spec h).1)]
  · rw [ite_eq_right h, ite_eq_right h]

theorem meas_nrm : Measurable fun q : Window × Layer => nrm q.1 q.2 := by
  refine meas_layer (fun n => measurable_snd (meas_hit (bl n).isOpen)) fun n => ?_
  refine Measurable.ite ?_ ((meas_lab n).comp measurable_snd) measurable_const
  exact meas_off (meas_idx n)

end CriticalFK.P201
