import CriticalFK.P1228Model

/-! P1228: for a fixed root disk and fixed other seeds the child tapes are fresh given the rich record.
The jitters are kept fixed; then the shown numbers are functions of refined tags of the slots. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1228
open I01 S48 P657 P842 P656 P956 P909

variable {D : S08.Filling} (J : JoinedDisk D.1 D.2) (w : Window) (u : Seeds)

/-- Tag of a slot: 0 if an inherited child with a plan keeps it, else the slot itself. -/
def hid (tr : List (Ev J)) (n : ℕ) (a : Fin (n+1)) : ℕ :=
  if ∃ i ∈ Is J w tr, a ∈ Qs J w u tr n i then 0 else a + 1

abbrev Tag := (ℕ × Bool × Bool) × ℕ

def gR (tr : List (Ev J)) (o : Option ℕ) (n : ℕ) (a : Fin (n+1)) : Tag :=
  (gT J w u tr o n a, hid J w u tr n a)

variable {J w u} {tr : List (Ev J)} {o : Option ℕ}

theorem classR_iff (h : Sep J w u tr o) {n i : ℕ} (hi : i ∈ Is J w tr) (a : Fin (n+1))
    (ha : a ∈ Qs J w u tr n i) (b : Fin (n+1)) :
    b ∈ Qs J w u tr n i ↔ gR J w u tr o n b = gR J w u tr o n a := by
  have h0 : ∀ c ∈ Qs J w u tr n i, hid J w u tr n c = 0 := fun c hc => ite_eq_left ⟨i, hi, hc⟩
  constructor
  · intro hb
    exact Prod.ext ((class_iff h hi a ha b).1 hb) ((h0 b hb).trans (h0 a ha).symm)
  · intro hb
    exact (class_iff h hi a ha b).2 (congrArg Prod.fst hb)

/-- The board of a kept slot shows only the child. -/
theorem board_kept (h : Sep J w u tr o) {n i : ℕ} (hi : i ∈ Is J w tr) {a : Fin (n+1)}
    (ha : a ∈ Qs J w u tr n i) (x : ℝ) :
    boardT J w tr (some (lab J w u a)) x = ((gT J w u tr o n a).1, 0) := by
  obtain ⟨ev, he, hk⟩ := ha
  have hb := (kept_mem J w hk).2
  have h1 : {i | ∃ i' ev t, i = i' + 1 ∧ tr[i']? = some ev ∧ some (lab J w u a) = some t ∧
      t ∈ kept J w ev} = {i + 1} := by
    ext k
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨i', ev', t', rfl, hi', hh, ht'⟩
      cases hh
      by_contra hne
      exact h.2 i i' ev ev' (by omega) he hi' _ hb (kept_mem J w ht').2
    · rintro rfl; exact ⟨i, ev, _, rfl, he, rfl, hk⟩
  have h2 : (gT J w u tr o n a).1 = i + 1 := coarse_mem h he hb
  rw [h2]
  unfold boardT
  rw [h1, csInf_singleton]
  simp

variable (J w u tr o)

/-- One entry of the board, read from the tag and the jitter. -/
def shown (n : ℕ) (g : Tag) (r : ℝ) : ℕ × ℝ :=
  if g.2 = 0 then (g.1.1, 0) else boardT J w tr (some (lab J w u (g.2 - 1))) (cell n (g.2 - 1) r)

def richO (T : ℕ → ℕ × ℝ) : Rich × (ℕ → S08.Filling) :=
  ((((frameAt (startCaller J u w).disk.boundary (startCaller J u w).sourceIndex
      ((startCaller J u w).disk.boundary.idxOf (o.getD (startCaller J u w).active))).lengths,
    tr.map (·.step)), sourceSeed u J.interior.key, T), fillT J tr)

theorem richO_measurable : Measurable (richO J w u tr o) :=
  (measurable_const.prodMk (measurable_const.prodMk measurable_id)).prodMk measurable_const

variable {J w u tr o}

theorem shown_eq (h : Sep J w u tr o) (n : ℕ) (a : Fin (n+1)) (r : ℝ) :
    shown J w u tr n (gR J w u tr o n a) r = boardT J w tr (some (lab J w u a)) (cell n a r) := by
  unfold shown gR hid
  by_cases hc : ∃ i ∈ Is J w tr, a ∈ Qs J w u tr n i
  · obtain ⟨i, hi, ha⟩ := id hc
    simp only [ite_eq_left hc, ite_true]
    exact (board_kept h hi ha _).symm
  · simp only [ite_eq_right hc]
    simp

theorem rich_ov {n : ℕ} (hn : D.1 = n + 1) (hs : Sep J w u tr o) (v : ℕ → Fin (n+1)) (r : ℕ → ℝ)
    (h : Target J w u o (lst n v r)) : richT J w (ov J.interior.key u (lst n v r)) tr =
      richO J w u tr o fun j => shown J w u tr n (gR J w u tr o n (v j)) (r j) := by
  unfold Target at h
  have hv : ∀ j, slot (n+1) (lst n v r j) = v j := fun j => slot_of_cell (v j).2 (r j)
  simp only [richT, richO, start_ov, callerSplit, h, ov_source, ov_target,
    targetAt_ov J w u (by omega : 0 < D.1), hn, hv, shown_eq hs]
  rfl

variable (J w u)

/-- One target: the lists of the children are free of the rich record. -/
theorem list_law (hl : SharedListLaw) (hD : 0 < D.1) (hJ : joinedDisk D.2 = some J)
    (hr : Measurable (rootRecord w)) (o : Option ℕ)
    {B : Set (Rich × (ℕ → S08.Filling))} (hB : MeasurableSet B)
    {C : Set (ℕ → ℕ → ℕ)} (hC : MeasurableSet C) :
    listLaw {τ | (Target J w u o τ ∧ richT J w (ov J.interior.key u τ) (trO J w u o) ∈ B) ∧
        streams J w (ov J.interior.key u τ) (trO J w u o) ∈ C} =
      listLaw {τ | Target J w u o τ ∧ richT J w (ov J.interior.key u τ) (trO J w u o) ∈ B} *
        (Measure.infinitePi fun i => planLaw (plans J w (trO J w u o) i)) C := by
  by_cases hne : ∃ τ, Target J w u o τ
  swap
  · have h0 : ∀ τ, ¬ Target J w u o τ := fun τ h => hne ⟨τ, h⟩
    simp [h0]
  obtain ⟨τ₀, h0⟩ := hne
  have hsep := sep_of_target J w u hD h0
  have hS1 : MeasurableSet {τ | Target J w u o τ ∧
      richT J w (ov J.interior.key u τ) (trO J w u o) ∈ B} :=
    (target_measurable J w u hD o).inter
      (((richT_measurable J w hJ hr _).comp (ov_right J u)) hB)
  have hS2 : MeasurableSet {τ | (Target J w u o τ ∧
      richT J w (ov J.interior.key u τ) (trO J w u o) ∈ B) ∧
      streams J w (ov J.interior.key u τ) (trO J w u o) ∈ C} :=
    hS1.inter (((streams_measurable J w _).comp (ov_right J u)) hC)
  obtain ⟨n, hn⟩ : ∃ n, D.1 = n + 1 := ⟨D.1 - 1, by omega⟩
  have := slotLaw_prob n
  rw [list_split n hS1, list_split n hS2, ← lintegral_mul_const _ (by
    have h := measurable_measure_prodMk_right (μ := Measure.infinitePi fun _ : ℕ => slotLaw n)
      (lst_measurable n hS1)
    exact h)]
  refine lintegral_congr fun r => ?_
  simp only [mem_ofPred_eq]
  generalize htr : trO J w u o = tr at hsep ⊢
  let c : ℕ → Fin (n+1) := fun _ => 0
  let R : (ℕ → Tag) → Rich × (ℕ → S08.Filling) := fun G =>
    richO J w u tr o fun j => shown J w u tr n (G j) (r j)
  have hR : Measurable R := (richO_measurable J w u tr o).comp (measurable_pi_iff.2 fun j =>
    (measurable_of_countable fun g : Tag => shown J w u tr n g (r j)).comp (measurable_pi_apply j))
  let BO : Set (ℕ → Tag) := {G | TargetTag o fun j => (G j).1} ∩ R ⁻¹' B
  have hBO : MeasurableSet BO := ((measurable_pi_iff.2 fun j =>
    measurable_fst.comp (measurable_pi_apply j) : Measurable fun (G : ℕ → Tag) j => (G j).1)
      (targetTag_measurable o)).inter (hR hB)
  let F : (ℕ → ℕ → Fin (n+1)) → ℕ → ℕ → ℕ := fun y i m =>
    if i ∈ Is J w tr then num J w u tr i (y i m) else 0
  have hF : Measurable F := by
    refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun m => ?_
    by_cases hi : i ∈ Is J w tr
    · simp only [F, ite_eq_left hi]
      exact (Measurable.of_discrete (f := fun a : Fin (n+1) => num J w u tr i a)).comp
        ((measurable_pi_apply m).comp (measurable_pi_apply i))
    · simp only [F, ite_eq_right hi]; exact measurable_const
  have hB1 : ∀ v, (Target J w u o (lst n v r) ∧
      richT J w (ov J.interior.key u (lst n v r)) tr ∈ B) ↔
      (fun j => gR J w u tr o n (v j)) ∈ BO := by
    intro v
    have ht := target_tag J w u hn tr o (lst n v r)
    rw [slots_lst] at ht
    simp only [BO, mem_inter_iff, mem_ofPred_eq, mem_preimage, gR, ← ht]
    refine and_congr_right fun h => ?_
    rw [rich_ov hn hsep v r h]
    rfl
  obtain ⟨hm1, hm2, hcl⟩ := class_law hl (slotLaw n) (fun a => by rw [slotLaw_singleton]; simp)
    (gR J w u tr o n) (Is J w tr) (Qs J w u tr n) (fun i hi => class_nonempty hn hi)
    (fun i hi => classR_iff hsep hi) (fun i _ j _ hij => class_disjoint hsep hij) c hBO (hF hC)
  rw [← Measure.map_apply hF hC, pushed_law hn] at hcl
  convert hcl using 2
  · congr 1
    ext v
    simp only [mem_ofPred_eq, mem_preimage, hB1]
    refine and_congr_right fun _ => ?_
    have hv : ∀ j, (⟨slot (n+1) (lst n v r j), slot_lt n.succ_pos _⟩ : Fin (n+1)) = v j :=
      fun j => congrFun (slots_lst n v r) j
    rw [streams_ov hn (lst n v r) c]
    simp only [hv]
    rfl
  · congr 1
    ext v
    simp only [mem_ofPred_eq, hB1]

end CriticalFK.P1228

#print axioms CriticalFK.P1228.list_law
