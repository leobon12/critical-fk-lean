import CriticalFK.P1153Rank
import CriticalFK.P873Node

/-! P1153: at one sample, the detached disk of a large step has a small number among the
children, and it determines the step. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1153
open S08 I01

section
variable {k : ℕ} {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)}

theorem child_length {e} (he : e ∈ callerTrace x c) :
    (∀ s j, e.step = .bridge s j → j = e.child.filling.1) ∧
    ∀ s runs, e.step = .face s runs → runs.sum = e.child.filling.1 := by
  obtain ⟨z, -, -, -, -, h⟩ := P505.callerTrace_certificate x c he
  rcases e with ⟨s, ins, C, E⟩
  rcases s with ⟨s, j⟩ | ⟨s, runs⟩ <;> cases ins <;> try contradiction
  · exact ⟨fun _ _ h' => by cases h'; exact h.2.2.1, fun _ _ h' => (by cases h')⟩
  · exact ⟨fun _ _ h' => (by cases h'), fun _ _ h' => by cases h'; exact h.2.2.1.2.1⟩

/-- Size of the step and length of the child. -/
theorem child_size {e} (he : e ∈ callerTrace x c) {δ : ℝ} (hδ : 0 ≤ δ)
    (hr : ∀ side runs, e.step = .face side runs → |(runs.length : ℝ) - runs.sum| < δ) :
    (e.child.filling.1 : ℝ) ≤ stepSize e.step ∧ (stepSize e.step : ℝ) - δ ≤ e.child.filling.1 := by
  obtain ⟨h1, h2⟩ := child_length he
  cases hs : e.step with
  | bridge s j =>
    rw [← h1 s j hs]
    exact ⟨le_rfl, by simp only [stepSize]; linarith⟩
  | face s runs =>
    have h3 := abs_lt.mp (hr s runs hs)
    rw [← h2 s runs hs]
    simp only [stepSize, Nat.cast_max]
    refine ⟨le_max_right _ _, ?_⟩
    have := max_le (show (runs.length : ℝ) ≤ runs.sum + δ by linarith)
      (show (runs.sum : ℝ) ≤ runs.sum + δ by linarith)
    linarith

/-- Detached disks of different steps are different. -/
theorem step_unique {i i' : ℕ} {e e'} (h : (callerTrace x c)[i]? = some e)
    (h' : (callerTrace x c)[i']? = some e') (hd : 0 < e.child.filling.1)
    (he : detachedCaller x c e = detachedCaller x c e') : i = i' := by
  have hdisk : e.child = e'.child := by
    rw [← P505.detachedCaller_disk x c e, he, P505.detachedCaller_disk]
  have hp : (callerTrace x c).Pairwise fun a b => Disjoint (P913.rg a.child) (P913.rg b.child) := by
    unfold callerTrace
    split
    · exact List.Pairwise.nil
    · exact (P913.trace_split _ _).1
  obtain ⟨hi, hi'⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨hj, hj'⟩ := List.getElem?_eq_some_iff.mp h'
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := List.pairwise_iff_getElem.mp hp i i' hi hj hlt
    rw [hi', hj'] at this
    exact P874.key_ne_of_disjoint hd this (by rw [hdisk])
  · have := List.pairwise_iff_getElem.mp hp i' i hj hi hlt
    rw [hi', hj'] at this
    exact P874.key_ne_of_disjoint hd this.symm (by rw [hdisk])

theorem children_sorted (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) {i i' : ℕ}
    (hii : i' ≤ i) {d d'}
    (h : (callerChildren x c)[i]? = some d) (h' : (callerChildren x c)[i']? = some d') :
    d.disk.filling.1 ≤ d'.disk.filling.1 := by
  rcases hii.eq_or_lt with rfl | hlt
  · rw [h] at h'; cases h'; exact le_rfl
  have hp : (callerChildren x c).Pairwise fun a b =>
      decide (a.disk.filling.1 ≥ b.disk.filling.1) = true :=
    List.pairwise_mergeSort (fun a b c h1 h2 => by
      simp only [decide_eq_true_eq] at h1 h2 ⊢; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _
  obtain ⟨hi, hi'⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨hj, hj'⟩ := List.getElem?_eq_some_iff.mp h'
  have := List.pairwise_iff_getElem.mp hp i' i hj hi hlt
  rw [hi', hj', decide_eq_true_eq] at this
  exact this
end

variable {x : PalmSample} {a : S12.Address} {P : ℝ} {g : ℝ≥0 → ℝ} {K : ℝ≥0} {ε : ℝ}
  {R : ℕ → ℝ≥0 → Prop}

/-- The number of the child is bounded by the number of jumps above a level. -/
theorem child_rank (M : Matched x a P g K ε R) (hP : 0 < P) {c} (hc : finiteCaller x a = some c)
    {δ m : ℝ} (hδ : 0 ≤ δ) (hm : 0 < m)
    (hr : ∀ e ∈ requestTrace x a, ∀ side runs, e.step = .face side runs →
      |(runs.length : ℝ) - runs.sum| < δ * P)
    {N : Finset ℝ≥0} (hN : ∀ τ ≤ K, m - ε ≤ |g τ| → τ ∈ N) {i₀ : ℕ} {e}
    (he : (requestTrace x a)[i₀]? = some e) (hbig : (m + δ) * P ≤ stepSize e.step) :
    ∃ i ≤ N.card, finiteCaller x (P873.child a i) = some (detachedCaller x.2.1 c e) := by
  have htr : requestTrace x a = callerTrace x.2.1 c := by simp [requestTrace, hc]
  have hem : e ∈ callerTrace x.2.1 c := htr ▸ List.mem_of_getElem? he
  have hdm : m * P ≤ e.child.filling.1 := by
    have := (child_size hem (by positivity) (hr e (List.mem_of_getElem? he))).2
    linarith
  have hmem : detachedCaller x.2.1 c e ∈ callerChildren x.2.1 c := by
    rw [callerChildren, List.mem_mergeSort]
    exact List.mem_append_left _ (List.mem_map_of_mem hem)
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hmem
  refine ⟨i, ?_, by rw [P873.finiteCaller_child, hc]; exact hi⟩
  have hilt := (List.getElem?_eq_some_iff.mp hi).1
  -- every child up to `i` is the survivor or comes from a jump in `N`
  let F : Option ℝ≥0 → Option (FanCaller (ST1.representative x.2.1.1.1)) := fun o =>
    match o with
    | none => terminalCaller x.2.1 c
    | some τ => if h : ∃ n, R n τ then ((requestTrace x a)[h.choose]?).map (detachedCaller x.2.1 c)
        else none
  have hsub : (Finset.range (i + 1)).image (fun n => (callerChildren x.2.1 c)[n]?) ⊆
      (Finset.insertNone N).image F := by
    intro o ho
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ho
    have hni : n ≤ i := by have := Finset.mem_range.mp hn; omega
    have hd := List.getElem?_eq_getElem (hni.trans_lt hilt)
    have hbd := children_sorted x.2.1 c hni hi hd
    rw [hd, Finset.mem_image]
    set d := (callerChildren x.2.1 c)[n]
    have hdm' : d ∈ callerChildren x.2.1 c := List.mem_of_getElem? hd
    rw [callerChildren, List.mem_mergeSort] at hdm'
    rcases List.mem_append.mp hdm' with h | h
    · obtain ⟨e', he', hd'⟩ := List.mem_map.mp h
      rw [← htr] at he'
      obtain ⟨n', hn'⟩ := List.getElem?_of_mem he'
      obtain ⟨τ, hτ⟩ := M.all n' (List.getElem?_eq_some_iff.mp hn').1
      refine ⟨some τ, ?_, ?_⟩
      · rw [Finset.some_mem_insertNone]
        refine hN τ (M.dom hτ).2 ?_
        have h1 := (child_size (htr ▸ he') (by positivity : 0 ≤ δ * P) (hr e' he')).1
        rw [← hd', P505.detachedCaller_disk, P505.detachedCaller_disk] at hbd
        have h2 : (e.child.filling.1 : ℝ) ≤ e'.child.filling.1 := by exact_mod_cast hbd
        have h3 : m ≤ (stepSize e'.step : ℝ) / P := (le_div_iff₀ hP).mpr (by linarith)
        have h4 := abs_le.mp (M.size hτ hn')
        linarith
      · have hex : ∃ n, R n τ := ⟨n', hτ⟩
        simp only [F, dite_eq_left hex]
        rw [M.right hex.choose_spec hτ, hn', Option.map_some, hd']
    · exact ⟨none, Finset.none_mem_insertNone, Option.mem_toList.mp h⟩
  have hinj : InjOn (fun n => (callerChildren x.2.1 c)[n]?) (↑(Finset.range (i + 1)) : Set ℕ) := by
    intro n hn n' hn' h
    have hn : n ≤ i := by have := Finset.mem_range.mp (Finset.mem_coe.mp hn); omega
    have hn' : n' ≤ i := by have := Finset.mem_range.mp (Finset.mem_coe.mp hn'); omega
    have hd := List.getElem?_eq_getElem (hn.trans_lt hilt)
    have hd' : (callerChildren x.2.1 c)[n']? = some _ := h.symm.trans hd
    have hpos := children_sorted x.2.1 c hn hi hd
    rw [P505.detachedCaller_disk] at hpos
    have h0 : 0 < e.child.filling.1 := by
      have : (0:ℝ) < e.child.filling.1 := (mul_pos hm hP).trans_le hdm
      exact_mod_cast this
    by_contra hne
    exact P874.key_ne_of_disjoint (h0.trans_le hpos) (P913.children_apart hne hd hd') rfl
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_range] at h1
  have h2 := h1.trans Finset.card_image_le
  rw [Finset.card_insertNone] at h2
  omega

end CriticalFK.P1153
