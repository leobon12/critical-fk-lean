import CriticalFK.P1153Match

/-! P1153: at one sample with a matching, `jumpIndices` lists the large jumps of the limit. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1153
open S08 I01

/-- `J` is the set of jumps above `κ`, and no jump is nearer than `ε` to `κ`. -/
structure Sep (g : ℝ≥0 → ℝ) (K : ℝ≥0) (κ : ℝ) (J : Finset ℝ≥0) (ε : ℝ) : Prop where
  mem : ∀ τ, τ ∈ J ↔ τ ≤ K ∧ κ < |g τ|
  gap : ∀ τ ≤ K, ε < abs (|g τ| - κ)
  small : ε < κ

/-- Rank of a jump among the earlier ones of its kind. -/
def rk (g : ℝ≥0 → ℝ) (J : Finset ℝ≥0) (τ : ℝ≥0) : ℕ :=
  (J.filter fun σ => σ < τ ∧ decide (0 < g σ) = decide (0 < g τ)).card

theorem rk_inj {g : ℝ≥0 → ℝ} {J : Finset ℝ≥0} {τ τ' : ℝ≥0} (h : τ ∈ J) (h' : τ' ∈ J)
    (hk : decide (0 < g τ) = decide (0 < g τ')) (hr : rk g J τ = rk g J τ') : τ = τ' := by
  have key : ∀ {σ σ' : ℝ≥0}, σ ∈ J → decide (0 < g σ) = decide (0 < g σ') → σ < σ' →
      rk g J σ < rk g J σ' := by
    intro σ σ' hs hk hlt
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun u hu => ?_, fun he => ?_⟩)
    · obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨h1, h2.trans hlt, h3.trans hk⟩
    · have : σ ∈ J.filter fun u => u < σ ∧ decide (0 < g u) = decide (0 < g σ) := by
        rw [he]; exact Finset.mem_filter.mpr ⟨hs, hlt, hk⟩
      exact lt_irrefl _ (Finset.mem_filter.mp this).2.1
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact absurd hr (key h hk h1).ne
  · exact absurd hr (key h' hk.symm h1).ne'

theorem filter_range_get (q : ℕ → Bool) {n i : ℕ} (hi : i < n) (hq : q i = true) :
    ((List.range n).filter q)[((List.range i).filter q).length]? = some i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = i + 1 + m := ⟨n - (i + 1), by omega⟩
  rw [List.range_add, List.filter_append, List.range_succ, List.filter_append]
  simp [hq]

variable {x : PalmSample} {a : S12.Address} {P : ℝ} {g : ℝ≥0 → ℝ} {K : ℝ≥0} {ε : ℝ}
  {R : ℕ → ℝ≥0 → Prop} {κ : ℚ} {J : Finset ℝ≥0}

theorem big_iff (M : Matched x a P g K ε R) (S : Sep g K κ J ε) (hP : 0 < P) {i τ e}
    (h : R i τ) (he : (requestTrace x a)[i]? = some e) :
    (κ : ℝ) * P < stepSize e.step ↔ τ ∈ J := by
  have h1 := abs_le.mp (M.size h he)
  have h2 := S.gap τ (M.dom h).2
  rw [S.mem, and_iff_right (M.dom h).2, ← lt_div_iff₀ hP]
  rcases lt_abs.mp h2 with h3 | h3 <;> constructor <;> intro h4 <;> linarith

/-- Distance of all sizes from the cutoff. -/
theorem size_gap (M : Matched x a P g K ε R) {η : ℝ} (hη : ∀ τ ≤ K, η + ε ≤ abs (|g τ| - κ))
    {i : ℕ} {e} (he : (requestTrace x a)[i]? = some e) :
    η ≤ abs ((stepSize e.step : ℝ) / P - κ) := by
  obtain ⟨τ, h⟩ := M.all i (List.getElem?_eq_some_iff.mp he).1
  have h1 := M.size h he
  have h2 := hη τ (M.dom h).2
  have h3 := abs_sub_le (|g τ|) ((stepSize e.step : ℝ) / P) κ
  rw [abs_sub_comm (|g τ|) ((stepSize e.step : ℝ) / P)] at h3
  linarith

theorem mem_jumps (M : Matched x a P g K ε R) (S : Sep g K κ J ε) (hP : 0 < P) {i τ} {f : Bool}
    (h : R i τ) : i ∈ jumpIndices x a P κ f ↔ τ ∈ J ∧ decide (0 < g τ) = f := by
  have hi := (M.dom h).1
  have he := List.getElem?_eq_getElem hi
  have h1 := big_iff M S hP h he
  have h2 : τ ∈ J → isFace (requestTrace x a)[i].step = decide (0 < g τ) := fun hJ =>
    M.kind h he (S.small.trans ((S.mem τ).mp hJ).2)
  unfold jumpIndices
  rw [List.mem_filter, he, Option.map_some, List.mem_range, and_iff_right hi, ← h1]
  rw [← h1] at h2
  cases hs : (requestTrace x a)[i].step <;> rw [hs] at h2 <;> simp only [stepSize, isFace] at h2 ⊢ <;>
    cases f <;> simp at h2 ⊢ <;> tauto

theorem jump_rank (M : Matched x a P g K ε R) (S : Sep g K κ J ε) (hP : 0 < P) {i τ}
    (h : R i τ) (hJ : τ ∈ J) :
    (jumpIndices x a P κ (decide (0 < g τ)))[rk g J τ]? = some i := by
  have hi := (M.dom h).1
  have hm := (mem_jumps M S hP (f := decide (0 < g τ)) h).mpr ⟨hJ, rfl⟩
  set f := decide (0 < g τ) with hf
  unfold jumpIndices at hm ⊢
  set q : ℕ → Bool := fun i : ℕ =>
    match (((requestTrace x a)[i]?).map (fun e => e.step) : Option F14.Step) with
    | some (.bridge _ j) => !f ∧ (κ:ℝ)*P < j
    | some (.face _ runs) => f ∧ (κ:ℝ)*P < max runs.length runs.sum
    | none => false with hq
  have hmem : ∀ {i' τ'}, R i' τ' → (q i' = true ↔ τ' ∈ J ∧ decide (0 < g τ') = f) := by
    intro i' τ' h'
    rw [← mem_jumps M S hP (f := f) h', jumpIndices, List.mem_filter, List.mem_range,
      and_iff_right (M.dom h').1]
    exact Iff.rfl
  have hlen : ((List.range i).filter q).length = rk g J τ := by
    have h1 : ((List.range i).filter q).length = ((Finset.range i).filter fun m => q m = true).card := by
      rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
      congr 1; ext m; simp
    rw [h1]
    have hex : ∀ σ ∈ J, ∃ m, R m σ := fun σ hσ =>
      M.find σ ((S.mem σ).mp hσ).1 (S.small.trans ((S.mem σ).mp hσ).2)
    symm
    refine Finset.card_bij (fun σ hσ => (hex σ (Finset.mem_filter.mp hσ).1).choose) ?_ ?_ ?_
    · intro σ hσ
      have h2 := (hex σ (Finset.mem_filter.mp hσ).1).choose_spec
      obtain ⟨h3, h4, h5⟩ := Finset.mem_filter.mp hσ
      rw [Finset.mem_filter, Finset.mem_range, hmem h2]
      exact ⟨(M.mono h2 h).mpr h4, h3, h5⟩
    · intro σ hσ σ' hσ' he
      have h2 := (hex σ (Finset.mem_filter.mp hσ).1).choose_spec
      have h3 := (hex σ' (Finset.mem_filter.mp hσ').1).choose_spec
      rw [← he] at h3
      exact M.left h2 h3
    · intro m hm'
      obtain ⟨h2, h3⟩ := Finset.mem_filter.mp hm'
      have h2 := Finset.mem_range.mp h2
      obtain ⟨σ, h4⟩ := M.all m (h2.trans hi)
      obtain ⟨h5, h6⟩ := (hmem h4).mp h3
      refine ⟨σ, Finset.mem_filter.mpr ⟨h5, (M.mono h4 h).mp h2, h6⟩, ?_⟩
      exact M.right (hex σ h5).choose_spec h4
  rw [← hlen]
  exact filter_range_get q hi (List.mem_filter.mp hm).2

theorem of_rank (M : Matched x a P g K ε R) (S : Sep g K κ J ε) (hP : 0 < P) {i r} {f : Bool}
    (h : (jumpIndices x a P κ f)[r]? = some i) :
    ∃ τ ∈ J, R i τ ∧ decide (0 < g τ) = f ∧ rk g J τ = r := by
  have hm := List.mem_of_getElem? h
  have hi : i < (requestTrace x a).length := by
    unfold jumpIndices at hm
    exact List.mem_range.mp (List.mem_filter.mp hm).1
  obtain ⟨τ, hτ⟩ := M.all i hi
  obtain ⟨h1, h2⟩ := (mem_jumps M S hP hτ).mp hm
  refine ⟨τ, h1, hτ, h2, ?_⟩
  have h3 := jump_rank M S hP hτ h1
  rw [h2] at h3
  have hnd : (jumpIndices x a P κ f).Nodup := by
    unfold jumpIndices; exact List.nodup_range.filter _
  exact (hnd.getElem?_inj (List.getElem?_eq_some_iff.mp h3).1).mp (h3.trans h.symm)

end CriticalFK.P1153
