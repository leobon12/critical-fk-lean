import CriticalFK.P2002Walk

/-! P2002: finitely many children of a caller, such that every window between neighbours is small from some size on: the large jumps,
a grid of jumps, and the end mesh. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2002
open S08 I01 P1153 P1374 P1484 P1948

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {A : S12.Address} {v : S12.PrimaryNode}

/-- A jump detaches one fixed child, at one step for each size. -/
theorem jump_out (H : P1587.Fine p ω) (hv : (p.limit ω).tree A = .inr v) {τ : ℝ≥0} (hτ : τ ≤ top v) (h0 : G (path v) τ ≠ 0) :
    ∃ (n : ℕ) (I : ℕ → ℕ), At p ω A v I τ ∧ ∀ᶠ j in atTop, ∀ d, finiteCaller (p.finite j ω) A = some d →
      ∀ l, Out (p.finite j ω).2.1 d n l ↔ l = I j := by
  obtain ⟨I, n, h1, h2⟩ := jump_kid H.base hv hτ h0
  obtain ⟨I', τ', -, -, h3⟩ := kid_out H hv n
  refine ⟨n, I, h1, ?_⟩
  filter_upwards [h2, h3] with j ⟨e, c, q1, q2, q3⟩ h4 d hd l
  cases q2.symm.trans hd
  have ht : requestTrace (p.finite j ω) A = callerTrace (p.finite j ω).2.1 c := by simp [requestTrace, q2]
  have h5 : Out (p.finite j ω).2.1 c n (I j) := by
    refine ⟨e, ht ▸ q1, ?_⟩
    rwa [P873.finiteCaller_child, q2] at q3
  rw [h4 c hd l, (h4 c hd _).1 h5]

/-- Steps with a large size are steps at large jumps. -/
theorem big_ev (g : Base p ω) (hv : (p.limit ω).tree A = .inr v) {s : ℝ} (hs : 0 < s) {B : Finset ℝ≥0}
    (hB : ∀ τ ≤ top v, s / 2 ≤ |G (path v) τ| → τ ∈ B) (I : ℝ≥0 → ℕ → ℕ) (hI : ∀ τ ∈ B, At p ω A v (I τ) τ) :
    ∀ᶠ j in atTop, ∀ l e, (requestTrace (p.finite j ω) A)[l]? = some e → s * p.scale j < stepSize e.step → ∃ τ ∈ B, l = I τ j := by
  have hE : ∀ τ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ (τ ∈ B → ∀ ε ≤ ε₀, ∀ᶠ j in atTop, ∀ R,
      Matched (p.finite j ω) A (p.scale j) (G (path v)) (top v) ε R → R (I τ j) τ) := fun τ => by
    by_cases h : τ ∈ B
    · obtain ⟨ε₀, h0, h1⟩ := hI τ h
      exact ⟨ε₀, h0, fun _ => h1⟩
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩
  choose E hE0 hE using hE
  obtain ⟨ε₁, h1, h2⟩ := margin B E
  have hall : ∀ᶠ j in atTop, ∀ τ ∈ B, ∀ R, Matched (p.finite j ω) A (p.scale j) (G (path v)) (top v) (min ε₁ (s / 2)) R → R (I τ j) τ :=
    (eventually_all_finset _).2 fun τ hτ => hE τ hτ _ ((min_le_left _ _).trans (h2 τ hτ (hE0 τ)).le)
  filter_upwards [base_ev g hv (lt_min h1 (half_pos hs)), hall, g.scale.eventually_gt_atTop 0] with j ⟨R, M⟩ h3 hP l e he hbig
  obtain ⟨τ, hR⟩ := M.all l (List.getElem?_eq_some_iff.mp he).1
  have h4 := abs_le.1 (M.size hR he)
  rw [← lt_div_iff₀ hP] at hbig
  have h5 : τ ∈ B := hB τ (M.dom hR).2 (by linarith [h4.2, min_le_right ε₁ (s / 2)])
  exact ⟨τ, h5, M.right hR (h3 τ h5 R M)⟩

/-- **Finitely many cuts make all windows small.** -/
theorem cuts (H : P1587.Fine p ω) (A : S12.Address) {ε : ℝ} (hε : 0 < ε) : ∃ F : Finset ℕ, ∀ᶠ j in atTop, ∀ d,
    finiteCaller (p.finite j ω) A = some d → ∀ i i', Clean (p.finite j ω).2.1 d F i i' →
      Small ε (p.placement ω j '' windowCell (p.finite j ω).2.1 d i i') := by
  obtain ⟨v, hv⟩ := P1160.present_all H.good A
  have hG := P1160.node_good H.good hv
  have g := H.base
  obtain ⟨s, hs, hsm⟩ := H.sweep A ε hε
  obtain ⟨hl, t, ht, htl, hend⟩ := H.stop A ε hε v hv
  replace htl : t < (life v).toReal := (ENNReal.ofReal_lt_iff_lt_toReal ht.le hl).1 htl
  obtain ⟨name, hname⟩ := P1640.name_exists (P1160.present_all H.good) H.requests A
  set η : ℝ := min (s / 4) (((life v).toReal - t) / 4) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by linarith)
  have hη1 : η ≤ s / 4 := min_le_left _ _
  have hη2 : η ≤ ((life v).toReal - t) / 4 := min_le_right _ _
  have hJ : ∀ τ : ℝ≥0, ∃ (n : ℕ) (I : ℕ → ℕ), τ ≤ top v → G (path v) τ ≠ 0 → At p ω A v I τ ∧ ∀ᶠ j in atTop, ∀ d,
      finiteCaller (p.finite j ω) A = some d → ∀ l, Out (p.finite j ω).2.1 d n l ↔ l = I j := fun τ => by
    by_cases h : τ ≤ top v ∧ G (path v) τ ≠ 0
    · obtain ⟨n, I, h1⟩ := jump_out H hv h.1 h.2
      exact ⟨n, I, fun _ _ => h1⟩
    · exact ⟨0, fun _ => 0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose N I hNI using hJ
  -- the grid
  have hgrid : ∀ m : ℕ, ∃ σ : ℝ≥0, (m : ℝ) * η ≤ t → ((m : ℝ) + 1) * η < σ ∧ (σ : ℝ) < ((m : ℝ) + 2) * η ∧ σ ≤ top v ∧ G (path v) σ ≠ 0 := fun m => by
    by_cases h : (m : ℝ) * η ≤ t
    · obtain ⟨σ, ⟨h1, h2⟩, h3⟩ := hG.jumps (u := ⟨((m : ℝ) + 1) * η, by positivity⟩) (τ := ⟨((m : ℝ) + 2) * η, by positivity⟩)
        (NNReal.coe_lt_coe.1 (by change ((m : ℝ) + 1) * η < ((m : ℝ) + 2) * η; nlinarith)) (by change ((m : ℝ) + 2) * η ≤ (life v).toReal; linarith)
      have h1 : ((m : ℝ) + 1) * η < σ := NNReal.coe_lt_coe.2 h1
      have h2 : (σ : ℝ) < ((m : ℝ) + 2) * η := NNReal.coe_lt_coe.2 h2
      exact ⟨σ, fun _ => ⟨h1, h2, life_top v (by linarith), h3⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose σ hσ using hgrid
  obtain ⟨K, hK⟩ := exists_nat_gt (t / η)
  let B : Finset ℝ≥0 := (finite_big (path v) (top v) (half_pos hs)).toFinset
  let D : Finset ℕ := (Finset.range K).filter fun m : ℕ => (m : ℝ) * η ≤ t
  have hB : ∀ τ ∈ B, τ ≤ top v ∧ G (path v) τ ≠ 0 := fun τ hτ => by
    obtain ⟨h1, h2⟩ := (Set.Finite.mem_toFinset _).1 hτ
    exact ⟨h1, fun h => by rw [h, abs_zero] at h2; linarith⟩
  have hD : ∀ m ∈ D, (m : ℝ) * η ≤ t := fun m hm => (Finset.mem_filter.1 hm).2
  let S : Finset ℝ≥0 := B ∪ D.image σ
  have hS : ∀ τ ∈ S, τ ≤ top v ∧ G (path v) τ ≠ 0 := fun τ hτ => by
    rcases Finset.mem_union.1 hτ with h | h
    · exact hB τ h
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h
      exact (hσ m (hD m hm)).2.2
  have hT := T_atTop g.scale
  have e1 : ∀ᶠ j in atTop, ∀ τ ∈ S, ∀ d, finiteCaller (p.finite j ω) A = some d → ∀ l, Out (p.finite j ω).2.1 d (N τ) l ↔ l = I τ j :=
    (eventually_all_finset _).2 fun τ hτ => (hNI τ (hS τ hτ).1 (hS τ hτ).2).2
  have e2 : ∀ᶠ j in atTop, ∀ m ∈ D, ((m : ℝ) + 1) * η < (I (σ m) j : ℝ) / T p j ∧ (I (σ m) j : ℝ) / T p j < ((m : ℝ) + 2) * η :=
    (eventually_all_finset _).2 fun m hm => by
      obtain ⟨h1, h2, h3, h4⟩ := hσ m (hD m hm)
      have h5 := at_tendsto g hv (hNI _ h3 h4).1
      exact (h5.eventually_const_lt h1).and (h5.eventually_lt_const h2)
  have e3 := big_ev g hv hs (B := B) (fun τ h1 h2 => (Set.Finite.mem_toFinset _).2 ⟨h1, h2⟩) I fun τ hτ => (hNI τ (hB τ hτ).1 (hB τ hτ).2).1
  refine ⟨S.image N, ?_⟩
  filter_upwards [e1, e2, e3, hsm, hend, hT.eventually_gt_atTop 0, hname] with j e1 e2 e3 hsm hend hT hname d hd i i' hcl
  obtain ⟨c1, c2, c3⟩ := hcl
  -- the first step of the window
  obtain ⟨f, hf⟩ : ∃ f, ∀ l, Past (p.finite j ω).2.1 d i l ↔ f ≤ l := by
    cases i with
    | none => exact ⟨0, fun l => ⟨fun _ => Nat.zero_le _, fun _ n hn => by cases hn⟩⟩
    | some n =>
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 (c1 n rfl)
      refine ⟨I τ j + 1, fun l => ⟨fun h => ?_, fun h m hm => ?_⟩⟩
      · obtain ⟨l₀, h1, h2⟩ := h _ rfl
        have := (e1 τ hτ d hd l₀).1 h2
        omega
      · cases hm
        exact ⟨I τ j, by omega, (e1 τ hτ d hd _).2 rfl⟩
  rcases le_or_gt (t * T p j) f with h1 | h1
  · -- the end of the exploration
    rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩
    have hle : f ≤ (callerTrace (p.finite j ω).2.1 d).length := by
      rcases hq with ⟨l, e, h3, h4, -⟩ | ⟨-, h4, -⟩
      · exact ((hf l).1 h4).trans (List.getElem?_eq_some_iff.1 h3).1.le
      · exact (hf _).1 h4
    obtain ⟨y, hy⟩ : ∃ y, requestState (p.finite j ω) A f = some y := by
      rw [state_before hd]
      unfold P872.before
      split_ifs with h0
      · exact ⟨_, rfl⟩
      · have h5 : f - 1 < (callerTrace (p.finite j ω).2.1 d).length := by omega
        rw [List.getElem?_eq_getElem h5]
        exact ⟨_, rfl⟩
    have hsub := (window_none (i := i) (i' := i')).trans (window_state hname hd hy fun m => (hf m).1)
    exact hend f y h1 hy _ (mem_image_of_mem _ (hsub hq)) _ (mem_image_of_mem _ (hsub hq'))
  · -- a cut of the grid ends the window
    have h1' : (f : ℝ) / T p j < t := (div_lt_iff₀ hT).2 h1
    set m := ⌊(f : ℝ) / T p j / η⌋₊ with hm
    have h2 : (m : ℝ) * η ≤ (f : ℝ) / T p j := (le_div_iff₀ hη0).1 (Nat.floor_le (by positivity))
    have h3 : (f : ℝ) / T p j < ((m : ℝ) + 1) * η := (div_lt_iff₀ hη0).1 (Nat.lt_floor_add_one _)
    have hmD : m ∈ D := by
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, by linarith⟩
      have : (m : ℝ) < K := lt_of_le_of_lt ((le_div_iff₀ hη0).2 (by linarith : (m : ℝ) * η ≤ t)) hK
      exact_mod_cast this
    obtain ⟨h4, h5⟩ := e2 m hmD
    have hσS : σ m ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hmD)
    have h6 : f < I (σ m) j := by
      have : (f : ℝ) / T p j < (I (σ m) j : ℝ) / T p j := h3.trans h4
      exact_mod_cast (div_lt_div_iff_of_pos_right hT).1 this
    have h7 : ¬ Ahead (p.finite j ω).2.1 d i' (I (σ m) j) := fun h =>
      c3 _ (Finset.mem_image_of_mem _ hσS) _ ((e1 _ hσS d hd _).2 rfl) ⟨(hf _).2 h6.le, h⟩
    cases i' with
    | none => exact absurd (fun n hn => by cases hn) h7
    | some n' =>
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 (c2 n' rfl)
      have hah : ∀ l, Ahead (p.finite j ω).2.1 d (some (N τ)) l ↔ l < I τ j := fun l => by
        refine ⟨fun h => ?_, fun h m hm => ?_⟩
        · obtain ⟨l₀, h8, h9⟩ := h _ rfl
          have := (e1 τ hτ d hd l₀).1 h9
          omega
        · cases hm
          exact ⟨I τ j, h, (e1 τ hτ d hd _).2 rfl⟩
      rw [hah, not_lt] at h7
      have hsub := window_explored hd (fun l => (hf l).1) (fun l => (hah l).1)
      have hsmall := hsm f (I τ j) (by
          change (I τ j : ℝ) - f ≤ s * T p j
          have h8 : (I τ j : ℝ) ≤ I (σ m) j := by exact_mod_cast h7
          have h9 := (div_lt_iff₀ hT).1 h5
          have h10 := (le_div_iff₀ hT).1 h2
          nlinarith) (fun l e h8 h9 he => by
          by_contra hc
          obtain ⟨τ', h10, rfl⟩ := e3 l e he (not_le.1 hc)
          have h11 : τ' ∈ S := Finset.mem_union_left _ h10
          exact c3 _ (Finset.mem_image_of_mem _ h11) _ ((e1 _ h11 d hd _).2 rfl) ⟨(hf _).2 h8, (hah _).2 h9⟩)
      rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩
      exact hsmall _ (mem_image_of_mem _ (hsub hq)) _ (mem_image_of_mem _ (hsub hq'))

end CriticalFK.P2002
#print axioms CriticalFK.P2002.cuts
