import CriticalFK.P2110Fall
import CriticalFK.P2110Names

/-! P2110, part 4: a selector with a cutoff ≤ 0 takes a step before every fixed time, from some size on. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2110
open S08 I01 P1153 P1374
open P2036 (nd)

/-- In a filtered range the entry number r comes before N, if more than r numbers below N pass the filter. -/
theorem entry_lt {L N r k : ℕ} {p : ℕ → Bool} {F : Finset ℕ} (hF : ∀ i ∈ F, i < L ∧ i < N ∧ p i = true) (hr : r < F.card) (h : ((List.range L).filter p)[r]? = some k) : k < N := by
  by_contra hN
  set l := (List.range L).filter p
  have hs : l.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  obtain ⟨hr', hk⟩ := List.getElem?_eq_some_iff.1 h
  have hsub : F ⊆ (l.take r).toFinset := fun i hi => by
    obtain ⟨h1,h2,h3⟩ := hF i hi
    have hm : i ∈ l := List.mem_filter.2 ⟨List.mem_range.2 h1,h3⟩
    obtain ⟨n,hn,rfl⟩ := List.getElem_of_mem hm
    have hnr : n < r := by
      by_contra hc
      rcases (not_lt.1 hc).eq_or_lt with rfl | hc
      · omega
      · have := List.pairwise_iff_getElem.1 hs r n hr' hn hc
        omega
    rw [List.mem_toFinset]
    exact List.mem_take_iff_getElem.2 ⟨n,by omega,rfl⟩
  have h1 := Finset.card_le_card hsub
  have h2 := List.toFinset_card_le (l.take r)
  have h3 := List.length_take_le r l
  omega

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

/-- Jumps of the sign f before σ are infinitely many. -/
theorem early_infinite {w : S12.SidePath} (h : ∀ m : ℕ, (∃ τ : ℝ≥0, (τ : ℝ) < 1 / ((m : ℝ) + 1) ∧ 0 < G w τ) ∧ ∃ τ : ℝ≥0, (τ : ℝ) < 1 / ((m : ℝ) + 1) ∧ G w τ < 0) (f : Bool) {σ : ℝ≥0} (hσ : 0 < σ) :
    {τ : ℝ≥0 | τ < σ ∧ G w τ ≠ 0 ∧ decide (0 < G w τ) = f}.Infinite := by
  intro hfin
  have key : ∀ δ : ℝ≥0, 0 < δ → ∃ τ, τ < δ ∧ G w τ ≠ 0 ∧ decide (0 < G w τ) = f := fun δ hδ => by
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt (show (0:ℝ) < δ by exact_mod_cast hδ)
    cases f with
    | true => obtain ⟨τ,h1,h2⟩ := (h m).1; exact ⟨τ,by exact_mod_cast h1.trans hm,h2.ne',decide_eq_true h2⟩
    | false => obtain ⟨τ,h1,h2⟩ := (h m).2; exact ⟨τ,by exact_mod_cast h1.trans hm,h2.ne,decide_eq_false h2.not_gt⟩
  obtain ⟨τ₀,h0,h1,h2⟩ := key σ hσ
  obtain ⟨τ,⟨h3,h4,h5⟩,hmin⟩ := hfin.exists_minimal ⟨τ₀,h0,h1,h2⟩
  have hτ : 0 < τ := pos_iff_ne_zero.2 fun e => h4 (e ▸ G_zero _)
  obtain ⟨τ',h6,h7,h8⟩ := key τ hτ
  exact absurd (hmin ⟨h6.trans h3,h7,h8⟩ h6.le) (not_le.2 h6)

/-- **Early steps.** -/
theorem early_step (S : P1860.Fit x ω) {b : S12.Address} (hB : Busy (P1160.val (x.primary.limit ω) b)) {ε : ℚ} (hε : ε ≤ 0) (f : Bool) (r : ℕ) {σ : ℝ≥0} (hσ : 0 < σ) {h : ℕ → ℕ}
    (hh : Tendsto (fun j => (h j : ℝ) / T x.primary j) atTop (𝓝 (σ : ℝ))) :
    ∀ᶠ j in atTop, ∀ k, (jumpIndices (x.primary.finite j ω) b (x.primary.scale j) ε f)[r]? = some k → k < h j := by
  have g := S.sam.fine.base
  have F := P2066.facts_of S
  have hv := F.tree.node b
  change (x.primary.limit ω).tree b = .inr (nd (surfaceInput x ω) b) at hv
  set v := nd (surfaceInput x ω) b
  have hB' : ∀ m : ℕ, (∃ τ : ℝ≥0, (τ : ℝ) < 1 / ((m : ℝ) + 1) ∧ 0 < G (path v) τ) ∧ ∃ τ : ℝ≥0, (τ : ℝ) < 1 / ((m : ℝ) + 1) ∧ G (path v) τ < 0 := by
    have := hB
    unfold P1160.val at this
    rw [hv] at this
    exact this
  obtain ⟨F₀,hF,hcard⟩ := (early_infinite hB' f hσ).exists_subset_card_eq (r + 1)
  have step : ∀ τ ∈ F₀, ∃ I : ℕ → ℕ, At x.primary ω b v I τ ∧ ∀ᶠ j in atTop, I j < h j ∧ ∃ e, (requestTrace (x.primary.finite j ω) b)[I j]? = some e ∧ isFace e.step = f ∧ 0 < stepSize e.step := fun τ hτ => by
    obtain ⟨h1,h2,h3⟩ := hF hτ
    have hp := abs_pos.2 h2
    obtain ⟨I,n,hI,hk⟩ := jump_kid g hv (P2066.top_life (F.tree.top b) (F.tree.last b τ h2)) h2
    refine ⟨I,hI,?_⟩
    obtain ⟨ε₀,e0,hI'⟩ := id hI
    have hm := lt_min e0 (half_pos hp)
    filter_upwards [lt_ev g tendsto_id (at_tendsto g hv hI) hh (by exact_mod_cast h1),hI' _ (min_le_left ε₀ (|G (path v) τ|/2)),base_ev g hv hm,hk] with j q1 q2 ⟨R,M⟩ ⟨e,c,q3,_⟩
    have hR := q2 R M
    refine ⟨q1,e,q3,?_,?_⟩
    · rw [M.kind hR q3 ((min_le_right _ _).trans_lt (by linarith))]; exact h3
    · by_contra h0
      have h5 := (abs_le.1 (M.size hR q3)).1
      rw [Nat.eq_zero_of_not_pos h0] at h5
      have := min_le_right ε₀ (|G (path v) τ|/2)
      simp only [Nat.cast_zero, zero_div] at h5
      linarith
  choose! I hI hev using step
  have hall : ∀ᶠ j in atTop, ∀ τ ∈ F₀, I τ j < h j ∧ ∃ e, (requestTrace (x.primary.finite j ω) b)[I τ j]? = some e ∧ isFace e.step = f ∧ 0 < stepSize e.step := (F₀.eventually_all).2 hev
  have hinj : ∀ᶠ j in atTop, ∀ τ ∈ F₀, ∀ τ' ∈ F₀, τ < τ' → I τ j < I τ' j := (F₀.eventually_all).2 fun τ hτ => (F₀.eventually_all).2 fun τ' hτ' => by
    by_cases hlt : τ < τ'
    · exact (lt_ev g tendsto_id (at_tendsto g hv (hI τ hτ)) (at_tendsto g hv (hI τ' hτ')) (by exact_mod_cast hlt)).mono fun j hj _ => hj
    · exact .of_forall fun j h => absurd h hlt
  filter_upwards [hall,hinj,g.scale.eventually_gt_atTop 0] with j h1 h2 hP k hk
  refine entry_lt (F := F₀.image fun τ => I τ j) ?_ ?_ hk
  · intro i hi
    obtain ⟨τ,hτ,rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨q1,e,q2,q3,q4⟩ := h1 τ hτ
    refine ⟨(List.getElem?_eq_some_iff.1 q2).1,q1,?_⟩
    have hle : (ε : ℝ) * x.primary.scale j ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hε) hP.le
    have hs : (ε : ℝ) * x.primary.scale j < (stepSize e.step : ℝ) := hle.trans_lt (by exact_mod_cast q4)
    rw [q2]
    cases he : e.step with
    | bridge s m => rw [he] at q3 hs; subst q3; simpa [he, isFace, stepSize] using hs
    | face s runs => rw [he] at q3 hs; subst q3; simpa [he, isFace, stepSize] using hs
  · rw [Finset.card_image_of_injOn, hcard]
    · omega
    · intro τ hτ τ' hτ' e
      rcases lt_trichotomy τ τ' with h | h | h
      · exact absurd e (h2 τ hτ τ' hτ' h).ne
      · exact h
      · exact absurd e (h2 τ' hτ' τ hτ h).ne'

end CriticalFK.P2110
