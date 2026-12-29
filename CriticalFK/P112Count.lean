import CriticalFK.P112Basic

/-! P112: the frontier of a set inside a domain is not countable; a set of
boundary values with separated arcs is countable. -/
noncomputable section
open Set Filter Topology IGBlueprint
namespace CriticalFK.P112

theorem ball_off {Q : Set ℂ} (hQ : Q.Countable) (x : ℂ) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (Metric.ball x r \ Q) := by
  set φ := OpenPartialHomeomorph.univBall x r with hφ
  have hs : φ.source = univ := OpenPartialHomeomorph.univBall_source x r
  have ht : φ.target = Metric.ball x r := OpenPartialHomeomorph.univBall_target x hr
  have hinj : InjOn φ univ := hs ▸ φ.injOn
  have hc : (φ ⁻¹' Q).Countable := by
    refine MapsTo.countable_of_injOn (f := φ) ?_ ?_ (t := Q) hQ
    · exact fun z hz => hz
    · exact hinj.mono (subset_univ _)
  have h1 : IsPreconnected (φ ⁻¹' Q)ᶜ :=
    (hc.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
  have h2 : φ '' (φ ⁻¹' Q)ᶜ = Metric.ball x r \ Q := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨ht ▸ φ.map_source (hs ▸ mem_univ w), hw⟩
    · rintro ⟨hz, hzQ⟩
      have hz' : z ∈ φ.target := ht ▸ hz
      exact ⟨φ.symm z, by rw [mem_compl_iff, mem_preimage, φ.right_inv hz']; exact hzQ, φ.right_inv hz'⟩
  rw [← h2]
  exact h1.image _ (OpenPartialHomeomorph.continuous_univBall x r).continuousOn

/-- A domain which meets `W` and is not in its closure meets the frontier in an
uncountable set. -/
theorem frontier_uncountable {V W : Set ℂ} (hVo : IsOpen V) (hV : IsPreconnected V) (hW : IsOpen W)
    (h1 : (V ∩ W).Nonempty) (h2 : ¬ V ⊆ closure W) : ¬ (frontier W ∩ V).Countable := by
  intro hQ
  have key : ∀ x ∈ V, x ∈ closure W → closure W ∈ 𝓝 x := by
    intro x hx hxW
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hVo x hx
    obtain ⟨w, hwb, hwW⟩ := mem_closure_iff.1 hxW _ Metric.isOpen_ball (Metric.mem_ball_self hr)
    have h3 : Metric.ball x r \ (frontier W ∩ V) ⊆ W := by
      refine (ball_off hQ x hr).subset_of_closure_inter_subset hW ⟨w, ⟨hwb, ?_⟩, hwW⟩ ?_
      · rintro ⟨h, -⟩
        rw [hW.frontier_eq] at h
        exact h.2 hwW
      · rintro z ⟨hz, hzb, hzQ⟩
        by_contra hzW
        exact hzQ ⟨by rw [hW.frontier_eq]; exact ⟨hz, hzW⟩, hb hzb⟩
    refine mem_of_superset (Metric.ball_mem_nhds x hr) fun z hz => ?_
    refine mem_closure_iff.2 fun O hO hzO => ?_
    obtain ⟨y, hy, hyQ⟩ := (hQ.dense_compl ℝ).inter_open_nonempty _ (hO.inter Metric.isOpen_ball) ⟨z, hzO, hz⟩
    exact ⟨y, hy.1, h3 ⟨hy.2, hyQ⟩⟩
  refine h2 ?_
  have h3 : V ⊆ interior (closure W) := by
    refine hV.subset_of_closure_inter_subset isOpen_interior ?_ ?_
    · obtain ⟨x, hx, hxW⟩ := h1
      exact ⟨x, hx, mem_interior_iff_mem_nhds.2 (key x hx (subset_closure hxW))⟩
    · rintro x ⟨hx, hxV⟩
      have : x ∈ closure W := closure_minimal interior_subset isClosed_closure hx
      exact mem_interior_iff_mem_nhds.2 (key x hxV this)
  exact h3.trans interior_subset

theorem cis_shift (x : ℝ) (n : ℤ) : cis (x + n * (2 * Real.pi)) = cis x := by
  unfold cis
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨n, by push_cast; ring⟩

/-- Values which are not seen again over an arc behind them are countably many. -/
theorem countable_arcs {F : ℂ → ℂ} {E : Set ℂ}
    (h : ∀ w ∈ E, ∃ a b : ℝ, a < b ∧ F (cis a) = w ∧ ∀ y ∈ Ioo a b, F (cis y) ∈ E → F (cis y) = w) :
    E.Countable := by
  choose! a b hab ha hE using h
  have hq : ∀ w ∈ E, ∃ q : ℚ, (q : ℝ) ∈ Ioo (a w) (b w) := fun w hw =>
    let ⟨q, h1, h2⟩ := exists_rat_btwn (hab w hw); ⟨q, h1, h2⟩
  choose! q hq using hq
  refine MapsTo.countable_of_injOn (f := q) (t := univ) (fun _ _ => mem_univ _) ?_ countable_univ
  intro w hw w' hw' e
  have h1 := hq w hw
  have h2 := hq w' hw'
  replace e : q w = q w' := e
  rw [← e] at h2
  rcases lt_trichotomy (a w) (a w') with k | k | k
  · have := hE w hw (a w') ⟨k, h2.1.trans h1.2⟩ (by rw [ha w' hw']; exact hw')
    rw [ha w' hw'] at this; exact this.symm
  · rw [← ha w hw, ← ha w' hw', k]
  · have := hE w' hw' (a w) ⟨k, h1.1.trans h2.2⟩ (by rw [ha w hw]; exact hw)
    rw [ha w hw] at this; exact this

end CriticalFK.P112
