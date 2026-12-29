import CriticalFK.P211Read
import CriticalFK.P201Dir

/-! The mean is read off the field in every Dirichlet window, also in an
exterior one: tests of small variance sit near a boundary point. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P738
open S10 P211

theorem exists_lw_exterior {D : Window} (h : ∃ f, IsUniformization f disc (onSphere D ∪ {pole}))
    (n : ℕ) : ∃ i, Lw D n i := by
  have hD := P202.admissible_of_dirichlet (Or.inr h : IsDirichletDomain D)
  obtain ⟨hc, ⟨_, hcc⟩, hnt⟩ := P201.dirichlet_iff2.mp h
  obtain ⟨z, hz⟩ : (frontier (points D)).Nonempty := by
    rw [nonempty_frontier_iff]
    refine ⟨hc.nonempty, fun hu => ?_⟩
    obtain ⟨x, hx⟩ := hcc.nonempty
    exact hx (hu ▸ mem_univ x)
  have hzD : z ∉ points D := fun h => hz.2 (D.isOpen.interior_eq.symm ▸ h)
  obtain ⟨z', hz', hne⟩ := hnt.exists_ne z
  obtain ⟨w₀, hw₀⟩ := hc.nonempty
  set b : ℝ := min ‖w₀ - z‖ ‖z' - z‖ with hbdef
  have hb0 : 0 < b := lt_min (norm_pos_iff.2 (sub_ne_zero.2 fun h => hzD (h ▸ hw₀)))
    (norm_pos_iff.2 (sub_ne_zero.2 hne))
  have hcont : Continuous fun w : ℂ => ‖w - z‖ := (continuous_id.sub continuous_const).norm
  have hhit : ∀ s ∈ Ioo 0 b, ∃ w ∈ points D, ‖w - z‖ = s := fun s hs => by
    obtain ⟨w₁, hw₁, hd⟩ := Metric.mem_closure_iff.1 (frontier_subset_closure hz) s hs.1
    have h1 := hc.isPreconnected.intermediate_value hw₁ hw₀ hcont.continuousOn
    exact h1 ⟨by rw [dist_comm, dist_eq_norm] at hd; exact hd.le, hs.2.le.trans (min_le_left _ _)⟩
  have hmiss : ∀ r ∈ Ioo 0 b, ∃ w ∈ sphere z r, w ∉ points D := fun r hr => by
    have h1 := hcc.isPreconnected.intermediate_value (a := z) hzD hz' hcont.continuousOn
    obtain ⟨w, hw, he⟩ := h1 ⟨by simpa using hr.1.le, hr.2.le.trans (min_le_right _ _)⟩
    exact ⟨w, by rw [mem_sphere, dist_eq_norm]; exact he, hw⟩
  set K : ℝ := P209.lowK / (1 / 4) ^ n with hK
  have hK0 : 0 < K := div_pos P209.lowK_pos (by positivity)
  set a : ℝ := b * Real.exp (-K) with ha
  have ha0 : 0 < a := by positivity
  have hab : a < b := by
    have : Real.exp (-K) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    nlinarith
  obtain ⟨l, h1, h2, h3⟩ := P209.exists_low D.isOpen (z := z) ha0 hab
    fun s hs => hhit s ⟨ha0.trans hs.1, hs.2⟩
  obtain ⟨i, hi⟩ := lt_surj l
  refine ⟨i, by rw [hi]; exact h2, by rw [hi]; exact h1, ?_⟩
  rw [hi]
  have h4 := h3 D hD h2 fun r hr => hmiss r ⟨ha0.trans hr.1, hr.2⟩
  have h5 : Real.log (b / a) = K := by
    rw [ha, show b / (b * Real.exp (-K)) = Real.exp K by rw [Real.exp_neg]; field_simp, Real.log_exp]
  rw [h5] at h4
  refine h4.trans (le_of_eq ?_)
  rw [hK]
  have := P209.lowK_pos.ne'
  field_simp

theorem exists_fst_dirichlet {D : Window} (hD : IsDirichletDomain D) (n : ℕ) :
    ∃ i, Fst D n i := by
  have h : ∃ i, Lw D n i := by
    rcases hD with h | h
    · obtain ⟨h1, h2, _⟩ := P201.dirichlet_iff1.mp h
      exact exists_lw h2 h1.nonempty h1.isPreconnected
        (P202.admissible_of_dirichlet (Or.inl h)) n
    · exact exists_lw_exterior h n
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hj => Nat.find_min h hj⟩

theorem reads_unique_dirichlet {D : Window} (hD : IsDirichletDomain D) {m m' s : ℝ} {k : Fld D}
    (h : Reads D m k) (h' : Reads D m' (IGBlueprint.shift k s)) : m' = m + s := by
  by_contra hne
  have hd : 0 < |m' - (m + s)| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hd)
  obtain ⟨M, hM⟩ := h j
  obtain ⟨M', hM'⟩ := h' j
  obtain ⟨i, hi⟩ := exists_fst_dirichlet hD (max M M')
  have h1 := hM _ (le_max_left _ _) i hi
  have h2 := hM' _ (le_max_right _ _) i hi
  rw [ev_shift hi.1.1 hi.1.2.1] at h2
  have h3 := abs_sub_le m' (ev D (lt i) k + s) (m + s)
  rw [abs_sub_comm m' (ev D (lt i) k + s)] at h3
  have e : ev D (lt i) k + s - (m + s) = ev D (lt i) k - m := by ring
  rw [e] at h3
  linarith

end CriticalFK.P738
