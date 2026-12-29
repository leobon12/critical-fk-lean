import CriticalFK.P227LayerCond
import CriticalFK.P227NodesAll
import CriticalFK.P223Walls

/-! P227: infinity is not on the rim of a caller, and a caller which contains infinity does not fill the sphere. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P227
open S10 S11 P223 P214

/-- The window is bounded or contains all far points. -/
def Reg (E : Window) : Prop := ∃ N : ℕ, points E ⊆ closedBall 0 N ∨ (closedBall 0 (N : ℝ))ᶜ ⊆ points E

theorem sub_iff {O : Set ℂ} (hO : IsOpen O) {E : Window} : O ⊆ points E ↔
    ∀ i j, closedBall (rationalPoint i) (rad j) ⊆ O → closedBall (rationalPoint i) (rad j) ⊆ points E := by
  refine ⟨fun h i j hij => hij.trans h, fun h z hz => ?_⟩
  obtain ⟨i, j, a, b⟩ := small_ball hO hz
  exact h i j b (ball_subset_closedBall a)

theorem meas_reg : MeasurableSet {E : Window | Reg E} := by
  have hC : ∀ N : ℕ, IsOpen (closedBall (0 : ℂ) (N : ℝ))ᶜ := fun N => isClosed_closedBall.isOpen_compl
  have h2 : ∀ N : ℕ, MeasurableSet {E : Window | (closedBall (0 : ℂ) (N : ℝ))ᶜ ⊆ points E} := fun N => by
    simp only [sub_iff (hC N), ofPred_forall]
    exact .iInter fun i => .iInter fun j => .iInter fun _ => P201.meas_cpt (isCompact_closedBall _ _)
  have h1 : ∀ N : ℕ, MeasurableSet {E : Window | points E ⊆ closedBall (0 : ℂ) (N : ℝ)} := fun N => by
    have e : {E : Window | points E ⊆ closedBall (0 : ℂ) (N : ℝ)} =
        ⋂ i : ℕ, ⋂ j : ℕ, ⋂ _ : closedBall (rationalPoint i) (rad j) ⊆ (closedBall (0 : ℂ) (N : ℝ))ᶜ,
          {E : Window | closedBall (rationalPoint i) (rad j) ⊆ points E}ᶜ := by
      ext E
      simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff]
      constructor
      · intro h i j hij hE
        have h3 : rationalPoint i ∈ closedBall (rationalPoint i) (rad j) := mem_closedBall_self (rad_pos j).le
        exact hij h3 (h (hE h3))
      · intro h z hz
        by_contra hn
        obtain ⟨i, j, -, b⟩ := small_ball (E.isOpen.inter (hC N)) (z := z) ⟨hz, hn⟩
        exact h i j (b.trans inter_subset_right) (b.trans inter_subset_left)
    rw [e]
    exact .iInter fun i => .iInter fun j => .iInter fun _ => (P201.meas_cpt (isCompact_closedBall _ _)).compl
  simp only [Reg, ofPred_exists]
  exact .iUnion fun N => (h1 N).union (h2 N)

theorem reg_dirichlet {E : Window} (h : IsDirichletDomain E) : Reg E := by
  rcases h with ⟨-, hb⟩ | ⟨f, hf⟩
  · obtain ⟨r, hr⟩ := hb.subset_closedBall 0
    obtain ⟨N, hN⟩ := exists_nat_ge r
    exact ⟨N, Or.inl (hr.trans (closedBall_subset_closedBall hN))⟩
  · obtain ⟨N, hN⟩ := P209.exists_far hf.2.1.1 (Or.inr rfl)
    refine ⟨N, Or.inr fun z hz => ?_⟩
    have h1 : (N : ℝ) ≤ ‖z‖ := by
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz; exact hz.le
    rcases hN h1 with h2 | h2
    · exact P201.mem_onSphere.1 h2
    · exact absurd h2 (OnePoint.coe_ne_infty z)

theorem regNP_meas : NP.Meas fun E _ _ => Reg E := fun U =>
  (measurable_fst (Lib.N25_1.measurableSet_le_window U)).inter (measurable_fst meas_reg)

theorem regNP_null : NP.Null fun E _ _ => Reg E := fun _ hE _ => ae_of_all _ fun _ => reg_dirichlet hE

theorem embed_sub {q : QuantumChart} {D : Window} (h : Fits q D) : q.embed '' IGBlueprint.D ⊆ pt '' points D ∪ {pole} := by
  rintro _ ⟨z, hz, rfl⟩
  by_cases h0 : q.embed z = pole
  · exact Or.inr h0
  · obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.1 h0
    exact Or.inl ⟨u, h.mem_iff.1 ⟨z, hz, hu.symm⟩, hu⟩

/-- Infinity is not on the rim. -/
theorem rim_ne {q : QuantumChart} {D : Window} (h : Fits q D) (hr : Reg D) {z : ℂ} (hz : ‖z‖ = 1) : q.embed z ≠ pole := by
  intro h0
  have hzc : ∀ {w : ℂ}, ‖w‖ = 1 → w ∈ cB := fun {w} hw => by rw [cB_eq, mem_closedBall_zero_iff]; exact hw.le
  have hnD : ∀ {w : ℂ}, ‖w‖ = 1 → q.embed w ∉ q.embed '' IGBlueprint.D := fun {w} hw ⟨u, hu, e⟩ => by
    have := h.2 (D_cB hu) (hzc hw) e
    rw [this] at hu
    exact absurd (mem_D.1 hu) (by rw [hw]; exact lt_irrefl _)
  obtain ⟨N, hN | hN⟩ := hr
  · have hc : IsClosed (pt '' closedBall (0 : ℂ) (N : ℝ)) := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
    have h1 : q.embed '' IGBlueprint.D ⊆ pt '' closedBall (0 : ℂ) (N : ℝ) := fun p hp => by
      rcases embed_sub h hp with h2 | h2
      · exact image_mono hN h2
      · rw [mem_singleton_iff.1 h2, ← h0] at hp
        exact absurd hp (hnD hz)
    have h2 : q.embed z ∈ closure (q.embed '' IGBlueprint.D) := by rw [closure_image]; exact mem_image_of_mem _ (hzc hz)
    obtain ⟨u, -, hu⟩ := closure_minimal h1 hc h2
    rw [h0] at hu
    exact OnePoint.coe_ne_infty u hu
  · have hO : IsOpen (pt '' closedBall (0 : ℂ) (N : ℝ))ᶜ :=
      ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl
    let g : ℝ → ℂ := fun t => z * Complex.exp (t * Complex.I)
    have hg : Continuous g := by fun_prop
    have hg0 : g 0 = z := by simp [g]
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), q.embed (g t) ∈ (pt '' closedBall (0 : ℂ) (N : ℝ))ᶜ := by
      refine (q.continuous_embed.comp hg).continuousAt.eventually_mem (hO.mem_nhds ?_)
      show q.embed (g 0) ∉ _
      rw [hg0, h0]; rintro ⟨u, -, hu⟩; exact OnePoint.coe_ne_infty u hu
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 h1
    set t := min (ε / 2) 1 with ht
    have ht0 : 0 < t := lt_min (half_pos hε) one_pos
    have h2 := hb (y := t) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact (min_le_left _ _).trans_lt (half_lt_self hε))
    have hn : ‖g t‖ = 1 := by simp [g, hz, Complex.norm_exp_ofReal_mul_I]
    have hne : g t ≠ z := fun e => by
      have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)
      have e1 : Complex.exp (t * Complex.I) = 1 := mul_left_cancel₀ hz0 (by rw [mul_one]; exact e)
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 e1
      have h3 := congrArg Complex.im hm
      simp at h3
      have h4 : t ≤ 1 := min_le_right _ _
      have h5 := Real.pi_gt_three
      have h6 : (m : ℝ) * (2 * Real.pi) = t := h3.symm
      rcases lt_trichotomy m 0 with h7 | h7 | h7
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h7
        nlinarith
      · rw [h7] at h6; simp at h6; linarith
      · have : (1 : ℝ) ≤ m := by exact_mod_cast h7
        nlinarith
    have h3 : q.embed (g t) ≠ pole := fun e => hne (h.2 (hzc hn) (hzc hz) (e.trans h0.symm))
    obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.1 h3
    refine hnD hn (hu ▸ h.mem_iff.2 (hN fun h4 => h2 ⟨u, h4, hu⟩))

/-- A caller stays inside the side of its wall. -/
theorem caller_side {J : AuxiliaryField} (hJ : GoodJ J) {d : DepthReader} {r : ℕ} {C : UnroutedCaller} (hC : CanonicalCaller d J r C) :
    ∃ w : ℂ, ∃ O : Set Sph, IsOpen O ∧ pt w ∈ O ∧ Disjoint O (pt '' points C.node.domain) := by
  obtain ⟨n, s, a, W, hw, hp, -, rfl, -⟩ := hC
  obtain ⟨w₁, -⟩ := comparison_parity hJ.valid hw hp
  have hW : W.Valid := P202.valid_of (hJ.valid false) ⟨_, w₁⟩
  have hs := P220.opp_sides hW s
  have hO := P209.side_open hW (P220.opp s)
  obtain ⟨x, hx⟩ := hs.symm.connA.nonempty
  obtain ⟨w, hw'⟩ : ∃ w : ℂ, pt w ∈ W.side (P220.opp s) := by
    exact (OnePoint.denseRange_coe (X := ℂ)).exists_mem_open hO ⟨x, hx⟩
  refine ⟨w, _, hO, hw', disjoint_left.2 ?_⟩
  rintro _ h1 ⟨u, hu, rfl⟩
  rw [P227.node_eq hw] at hu
  have h2 := from_domain_le _ _ _ _ _ hu
  exact hs.disj.le_bot ⟨(P209.points_sideWindow hW s).subset h2, h1⟩

/-- **All callers are tame.** -/
theorem tame_ae (h1 : U6_1a) (hb : U6_1b) (hh : U6_1h) {d : DepthReader} {K : Set ℂ} {U : Window} {p q : Sph}
    {P : Measure ComparisonBase} (hP : ComparisonLaw d K U p q P) :
    ∀ᵐ b ∂P, ∀ s n, Present d b s n → Tame (b.quantum s n) (slotCaller d b s n).node.domain := by
  have hJ : ∀ᵐ b ∂P, ∀ s, GoodJ (b.scalar s) := by
    obtain ⟨κ, hκ, e⟩ := hP.2.2.1
    have h := ae_copies_all hκ (ae_goodJ h1 hb hh)
    have hm : Measurable ComparisonBase.scalar := by
      have : Measurable fun b : ComparisonBase => (b.scalar, b.liouville, b.roots, b.quantum) := comap_measurable _
      exact this.fst
    rw [show copiesLaw U κ = P.map ComparisonBase.scalar from e.symm] at h
    exact ae_of_ae_map hm.aemeasurable h
  filter_upwards [hJ, comparison_ae h1 hb hh regNP_meas regNP_null hP, hP.2.2.2.1] with b a1 a2 a3 s n hp
  have hv := a3.2.2 s n hp
  have hf : Fits (b.quantum s n) (slotCaller d b s n).node.domain := ⟨hv.1, hv.2.1⟩
  refine ⟨hf, fun z hz => rim_ne hf (a2 s _ _ hp.1) hz, fun _ => ?_⟩
  obtain ⟨w, O, hO, hw, hd⟩ := caller_side (a1 s) hp.1
  refine ⟨w, fun h => ?_⟩
  rw [← closure_image] at h
  obtain ⟨x, ⟨hx, hx0⟩, hx2⟩ := mem_closure_iff.1 h (O \ {pole}) (hO.sdiff isClosed_singleton)
    ⟨hw, fun h => OnePoint.coe_ne_infty w h⟩
  rcases embed_sub hf hx2 with h3 | h3
  · exact disjoint_left.1 hd hx h3
  · exact hx0 h3

end CriticalFK.P227
#print axioms CriticalFK.P227.tame_ae
