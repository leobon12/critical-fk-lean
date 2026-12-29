import CriticalFK.P214Peano
import CriticalFK.P202Measurable
import CriticalFK.P202Dirichlet
import CriticalFK.P202Fibre
import CriticalFK.S10StatementsFans
import IGBlueprint.Lib.N30_1CollarRestriction
import IGBlueprint.Lib.N27_3MeanChart
import IGBlueprint.Lib.N77_4Narrow
import IGBlueprint.Lib.N49_5FinPrM

/-! One half-layer of a Jordan window has finitely many cells of diameter at least `ε`. Used of L6.5: the null family
of the crosscuts (`FanCrosscuts`, third clause) and the identity of the fan trace with the half-layer. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P214
open S10

theorem mem_cdisc {z : ℂ} (h : ‖z‖ ≤ 1) : pt z ∈ closure disc := by
  rw [Lib.N77_4Narrow.pt_closedBall_eq]; exact ⟨z, mem_closedBall_zero_iff.2 h, rfl⟩

theorem norm_cis (u : ℝ) : ‖cis u‖ = 1 := Complex.norm_exp_ofReal_mul_I u

theorem rim_eq {f : SphereMap} {V : Region} (hf : Extended f disc V) (hi : InjOn f (closure disc)) :
    f '' unitCircle = frontier V := by
  refine Subset.antisymm ?_ (Lib.N30_1CollarRestriction.frontier_subset_image_unitCircle_sphere hf)
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
  have hzc := mem_cdisc hz1.le
  rw [hf.1.2.1.1.frontier_eq]
  refine ⟨?_, fun h => ?_⟩
  · have h1 : f '' closure disc ⊆ closure (f '' disc) := hf.2.image_closure
    rw [hf.1.2.2.1.image_eq] at h1
    exact h1 (mem_image_of_mem _ hzc)
  · obtain ⟨w, hw, he⟩ := hf.1.2.2.1.surjOn h
    have h2 := hi (subset_closure hw) hzc he
    subst h2
    obtain ⟨w', hw', h3⟩ := hw
    rw [P202.pt_inj h3] at hw'
    have := mem_ball_zero_iff.1 hw'
    linarith

/-- The rim of a Jordan window as a parametrized curve. -/
theorem rim_param {U : Window} (hU : IsJordanWindow U) : ∃ g : ℝ → Sph, Continuous g ∧
    g '' Icc 0 1 = frontier (onSphere U) ∧ InjOn g (Ico 0 1) := by
  obtain ⟨⟨f, hf, hi⟩, -⟩ := hU
  have hcis : Continuous fun u : ℝ => pt (cis (2 * Real.pi * u)) := by
    refine OnePoint.continuous_coe.comp ?_
    unfold cis; fun_prop
  have hmem : ∀ u : ℝ, pt (cis (2 * Real.pi * u)) ∈ closure disc := fun u => mem_cdisc (norm_cis _).le
  refine ⟨fun u => f (pt (cis (2 * Real.pi * u))), hf.2.comp_continuous hcis hmem, ?_, ?_⟩
  · rw [← rim_eq hf hi]
    ext y
    constructor
    · rintro ⟨u, -, rfl⟩
      exact ⟨_, ⟨_, mem_sphere_zero_iff_norm.2 (norm_cis _), rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
      have hp : 0 < 2 * Real.pi := by positivity
      let t := toIcoMod hp 0 z.arg
      have ht : t ∈ Ico 0 (2 * Real.pi) := by simpa using toIcoMod_mem_Ico hp 0 z.arg
      have hzt : cis t = z := by
        have h1 : t = z.arg - toIcoDiv hp 0 z.arg • (2 * Real.pi) := rfl
        have h2 : cis z.arg = z := by
          have := Complex.norm_mul_exp_arg_mul_I z
          rw [hz1, Complex.ofReal_one, one_mul] at this
          exact this
        rw [← h2]
        unfold cis
        rw [Complex.exp_eq_exp_iff_exists_int]
        refine ⟨-toIcoDiv hp 0 z.arg, ?_⟩
        rw [h1]; push_cast [zsmul_eq_mul]; ring
      refine ⟨t / (2 * Real.pi), ⟨by have := ht.1; positivity, ?_⟩, ?_⟩
      · rw [div_le_one hp]; exact ht.2.le
      · show f (pt (cis (2 * Real.pi * (t / (2 * Real.pi))))) = _
        rw [mul_div_cancel₀ _ hp.ne', hzt]
  · intro u hu v hv h
    have h1 := P202.pt_inj (hi (hmem u) (hmem v) h)
    have h2 := Lib.N27_3.cis_inj_of_mem h1 (by nlinarith [Real.pi_pos, hu.1, hu.2, hv.1, hv.2])
      (by nlinarith [Real.pi_pos, hu.1, hu.2, hv.1, hv.2])
    have hp : 2 * Real.pi ≠ 0 := by positivity
    exact mul_left_cancel₀ hp h2

/-- An ordinary source with an ordinary dense list of targets. -/
theorem exists_ordinary {U : Window} (hU : IsJordanWindow U) : ∃ x y, OrdinaryTargets U x y := by
  obtain ⟨g, hg, hr, hi⟩ := rim_param hU
  let R := {q : ℚ // (q : ℝ) ∈ Ioo (0 : ℝ) 1}
  have hinf : Infinite R := by
    refine Infinite.of_injective (fun n : ℕ => (⟨1 / (n + 2 : ℚ), by
      push_cast
      have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      constructor
      · positivity
      · rw [div_lt_one (by positivity)]; linarith⟩ : R)) fun m n h => ?_
    have h1 : 1 / (m + 2 : ℚ) = 1 / (n + 2 : ℚ) := congrArg Subtype.val h
    have hm : (m + 2 : ℚ) ≠ 0 := by positivity
    have hn : (n + 2 : ℚ) ≠ 0 := by positivity
    rw [div_eq_div_iff hm hn] at h1
    have h2 : (m : ℚ) = n := by linarith
    exact_mod_cast h2
  obtain ⟨e⟩ : Nonempty (ℕ ≃ R) := nonempty_equiv_of_countable
  have hR : ∀ q : R, ((q.1 : ℚ) : ℝ) ∈ Ico (0 : ℝ) 1 := fun q => ⟨q.2.1.le, q.2.2⟩
  have h01 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have hfr : ∀ t ∈ Ico (0 : ℝ) 1, g t ∈ frontier (onSphere U) := fun t ht => hr ▸ ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩
  refine ⟨g 0, fun n => g ((e n).1 : ℝ), hfr 0 h01, fun m n h => ?_, fun n => ⟨hfr _ (hR _), fun h => ?_⟩, ?_⟩
  · have h1 := hi (hR _) (hR _) h
    exact e.injective (Subtype.ext (by exact_mod_cast h1))
  · exact ((e n).2.1).ne' (hi (hR _) h01 h)
  · refine Subset.antisymm (closure_minimal ?_ isClosed_frontier) ?_
    · rintro _ ⟨n, rfl⟩; exact hfr _ (hR _)
    · rw [← hr]
      have hd : Icc (0 : ℝ) 1 ⊆ closure (range fun n => (((e n).1 : ℚ) : ℝ)) := by
        rw [← closure_Ioo zero_ne_one]
        refine closure_minimal (fun t ht => ?_) isClosed_closure
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show max 0 (t - ε) < t from max_lt ht.1 (by linarith))
        have hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨(le_max_left _ _).trans_lt h1, h2.trans ht.2⟩
        refine ⟨q, ⟨e.symm ⟨q, hq⟩, by simp⟩, ?_⟩
        rw [Real.dist_eq, abs_lt]
        have := (le_max_right (0 : ℝ) (t - ε)).trans_lt h1
        constructor <;> linarith
      calc g '' Icc 0 1 ⊆ g '' closure (range fun n => (((e n).1 : ℚ) : ℝ)) := image_mono hd
        _ ⊆ closure (g '' range fun n => (((e n).1 : ℚ) : ℝ)) := image_closure_subset_closure_image hg
        _ = _ := by rw [← range_comp]; rfl

/-- The cell on the sphere is a component of the complement of the trace. -/
theorem isComp_cell {U : Window} {A : Layer} (hfr : frontier (onSphere U) ⊆ pt '' A.trace) {i : ℕ}
    (hi : CellIndex U A i) : IsComp (pt '' A.trace)ᶜ (onSphere (cell U A i)) := by
  have hopen := P202.isOpen_onSphere U
  have hc : points (cell U A i) = connectedComponentIn (points U \ A.trace) (rationalPoint i) := P202.points_cell hi
  have hz : pt (rationalPoint i) ∈ (pt '' A.trace)ᶜ := by
    rintro ⟨w, hw, h⟩; exact hi.1.2 (P202.pt_inj h ▸ hw)
  refine ⟨pt (rationalPoint i), hz, ?_⟩
  have e : pt '' (points U \ A.trace) = onSphere U \ pt '' A.trace :=
    image_sdiff OnePoint.coe_injective _ _
  unfold onSphere
  rw [hc, MoT.S31T.image_comp hi.1, e]
  refine Subset.antisymm (connectedComponentIn_mono _ fun x hx => hx.2) ?_
  have hV := connectedComponentIn_subset (pt '' A.trace)ᶜ (pt (rationalPoint i))
  have hsub : connectedComponentIn (pt '' A.trace)ᶜ (pt (rationalPoint i)) ⊆ onSphere U :=
    Lib.N49_5Fin.conn_in isPreconnected_connectedComponentIn hopen
      ⟨_, mem_connectedComponentIn hz, ⟨_, hi.1.1, rfl⟩⟩
      (disjoint_left.2 fun x hx hx' => hV hx (hfr hx'))
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hz)
    fun x hx => ⟨hsub hx, hV hx⟩

/-- **Large cells of a layer whose trace is the closed union of the rim and a null family of excursions.** -/
theorem finite_large_cells {U : Window} (hU : IsJordanWindow U) {p : ℕ → Curve} (hp : FanCrosscuts U p) {A : Layer}
    (hA : fanTrace U p = pt '' A.trace) {ε : ℝ} (hε : 0 < ε) :
    {i | CellIndex U A i ∧ ε ≤ Metric.diam (closure (points (cell U A i)))}.Finite := by
  obtain ⟨g, hg, hr, -⟩ := rim_param hU
  have hK : PropS (fanTrace U p) := by
    unfold fanTrace
    rw [← hr]
    refine propS_attached hg.continuousOn (fun a ha => ?_) hp.2.2
    obtain ⟨n, s, t, -, -, -, -, h, -, -⟩ := ha
    rw [hr]; exact h
  have := locallyConnected_of_propS hK
  have hKc : IsCompact (fanTrace U p) := isClosed_closure.isCompact
  have hfr : frontier (onSphere U) ⊆ pt '' A.trace := hA ▸ subset_union_left.trans subset_closure
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ points U, ‖z‖ ≤ R := by
    obtain ⟨R, hR⟩ := hU.2.exists_norm_le
    exact ⟨max R 0, le_max_right _ _, fun z hz => (hR z hz).trans (le_max_left _ _)⟩
  set δ : ℝ := ε / 2 / (1 + R ^ 2) with hδ
  have hδ0 : 0 < δ := by positivity
  have hf := MoT.S31T.finite_large_comps hKc hδ0
  refine Set.Finite.of_finite_image (f := fun i => onSphere (cell U A i)) (hf.subset ?_) ?_
  · rintro _ ⟨i, ⟨hi, hd⟩, rfl⟩
    refine ⟨hA ▸ isComp_cell hfr hi, ?_⟩
    have hsub : points (cell U A i) ⊆ points U := P202.cell_le' U A i
    rw [Metric.diam_closure] at hd
    obtain ⟨z, hz, w, hw, hzw⟩ : ∃ z ∈ points (cell U A i), ∃ w ∈ points (cell U A i), ε / 2 < dist z w := by
      by_contra! h
      have := Metric.diam_le_of_forall_dist_le (half_pos hε).le h
      linarith
    refine lt_of_lt_of_le ?_ (Lib.N51_2Fin.le_diam (mem_image_of_mem pt hz) (mem_image_of_mem pt hw))
    refine lt_of_lt_of_le ?_ (Lib.CurveBorel.two_sarg_le_sdist _ _)
    have he : Lib.CurveBorel.sarg (pt z) (pt w) = ‖z - w‖ / (√(1 + ‖z‖ ^ 2) * √(1 + ‖w‖ ^ 2)) := rfl
    have hs : ∀ v ∈ points U, √(1 + ‖v‖ ^ 2) ≤ √(1 + R ^ 2) := fun v hv =>
      Real.sqrt_le_sqrt (by have := hR v hv; have := norm_nonneg v; nlinarith)
    have h1 : √(1 + ‖z‖ ^ 2) * √(1 + ‖w‖ ^ 2) ≤ 1 + R ^ 2 := by
      calc _ ≤ √(1 + R ^ 2) * √(1 + R ^ 2) :=
            mul_le_mul (hs z (hsub hz)) (hs w (hsub hw)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = _ := Real.mul_self_sqrt (by positivity)
    have h2 : ‖z - w‖ / (1 + R ^ 2) ≤ Lib.CurveBorel.sarg (pt z) (pt w) := by
      rw [he]; exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) h1
    rw [dist_eq_norm] at hzw
    have h3 : δ < ‖z - w‖ / (1 + R ^ 2) := div_lt_div_of_pos_right hzw (by positivity)
    have := Lib.CurveBorel.sarg_nonneg (pt z) (pt w)
    linarith
  · intro i hi j hj h
    have h1 : points (cell U A i) = points (cell U A j) := OnePoint.coe_injective.image_injective h
    have h2 : rationalPoint i ∈ points (cell U A i) := by
      rw [P202.cell_of_index hi.1]; exact MoT.S05M2.mem_cpt (by rw [P202.points_offL]; exact hi.1.1)
    exact P202.cell_unique h2 (h1 ▸ h2)

/-- **Null children of one half-layer.** -/
theorem null_children (h1 : L6_5_crosscuts) (h2 : L6_5_identification) {U : Window} (hU : IsJordanWindow U) (m : ℝ) :
    ∀ᵐ h ∂gffLaw U (fun _ => m * heightGap), ∀ ε > 0,
      {i | CellIndex U (halfLayer U m h) i ∧ ε ≤ Metric.diam (closure (points (cell U (halfLayer U m h) i)))}.Finite := by
  obtain ⟨x, y, hxy⟩ := exists_ordinary hU
  filter_upwards [h1.fixed hU m (fun _ => x) (fun _ => y) (fun _ => hxy),
    h2.fixed hU m (fun _ => x) (fun _ => y) (fun _ => hxy)] with h h3 h4 ε hε
  exact finite_large_cells hU (h3 0).1 (h4.1 0) hε

end CriticalFK.P214

#print axioms CriticalFK.P214.null_children
