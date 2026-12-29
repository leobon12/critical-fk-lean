import CriticalFK.P801Defs
import CriticalFK.P201Green
import CriticalFK.P223Standard
import IGBlueprint.Lib.N26_1FinPlate

/-! Countably many stable windows separate compact sets from open sets. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint Metric LQGMetric QuantumZipper
open IGBlueprint.Lib.N26_1Fin
open scoped Classical ENNReal
namespace CriticalFK.P1150
open P801

def onto (U : Window) (φ : Test (⊤ : Window)) (h : tsupport φ ⊆ points U) : Test U :=
  ⟨φ, φ.contDiff, φ.hasCompactSupport, h⟩

theorem exists_room {A : Set ℂ} (hA : Bornology.IsBounded A) (φ ψ : Test (⊤ : Window)) :
    ∃ U : Window, Bornology.IsBounded (points U) ∧ A ⊆ points U ∧
      tsupport φ ⊆ points U ∧ tsupport ψ ⊆ points U := by
  obtain ⟨R, _, hR⟩ := ((hA.union φ.hasCompactSupport.isCompact.isBounded).union
    ψ.hasCompactSupport.isCompact.isBounded).subset_ball_lt 0 0
  exact ⟨⟨ball 0 R, isOpen_ball⟩, isBounded_ball,
    (subset_union_left.trans subset_union_left).trans hR,
    (subset_union_right.trans subset_union_left).trans hR, subset_union_right.trans hR⟩

theorem cov_nonneg {V : Window} (hV : Bornology.IsBounded (points V)) (φ : Test (⊤ : Window)) :
    0 ≤ greenCov (points V) φ φ := by
  obtain ⟨U, hU, hVU, h1, _⟩ := exists_room hV φ φ
  exact P201.gv_nonneg hU (W := V) hVU (onto U φ h1)

theorem cov_mono {V W : Window} (hW : Bornology.IsBounded (points W)) (h : V ≤ W)
    (φ : Test (⊤ : Window)) : greenCov (points V) φ φ ≤ greenCov (points W) φ φ := by
  obtain ⟨U, hU, hVU, h1, _⟩ := exists_room hW φ φ
  exact P201.gv_mono hU h hVU (onto U φ h1)

theorem two_mul_le {f g : ℂ → ℝ} (hf : Continuous f) (hf' : HasCompactSupport f)
    (hg : Continuous g) (hg' : HasCompactSupport g) {C : ℝ} (hC : 0 < C) :
    2 * ∫ z, f z * g z ≤ C⁻¹ * (∫ z, f z ^ 2) + C * ∫ z, g z ^ 2 := by
  have hs1 : HasCompactSupport fun z => f z ^ 2 := hf'.comp_left (g := fun x : ℝ => x ^ 2) (by simp)
  have hs2 : HasCompactSupport fun z => g z ^ 2 := hg'.comp_left (g := fun x : ℝ => x ^ 2) (by simp)
  have hi1 : Integrable fun z => f z ^ 2 := (hf.pow 2).integrable_of_hasCompactSupport hs1
  have hi2 : Integrable fun z => g z ^ 2 := (hg.pow 2).integrable_of_hasCompactSupport hs2
  have hi3 : Integrable fun z => f z * g z :=
    (hf.mul hg).integrable_of_hasCompactSupport hg'.mul_left
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi1.const_mul _) (hi2.const_mul _)]
  have hi4 : Integrable fun z => C⁻¹ * f z ^ 2 + C * g z ^ 2 :=
    (hi1.const_mul C⁻¹).add (hi2.const_mul C)
  have hi5 : Integrable fun z => 2 * (f z * g z) := hi3.const_mul 2
  refine integral_mono hi5 hi4 fun z => ?_
  have h0 : C⁻¹ * f z ^ 2 + C * g z ^ 2 - 2 * (f z * g z) = C⁻¹ * (f z - C * g z) ^ 2 := by
    field_simp
    ring
  have h2 : 0 ≤ C⁻¹ * (f z - C * g z) ^ 2 := by positivity
  simp only
  linarith

theorem cov_L2 {B : Window} (hB : Bornology.IsBounded (points B)) :
    ∃ C : ℝ, 0 < C ∧ ∀ V : Window, V ≤ B → ∀ φ : Test (⊤ : Window),
      greenCov (points V) φ φ ≤ C * ∫ z, φ z ^ 2 := by
  obtain ⟨C, hC, hP⟩ := P201.poincare hB
  refine ⟨C, hC, fun V hV φ => le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨U, hU, hBU, h1, _⟩ := exists_room hB φ φ
  obtain ⟨f, hf, hle⟩ := P201.dual_ge hU (W := V) (hV.trans hBU) (onto U φ h1) hε
  have hle' : greenCov (points V) φ φ - ε ≤
    2 * (∫ z, f z * φ z) - dirichletEnergyOn (points V) f := hle
  have hfB := hP f (P201.zs_mono hV hf)
  have hen : dirichletEnergyOn (points B) f = dirichletEnergyOn (points V) f :=
    P201.energy_sub hV hf
  rw [hen] at hfB
  have hk := two_mul_le hf.1.continuous hf.2.1 φ.continuous φ.hasCompactSupport hC
  have h3 : C⁻¹ * (∫ z, f z ^ 2) ≤ dirichletEnergyOn (points V) f :=
    (inv_mul_le_iff₀ hC).2 hfB
  generalize greenCov (points V) φ φ = a at *
  generalize dirichletEnergyOn (points V) f = b at *
  generalize ∫ z, f z * φ z = c at *
  generalize C⁻¹ * (∫ z, f z ^ 2) = d at *
  generalize C * ∫ z, φ z ^ 2 = e at *
  linarith

theorem sqrt_cov_le {V : Window} (hV : Bornology.IsBounded (points V))
    (φ ψ : Test (⊤ : Window)) : √(greenCov (points V) φ φ) ≤
      √(greenCov (points V) ψ ψ) + √(greenCov (points V) (φ - ψ : Test (⊤ : Window)) (φ - ψ : Test (⊤ : Window))) := by
  obtain ⟨U, hU, hVU, h1, h2⟩ := exists_room hV φ ψ
  have hz : ZBAdmissible U := zbAdmissible_of_isBounded hU
  have key : ∀ a b : Test U, √(greenCov (points V) (a + b : Test U) (a + b : Test U)) ≤
      √(greenCov (points V) a a) + √(greenCov (points V) b b) := fun a b => by
    simp only [greenCov_eq hz (A := V) hVU, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _),
      ambientRiesz_add hz (A := V) hVU]
    exact norm_add_le _ _
  have h := key (onto U ψ h2) (onto U φ h1 - onto U ψ h2)
  rw [add_sub_cancel] at h
  exact h

/-- Finite unions of rational disks, with all radii enlarged by `t`. -/
def fam (F : Finset ((ℚ × ℚ) × ℚ)) (t : ℝ) : Window :=
  ⟨⋃ i ∈ F, ball (MoT.S05M2.rpt i.1) ((i.2 : ℝ) + t), isOpen_biUnion fun _ _ => isOpen_ball⟩

theorem fam_mem {F : Finset ((ℚ × ℚ) × ℚ)} {t : ℝ} {z : ℂ} :
    z ∈ points (fam F t) ↔ ∃ i ∈ F, dist z (MoT.S05M2.rpt i.1) < (i.2 : ℝ) + t := by
  change z ∈ ⋃ i ∈ F, ball (MoT.S05M2.rpt i.1) ((i.2 : ℝ) + t) ↔ _
  simp only [mem_iUnion, mem_ball, exists_prop]

theorem fam_mono (F : Finset ((ℚ × ℚ) × ℚ)) {t t' : ℝ} (h : t ≤ t') : fam F t ≤ fam F t' := by
  intro z hz
  obtain ⟨i, hi, hd⟩ := fam_mem.1 hz
  exact fam_mem.2 ⟨i, hi, by linarith⟩

theorem fam_bounded (F : Finset ((ℚ × ℚ) × ℚ)) (t : ℝ) : Bornology.IsBounded (points (fam F t)) :=
  (Bornology.isBounded_biUnion_finset F).2 fun _ _ => isBounded_ball

theorem fam_closure_sub (F : Finset ((ℚ × ℚ) × ℚ)) (t : ℝ) :
    closure (points (fam F t)) ⊆ ⋃ i ∈ F, closedBall (MoT.S05M2.rpt i.1) ((i.2 : ℝ) + t) := by
  refine closure_minimal (iUnion₂_mono fun _ _ => ball_subset_closedBall) ?_
  exact F.finite_toSet.isClosed_biUnion fun _ _ => isClosed_closedBall

theorem fam_closure (F : Finset ((ℚ × ℚ) × ℚ)) {t t' : ℝ} (h : t < t') :
    closure (points (fam F t)) ⊆ points (fam F t') := by
  intro z hz
  obtain ⟨i, hi, hd⟩ := mem_iUnion₂.1 (fam_closure_sub F t hz)
  exact fam_mem.2 ⟨i, hi, (mem_closedBall.1 hd).trans_lt (by linarith)⟩

/-- A countable family of tests which is dense in mean square. -/
theorem exists_dense_tests : ∃ S : Set (Test (⊤ : Window)), S.Countable ∧
    ∀ φ : Test (⊤ : Window), ∀ δ > 0, ∃ ψ ∈ S, ∫ z, (φ - ψ) z ^ 2 < δ := by
  have hm : ∀ φ : Test (⊤ : Window), MemLp φ 2 (volume : Measure ℂ) := fun φ =>
    φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  let i : Test (⊤ : Window) → Lp ℝ 2 (volume : Measure ℂ) := fun φ => (hm φ).toLp φ
  have hs : TopologicalSpace.IsSeparable (range i) := TopologicalSpace.IsSeparable.of_separableSpace _
  obtain ⟨c, hc1, hc2, hc3⟩ := hs.exists_countable_dense_subset
  choose! g hg using fun x (hx : x ∈ c) => hc1 hx
  refine ⟨g '' c, hc2.image g, fun φ δ hδ => ?_⟩
  obtain ⟨x, hx, hd⟩ := Metric.mem_closure_iff.1 (hc3 ⟨φ, rfl⟩) (√δ) (Real.sqrt_pos.2 hδ)
  refine ⟨g x, mem_image_of_mem g hx, ?_⟩
  have hi : ∫ z, (φ - g x) z ^ 2 = ‖i (φ - g x)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hm (φ - g x)).coeFn_toLp] with z hz
    change _ = inner ℝ ((hm (φ - g x)).toLp _ z) ((hm (φ - g x)).toLp _ z)
    rw [hz]
    simp [sq]
  rw [hi]
  have hn : ‖i (φ - g x)‖ < √δ := by
    have h1 : i (φ - g x) = i φ - i (g x) := MemLp.toLp_sub (hm φ) (hm (g x))
    rw [h1, ← dist_eq_norm, hg x hx]
    exact hd
  calc _ < √δ ^ 2 := pow_lt_pow_left₀ hn (norm_nonneg _) two_ne_zero
    _ = δ := Real.sq_sqrt hδ.le

theorem fam_stable {S : Set (Test (⊤ : Window))}
    (hS : ∀ φ : Test (⊤ : Window), ∀ δ > 0, ∃ ψ ∈ S, ∫ z, (φ - ψ) z ^ 2 < δ)
    {F : Finset ((ℚ × ℚ) × ℚ)} {t : ℝ}
    (ht : ∀ ψ ∈ S, ContinuousAt (fun u => greenCov (points (fam F u)) ψ ψ) t) :
    StableWindow (fam F t) := by
  intro φ ε hε
  obtain ⟨C, hC, hL⟩ := cov_L2 (fam_bounded F (t + 1))
  set x := √(greenCov (points (fam F t)) φ φ) with hx
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  set δ := min 1 (ε / (6 * x + 9)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : (6 * x + 9) * δ ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  obtain ⟨ψ, hψ, hd⟩ := hS φ (δ ^ 2 / C) (by positivity)
  have hd' : C * ∫ z, (φ - ψ) z ^ 2 ≤ δ ^ 2 := by
    rw [mul_comm]; exact ((lt_div_iff₀ hC).1 hd).le
  have hsym : ∫ z, (ψ - φ) z ^ 2 = ∫ z, (φ - ψ) z ^ 2 := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    change (ψ z - φ z) ^ 2 = (φ z - ψ z) ^ 2
    ring
  have hn := (ht ψ hψ).eventually (gt_mem_nhds
    (show greenCov (points (fam F t)) ψ ψ < greenCov (points (fam F t)) ψ ψ + δ ^ 2 by
      linarith [pow_pos hδ0 2]))
  obtain ⟨u, ⟨hu1, hu2⟩⟩ := ((hn.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (show t < t + 1 by linarith))).exists
  refine ⟨fam F u, fam_bounded F u, fam_closure F hu2.1, ?_⟩
  have hb1 : √(greenCov (points (fam F u)) (φ - ψ : Test (⊤ : Window)) (φ - ψ : Test (⊤ : Window))) ≤ δ :=
    Real.sqrt_le_iff.2 ⟨hδ0.le, (hL _ (fam_mono F hu2.2.le) (φ - ψ)).trans hd'⟩
  have hb2 : √(greenCov (points (fam F t)) (ψ - φ : Test (⊤ : Window)) (ψ - φ : Test (⊤ : Window))) ≤ δ :=
    Real.sqrt_le_iff.2 ⟨hδ0.le, (hL _ (fam_mono F (by linarith)) (ψ - φ)).trans (hsym ▸ hd')⟩
  have h1 := sqrt_cov_le (fam_bounded F u) φ ψ
  have h2 := sqrt_cov_le (fam_bounded F t) ψ φ
  have h3 : √(greenCov (points (fam F u)) ψ ψ) ≤ √(greenCov (points (fam F t)) ψ ψ) + δ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have := Real.sq_sqrt (cov_nonneg (fam_bounded F t) ψ)
    nlinarith [Real.sqrt_nonneg (greenCov (points (fam F t)) ψ ψ)]
  have h4 : √(greenCov (points (fam F u)) φ φ) ≤ x + 3 * δ := by linarith
  have h5 : greenCov (points (fam F u)) φ φ ≤ (x + 3 * δ) ^ 2 := by
    have h6 := Real.sq_sqrt (cov_nonneg (fam_bounded F u) φ)
    have h7 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h4 2
    linarith
  have h8 : x ^ 2 = greenCov (points (fam F t)) φ φ := Real.sq_sqrt (cov_nonneg (fam_bounded F t) φ)
  nlinarith

/-- A countable family of bounded stable windows which separates compact
sets from the complements of their neighbourhoods. -/
theorem exists_stable_family : ∃ W : ℕ → Window,
    (∀ n, StableWindow (W n) ∧ Bornology.IsBounded (points (W n))) ∧
    ∀ K O : Set ℂ, IsCompact K → IsOpen O → K ⊆ O →
      ∃ n, K ⊆ points (W n) ∧ closure (points (W n)) ⊆ O := by
  obtain ⟨S, hSc, hS⟩ := exists_dense_tests
  have hgood : ∀ (F : Finset ((ℚ × ℚ) × ℚ)) (m : ℕ), ∃ t : ℝ, 0 < t ∧ t < 1 / ((m : ℝ) + 1) ∧
      ∀ ψ ∈ S, ContinuousAt (fun u => greenCov (points (fam F u)) ψ ψ) t := by
    intro F m
    have hc : (⋃ ψ ∈ S, {t : ℝ | ¬ ContinuousAt (fun u => greenCov (points (fam F u)) ψ ψ) t}).Countable :=
      hSc.biUnion fun ψ _ => Monotone.countable_not_continuousAt fun a b hab =>
        cov_mono (fam_bounded F b) (fam_mono F hab) ψ
    have hne : (Ioo (0 : ℝ) (1 / ((m : ℝ) + 1)) \ ⋃ ψ ∈ S,
        {t : ℝ | ¬ ContinuousAt (fun u => greenCov (points (fam F u)) ψ ψ) t}).Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hn
      exact Cardinal.Real.Ioo_countable_iff.not.2 (not_le.2 Nat.one_div_pos_of_nat) (hc.mono hn)
    obtain ⟨t, ht, hn⟩ := hne
    refine ⟨t, ht.1, ht.2, fun ψ hψ => ?_⟩
    by_contra h
    exact hn (mem_iUnion₂.2 ⟨ψ, hψ, h⟩)
  choose t ht0 ht1 ht using hgood
  obtain ⟨e, he⟩ := exists_surjective_nat (Finset ((ℚ × ℚ) × ℚ) × ℕ)
  refine ⟨fun n => fam (e n).1 (t (e n).1 (e n).2), fun n =>
    ⟨fam_stable hS (ht _ _), fam_bounded _ _⟩, fun K O hK hO hKO => ?_⟩
  have hx : ∀ x ∈ K, ∃ i : (ℚ × ℚ) × ℚ, x ∈ ball (MoT.S05M2.rpt i.1) (i.2 : ℝ) ∧ (0 : ℝ) < i.2 ∧
      closedBall (MoT.S05M2.rpt i.1) (i.2 : ℝ) ⊆ O := by
    intro x hx
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO x (hKO hx)
    obtain ⟨r, hr0, hr⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 2 by positivity)
    obtain ⟨q, hq⟩ := P223.dense_rpt'.exists_dist_lt x hr0
    refine ⟨(q, r), hq, hr0, fun y hy => hb ?_⟩
    have h1 : dist y (MoT.S05M2.rpt q) ≤ r := hy
    rw [mem_ball]
    calc dist y x ≤ dist y (MoT.S05M2.rpt q) + dist (MoT.S05M2.rpt q) x := dist_triangle _ _ _
      _ < ε := by rw [dist_comm (MoT.S05M2.rpt q) x]; linarith
  choose! f hf1 hf0 hf2 using hx
  obtain ⟨T, hT, hTc⟩ := hK.elim_nhds_subcover (fun x => ball (MoT.S05M2.rpt (f x).1) ((f x).2 : ℝ))
    fun x hx => isOpen_ball.mem_nhds (hf1 x hx)
  let F := T.image f
  have hF : ∀ i ∈ F, (0 : ℝ) < i.2 ∧ closedBall (MoT.S05M2.rpt i.1) (i.2 : ℝ) ⊆ O := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hi
    exact ⟨hf0 x (hT x hx), hf2 x (hT x hx)⟩
  have hKc : IsCompact (⋃ i ∈ F, closedBall (MoT.S05M2.rpt i.1) (i.2 : ℝ)) :=
    F.isCompact_biUnion fun _ _ => isCompact_closedBall _ _
  obtain ⟨δ, hδ, hth⟩ := hKc.exists_cthickening_subset_open hO (iUnion₂_subset fun i hi => (hF i hi).2)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  obtain ⟨n, hn⟩ := he (F, m)
  have hlt := (ht1 F m).trans hm
  refine ⟨n, fun x hx => ?_, fun z hz => ?_⟩
  · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hTc hx)
    simp only [hn]
    exact fam_mem.2 ⟨f y, Finset.mem_image_of_mem f hy, (mem_ball.1 hxy).trans (by linarith [ht0 F m])⟩
  · simp only [hn] at hz
    obtain ⟨i, hi, hd⟩ := mem_iUnion₂.1 (fam_closure_sub _ _ hz)
    refine hth (cthickening_mono hlt.le _ (cthickening_subset_of_subset _
      (subset_iUnion₂ (s := fun (i : (ℚ × ℚ) × ℚ) (_ : i ∈ F) =>
        closedBall (MoT.S05M2.rpt i.1) (i.2 : ℝ)) i hi) ?_))
    rw [cthickening_closedBall (ht0 F m).le (hF i hi).1.le]
    rwa [add_comm]

#print axioms exists_stable_family

end CriticalFK.P1150
