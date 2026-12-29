import PositiveQMetric.S03.RoutingBounds
import PositiveQMetric.S03.FilledHoles
import PositiveQMetric.S03.ClusterTail

/-! Lattice estimates with their actual dimensional hypotheses. The routing
proofs use `d ≥ 2`; the finite-range cluster tail needs no dimension bound. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Relation HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (latPt obox cbox roundLat)
open HigherDimLQGMetric.DGZ PositiveQMetric
open scoped ENNReal
namespace CriticalFK.P01.Routing
variable {d : ℕ}
theorem unique_infinite_good_component (hd : 2 ≤ d) {Good : Set (Zd d)}
    (hf : Goodᶜ.Finite) :
    IsOpenCluster Good (infCluster Good) ∧ (infCluster Good).Infinite ∧
      ∀ K, IsOpenCluster Good K → K.Infinite → K = infCluster Good := by
  obtain ⟨R, hR⟩ := exists_forall_withinInf_of_finite hf
  exact ⟨isOpenCluster_infCluster (by omega) hR,
    infinite_infCluster (by omega) hR,
    fun _ hK hi => eq_infCluster_of_infinite (by omega) hR hK hi⟩

/-- Lemma 3.2: every site is at lattice maximum distance at most `D+1`
from the infinite good component. -/
theorem infinite_good_component_dense (hd : 2 ≤ d) {Good : Set (Zd d)}
    (hf : Goodᶜ.Finite) {D : ℕ} (hs : SmallClusters Good D) (x : Zd d) :
    ∃ y ∈ infCluster Good, WithinInf ((D : ℤ) + 1) y x := by
  obtain ⟨R, hR⟩ := exists_forall_withinInf_of_finite hf
  obtain ⟨y, hnear, hy⟩ := holeLemma d (by omega) Good D hs x
  exact ⟨y, (infCluster_eq_freeSite (by omega) hR hs).symm ▸ hy, hnear⟩

/-- Lemma 3.2: endpoint-joining paths in an arbitrary open set suffice;
the open set need not be connected. The returned route is simple, so it
can subsequently be counted by a containing finite box. -/
theorem good_route_near (hd : 2 ≤ d) {Good : Set (Zd d)} (hf : Goodᶜ.Finite)
    {D : ℕ} (hs : SmallClusters Good D) {s : ℝ} (hsp : 0 < s)
    {V : Set (Rd d)} (hVo : IsOpen V) {u v : Zd d}
    (hu : u ∈ infCluster Good) (hv : v ∈ infCluster Good)
    (hjoin : JoinedIn V (latPt s u) (latPt s v)) :
    ∃ γ : List (Zd d), γ.Nodup ∧ γ.IsChain LAdj ∧ γ.head? = some u ∧
      γ.getLast? = some v ∧ ∀ z ∈ γ, z ∈ Good ∧
        ∃ w ∈ V, latPt s z ∈ obox w (((D : ℝ) + 2) * s) := by
  obtain ⟨R, hR⟩ := exists_forall_withinInf_of_finite hf
  let U := connectedComponentIn V (latPt s u)
  have huU : latPt s u ∈ U := mem_connectedComponentIn hjoin.source_mem
  have hvU : latPt s v ∈ U := by
    exact (isConnected_range hjoin.somePath.continuous).isPreconnected.subset_connectedComponentIn
      hjoin.somePath.source_mem_range (Set.range_subset_iff.mpr hjoin.somePath_mem)
      hjoin.somePath.target_mem_range
  obtain ⟨γ, hnd, hch, hhead, hlast, hmem⟩ := exists_path_near_of_mem_infCluster
    (by omega) hR hs hsp hVo.connectedComponentIn
    (isConnected_connectedComponentIn_iff.mpr hjoin.source_mem) hu hv huU hvU
  refine ⟨γ, hnd, hch, hhead, hlast, fun z hz => ?_⟩
  obtain ⟨hgood, w, hw, hzw⟩ := hmem z hz
  exact ⟨hgood, w, connectedComponentIn_subset V (latPt s u) hw, hzw⟩

theorem exists_infCluster_near_point (hd : 2 ≤ d) {Good : Set (Zd d)}
    (hf : Goodᶜ.Finite) {D : ℕ} (hs : SmallClusters Good D)
    {s : ℝ} (hsp : 0 < s) (x : Rd d) :
    ∃ v ∈ infCluster Good, ∀ i, |latPt s v i - x i| < ((D : ℝ) + 2) * s := by
  obtain ⟨v, hv, hnear⟩ := infinite_good_component_dense hd hf hs (roundLat s x)
  refine ⟨v, hv, fun i => ?_⟩
  have h1 := abs_latPt_sub_le_of_withinInf hsp.le hnear i
  have h2 := HigherDimLFPP.DGZ.abs_latPt_roundLat_sub_lt hsp x i
  have h3 := abs_sub_le (latPt s v i) (latPt s (roundLat s x) i) (x i)
  push_cast at h1
  nlinarith

theorem filled_hole_diameter_le {d : ℕ} (hd : 2 ≤ d) {Good : Set (Zd d)}
    (hf : Goodᶜ.Finite) {L : ℝ} (hL : 0 ≤ L)
    (hdiam : ∀ C, IsClosedCluster Good C →
      ∀ x ∈ C, ∀ y ∈ C, ∀ i, |(x i : ℝ) - (y i : ℝ)| ≤ L)
    {H : Set (Zd d)} (hH : ConnIn H LAdj) (havoid : H ⊆ (infCluster Good)ᶜ) :
    ∀ x ∈ H, ∀ y ∈ H, ∀ i, |(x i : ℝ) - (y i : ℝ)| ≤ L := by
  have hs := smallClusters_floor_of_bad_diameter hf hL hdiam
  obtain ⟨R, hR⟩ := exists_forall_withinInf_of_finite hf
  have he := infCluster_eq_freeSite (by omega) hR hs
  have hHstar : ConnIn H SAdj := by
    intro x hx y hy
    apply ReflTransGen.mono (r := StepIn H LAdj) (p := StepIn H SAdj) (fun a b hab =>
      ⟨hab.1, hab.2.1, hab.2.2.sAdj⟩) x y
    exact hH x hx y hy
  have hspan : ∀ x ∈ H, ∀ y ∈ H, WithinInf (⌊L⌋₊ : ℤ) x y := by
    intro x hx y hy
    by_contra hxy
    obtain ⟨z, hz, hzfree⟩ := freeSiteLemma d (by omega) Good ⌊L⌋₊ hs H hHstar
      ⟨x, hx, y, hy, hxy⟩
    exact havoid hz (he.symm ▸ hzfree)
  intro x hx y hy i
  have hh : |(x i : ℝ) - (y i : ℝ)| ≤ (⌊L⌋₊ : ℝ) := by
    exact_mod_cast hspan x hx y hy i
  exact hh.trans (Nat.floor_le hL)

private lemma largeBadComponent_subset_bad {Ω : Type*} {B : Zd d → Set Ω} {A : Finset (Zd d)} {L : ℝ} :
    largeBadComponent B A L ⊆ ⋃ z ∈ A, B z := by
  rintro ω ⟨z, hz, γ, δ, hγ, hδ, hγB, hδB, hdiam⟩
  exact mem_iUnion.2 ⟨z, mem_iUnion.2 ⟨hz, hγB z (by simp)⟩⟩

private lemma inv_two_pow_floor_le (L : ℝ) :
    (2⁻¹ : ℝ) ^ ⌊L / 4⌋₊ ≤ 2 * Real.exp (-(Real.log 2 / 4) * L) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn := Nat.lt_floor_add_one (L / 4)
  calc (2⁻¹ : ℝ) ^ ⌊L / 4⌋₊
      = Real.exp ((⌊L / 4⌋₊ : ℝ) * (-Real.log 2)) := by
        rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    _ ≤ Real.exp (Real.log 2 + -(Real.log 2 / 4) * L) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    _ = 2 * Real.exp (-(Real.log 2 / 4) * L) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

theorem finite_range_cluster_tail (_hd : 2 ≤ d) (R₀ : ℝ) (_hR₀ : 0 ≤ R₀) :
    ∃ p₀ c C : ℝ, 0 < p₀ ∧ p₀ < 1 ∧ 0 < c ∧ 0 < C ∧
      ∀ (Ω' : Type*) [MeasurableSpace Ω'] (P : Measure Ω') [IsProbabilityMeasure P]
        (B : Zd d → Set Ω'), (∀ z, MeasurableSet (B z)) →
        FiniteRangeLabels P B R₀ → (∀ z, (P (B z)).toReal ≤ p₀) →
        ∀ (A : Finset (Zd d)) (L : ℝ), 0 ≤ L →
          (P (largeBadComponent B A L)).toReal ≤ C * A.card * Real.exp (-c * L) := by
  let R : ℕ := ⌈R₀⌉₊
  let θ : ℝ := (2 * (3 : ℝ) ^ d)⁻¹
  let p₀ : ℝ := θ ^ ((R + 1) ^ d)
  have h3 : (1 : ℝ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
  have hθpos : 0 < θ := by dsimp [θ]; positivity
  have hθlt : θ < 1 := by
    dsimp [θ]
    rw [inv_lt_one₀ (by positivity)]
    linarith
  have hp₀ : 0 < p₀ := pow_pos hθpos _
  have hp₀1 : p₀ < 1 := pow_lt_one₀ hθpos.le hθlt (by positivity)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨p₀, Real.log 2 / 4, 2, hp₀, hp₀1, div_pos hlog (by norm_num), by norm_num, ?_⟩
  intro Ω' _ P _ B _hB hfr hmarg A L hL
  have hind : ProductBound P B (R : ℤ) := hfr.productBound (Nat.le_ceil R₀)
  have hε : ∀ z, P (B z) ≤ ENNReal.ofReal p₀ := fun z =>
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hp₀.le).2 (hmarg z)
  have hθ1 : ENNReal.ofReal θ ≤ 1 := ENNReal.ofReal_le_one.2 hθlt.le
  have hεθ : ENNReal.ofReal p₀ ≤ ENNReal.ofReal θ ^ ((R + 1) ^ d) := by
    simp only [p₀, ENNReal.ofReal_pow hθpos.le, le_refl]
  have hθprod : (3 : ℝ) ^ d * θ = (2 : ℝ)⁻¹ := by
    dsimp [θ]
    field_simp
  have hθ : (3 : ℝ≥0∞) ^ d * ENNReal.ofReal θ ≤ 2⁻¹ := by
    have heq : ENNReal.ofReal ((3 : ℝ) ^ d * θ) = (3 : ℝ≥0∞) ^ d * ENNReal.ofReal θ := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
      norm_num
    rw [← heq, hθprod, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  by_cases hL0 : L = 0
  · subst L
    have hb : P (largeBadComponent B A 0) ≤ (A.card : ℝ≥0∞) := by
      calc P (largeBadComponent B A 0) ≤ P (⋃ z ∈ A, B z) :=
            measure_mono largeBadComponent_subset_bad
        _ ≤ ∑ z ∈ A, P (B z) := measure_biUnion_finset_le _ _
        _ ≤ ∑ _z ∈ A, (1 : ℝ≥0∞) := Finset.sum_le_sum fun _ _ => prob_le_one
        _ = _ := by simp
    have hr : (P (largeBadComponent B A 0)).toReal ≤ (A.card : ℝ) := by
      simpa only [ENNReal.toReal_natCast] using ENNReal.toReal_mono (by simp) hb
    simp only [mul_zero, Real.exp_zero, mul_one]
    nlinarith [Nat.cast_nonneg (α := ℝ) A.card]
  · have hLp : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
    have hb := measure_largeBadComponent_le_peierls hε hind hθ1 hεθ hθ A hLp
    have hfin : (A.card : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ ⌊L / 4⌋₊ ≠ ⊤ :=
      ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top (by norm_num))
    have hr : (P (largeBadComponent B A L)).toReal ≤
        (A.card : ℝ) * (2⁻¹ : ℝ) ^ ⌊L / 4⌋₊ := by
      simpa using ENNReal.toReal_mono hfin hb
    calc (P (largeBadComponent B A L)).toReal
        ≤ (A.card : ℝ) * (2⁻¹ : ℝ) ^ ⌊L / 4⌋₊ := hr
      _ ≤ (A.card : ℝ) * (2 * Real.exp (-(Real.log 2 / 4) * L)) :=
        mul_le_mul_of_nonneg_left (inv_two_pow_floor_le L) (Nat.cast_nonneg _)
      _ = 2 * (A.card : ℝ) * Real.exp (-(Real.log 2 / 4) * L) := by ring


end CriticalFK.P01.Routing
