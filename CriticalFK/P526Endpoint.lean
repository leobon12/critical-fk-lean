import CriticalFK.P526Contra
import CriticalFK.S02ExistingProofs

/-! P526: one rigid extraction of the failures and the end of the contradiction (pp. 179--180). -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P526
open I01

instance seedLaw_prob : IsProbabilityMeasure seedLaw := ⟨by
  unfold seedLaw; rw [Measure.restrict_apply_univ, Real.volume_Ico]; simp⟩

instance seedsLaw_prob : IsProbabilityMeasure seedsLaw := by unfold seedsLaw; infer_instance

theorem finiteLaw_fst (k : ℕ) (S : Set (ST1.Sample (ST4.size k))) :
    finiteLaw k (Prod.fst ⁻¹' S) = ST1.sampleMeasure (ST4.size k) S := by
  unfold finiteLaw
  rw [← prod_univ, Measure.prod_prod, measure_univ, mul_one]

/-- A rigid common extraction inside any sequence of sizes. -/
theorem rigid_extraction (hE : CommonExtractionExists) (hR : P9_9) (n : ℕ → ℕ)
    (hn : Tendsto n atTop atTop) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (x : SpatialData Ω) (s : ℕ → ℕ) (ξ : Ioi (0:ℝ))
      (D : ST2.DGMetric) (c : ℝ≥0), StrictMono s ∧ x.index = n ∘ s ∧ IsCommonExtraction x ∧
        ST2.IsCriticalDG ξ D ∧ 0 < c ∧ LocallyRigid x ξ D c := by
  obtain ⟨ξ, D, hD⟩ := S02.criticalMetricExists_proved
  obtain ⟨Ω, mΩ, x, s, hs, hidx, hx⟩ := hE b b_pos n hn
  obtain ⟨lo, hi, hlo, _, h⟩ := hR.2 ξ D hD
  obtain ⟨r, c, hr, hlc, _, hxr, hloc⟩ := h Ω x hx
  refine ⟨Ω, mΩ, x.restrict r, s ∘ r, ξ, D, c, hs.comp hr, ?_, hxr, hD, hlo.trans_le hlc, hloc⟩
  change x.index ∘ r = _
  rw [hidx]; rfl

variable {Ω : Type} [MeasurableSpace Ω]

/-- Probabilities of finite events are read on the common space. -/
theorem law_preimage_le {x : SpatialData Ω} (hx : IsCommonExtraction x) (j : ℕ)
    (S : Set (I01.FiniteSample (x.index j))) :
    x.law (x.finite j ⁻¹' S) ≤ finiteLaw (x.index j) S := by
  rw [← (hx.1.2.2.1 j).2]
  exact Measure.le_map_apply (hx.1.2.2.1 j).1.aemeasurable S

theorem law_preimage {x : SpatialData Ω} (hx : IsCommonExtraction x) (j : ℕ)
    {S : Set (S19.FiniteSample (x.index j))} (hS : MeasurableSet S) :
    x.law {ω | samp x ω j ∈ S} = ST1.sampleMeasure (S19.size (x.index j)) S := by
  refine Eq.trans ?_ (finiteLaw_fst (x.index j) S)
  rw [← (hx.1.2.2.1 j).2]
  exact (Measure.map_apply (hx.1.2.2.1 j).1 (measurable_fst hS)).symm

theorem samp_measurable {x : SpatialData Ω} (hx : IsCommonExtraction x) (j : ℕ) :
    Measurable fun ω => samp x ω j := measurable_fst.comp (hx.1.2.2.1 j).1

theorem index_tendsto {x : SpatialData Ω} (hx : IsCommonExtraction x) :
    Tendsto x.index atTop atTop := hx.1.1.tendsto_atTop

theorem b_tendsto (hR : P9_9) : Tendsto b atTop atTop := by
  obtain ⟨ξ, D, hD⟩ := S02.criticalMetricExists_proved
  exact (hR.1 ξ D hD).2.comp (P70.B_tendsto.comp (tendsto_add_atTop_nat 1))

theorem padded_ae (hT : TrunkRealization) {x : SpatialData Ω} (hx : IsCommonExtraction x) :
    ∀ᵐ ω ∂x.law, AllPadded x ω := by
  refine ae_all_iff.mpr ?_
  intro j
  have h := hT (x.index j)
  rw [← (hx.1.2.2.1 j).2] at h
  filter_upwards [ae_of_ae_map (hx.1.2.2.1 j).1.aemeasurable h] with ω hω i
  have hi : trk x ω j i ∈ sphereTrunks (x.finite j ω) := List.getElem_mem _
  obtain ⟨z, hz, hz'⟩ := List.mem_map.mp hi
  rw [← hz']
  exact (hω.2.1 z hz).2

/-- Some trunk of band at most `K` rests for a time `h` in a set of diameter `δ`. -/
def Rests (n K : ℕ) (h δ : ℝ) : Set (I01.FiniteSample n) :=
  {y | ∃ i : Fin (sphereTrunks y).length, (sphereTrunks y)[i].band ≤ K ∧
    ∃ a b : ℝ, 0 ≤ a ∧ a + h ≤ b ∧ b ≤ (sphereTrunks y)[i].lifetime ∧
      ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
        ST1.rho ((sphereTrunks y)[i].curve u) ((sphereTrunks y)[i].curve v) ≤ δ}

/-- Some trunk of band at most `K` has a cost above `e b` within a time `δ`. -/
def Jumps (n K : ℕ) (e δ : ℝ) : Set (I01.FiniteSample n) :=
  {y | ∃ i : Fin (sphereTrunks y).length,
    (sphereTrunks y)[i].band ≤ K ∧ ∃ u ∈ Icc 0 (sphereTrunks y)[i].lifetime,
    ∃ v ∈ Icc 0 (sphereTrunks y)[i].lifetime, |u-v| ≤ δ ∧
      e * b n < S19.primalDistance y.1
        ((trunkReader y.2 n).blue y.1 i u) ((trunkReader y.2 n).blue y.1 i v)}

theorem tail_sum {η : ℝ} (hη : 0 < η) :
    ∑' m : ℕ, ENNReal.ofReal (η / 4 * (1/2)^m) < ENNReal.ofReal η := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)
    (summable_geometric_two.mul_left _), tsum_mul_left, tsum_geometric_two]
  exact (ENNReal.ofReal_lt_ofReal_iff hη).mpr (by linarith)

theorem U10_10_contradiction_core (hE : CommonExtractionExists) (hR : P9_9) (hP : P8_5)
    (hD0 : ∀ ξ D, ST2.IsCriticalDG ξ D →
      ST2.CompletedMetricRealization ST2.Pcrit D (ST2.criticalMetric D))
    (hT : TrunkRealization) (hA : U10_10_approximation) (hM : U10_10_trunks)
    (hN : U10_10_nonconstant) (hO : U10_10_circuits) (hL : Lifetimes) (hW : LowerAE) :
    I01.U10_10_contradiction := by
  intro ε hε η hη
  by_contra hcon
  push Not at hcon
  have hstep : ∀ k : ℕ, ∃ n ≥ k, ENNReal.ofReal η < ST1.sampleMeasure (S19.size n)
      (S19.EndpointFailure b n (1 / ((k:ℝ) + 1)) ε) := fun k =>
    frequently_atTop.mp (hcon _ (by positivity)) k
  choose n hn hfail using hstep
  obtain ⟨Ω, mΩ, x, s, ξ, D, c, hs, hidx, hx, hD, hc, hloc⟩ := rigid_extraction hE hR n
    (tendsto_atTop_mono hn tendsto_id)
  have hprob : IsProbabilityMeasure x.law := hx.1.2.1
  let q : ℕ → ℝ := fun m => η / 4 * (1/2)^m
  have hq : ∀ m, 0 < q m := fun m => by positivity
  obtain ⟨K, M, hKM⟩ := hA (q 0) (hq 0) (ε/8) (by linarith)
  obtain ⟨ρ, hρ, hlife⟩ := hL K (q 1) (hq 1)
  choose δ hδ hmod using fun m : ℕ => hM.2 K (1 / ((m:ℝ)+1)) (by positivity) (q (m+2) / 2)
    (half_pos (hq _))
  choose δ' hδ' hrest using fun m : ℕ => hN K (1 / ((m:ℝ)+1)) (by positivity) (q (m+2) / 2)
    (half_pos (hq _))
  let B : ℕ → ℕ → Set Ω := fun m j => match m with
    | 0 => x.finite j ⁻¹' (trunkApproximation (x.index j) (ε/8) K M)ᶜ
    | 1 => x.finite j ⁻¹' {y | ∃ i : Fin (sphereTrunks y).length,
        (sphereTrunks y)[i].band ≤ K ∧ (sphereTrunks y)[i].lifetime < ρ}
    | m+2 => x.finite j ⁻¹' (Jumps (x.index j) K (1 / ((m:ℝ)+1)) (δ m) ∪
        Rests (x.index j) K (1 / ((m:ℝ)+1)) (δ' m))
  have hB : ∀ m, ∀ᶠ j in atTop, x.law (B m j) ≤ ENNReal.ofReal (q m) := by
    intro m
    match m with
    | 0 => exact ((index_tendsto hx).eventually hKM).mono fun j hj => (law_preimage_le hx j _).trans hj
    | 1 => exact ((index_tendsto hx).eventually hlife).mono fun j hj => (law_preimage_le hx j _).trans hj
    | m+2 =>
      filter_upwards [(index_tendsto hx).eventually (hmod m), (index_tendsto hx).eventually (hrest m)] with j h1 h2
      refine (law_preimage_le hx j _).trans ((measure_union_le _ _).trans ((add_le_add h1 h2).trans_eq ?_))
      rw [← ENNReal.ofReal_add (half_pos (hq _)).le (half_pos (hq _)).le, add_halves]
  have hF : ∀ j, MeasurableSet {ω | samp x ω j ∈
      S19.EndpointFailure b (x.index j) (1 / ((s j:ℝ) + 1)) ε} := fun j =>
    samp_measurable hx j (P508.endpointFailure_measurable b _ _ _)
  have hFm : ∀ j, ENNReal.ofReal η ≤ x.law {ω | samp x ω j ∈
      S19.EndpointFailure b (x.index j) (1 / ((s j:ℝ) + 1)) ε} := fun j => by
    rw [law_preimage hx j (P508.endpointFailure_measurable b _ _ _), hidx]
    exact (hfail (s j)).le
  obtain ⟨ω, ⟨g1, g2, g3, g4, g6⟩, r, hr, hbad, hgood⟩ := exists_sample x.law hF hFm hB
    (tail_sum hη) ((padded_ae hT hx).and ((flagFine_ae hP x hx).and
      ((isDist_ae x hx D (hD0 ξ D hD)).and ((hW Ω x hx ξ D hD c hc hloc).and
        (circuits_ae hO x hx ξ D hD c hc hloc)))))
  obtain ⟨N, hN₀⟩ := eventually_atTop.mp ((hgood 0).and (hgood 1))
  choose u v huv hduv using hbad
  obtain ⟨z, _, χ, hχ, hz⟩ := (isCompact_univ (X := ST1.Sphere)).tendsto_subseq
    (x := fun k => loc x ω (r k) (u k)) (fun _ => mem_univ _)
  have hr' : StrictMono fun k => r (χ (k + N)) := fun a b h => hr (hχ (by omega))
  have hχN : ∀ k, N ≤ χ (k + N) := fun k => (Nat.le_add_left _ _).trans (hχ.id_le _)
  have hz1 : Tendsto (fun k => loc x ω (r (χ (k+N))) (u (χ (k+N)))) atTop (𝓝 z) :=
    hz.comp (tendsto_add_atTop_nat N)
  have hz2 : Tendsto (fun k => loc x ω (r (χ (k+N))) (v (χ (k+N)))) atTop (𝓝 z) := by
    refine tendsto_of_tendsto_of_dist hz1 ?_
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => huv (χ (k+N))) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (hs.comp hr').tendsto_atTop
  have hto : Tendsto (fun k => χ (k+N)) atTop atTop :=
    hχ.tendsto_atTop.comp (tendsto_add_atTop_nat N)
  have hmv : MovesAlong x ω (fun k => r (χ (k + N))) K :=
    ⟨δ', hδ', fun m => (hto.eventually (hgood (m+2))).mono fun k hk i hi h => hk (Or.inr ⟨i, hi, h⟩)⟩
  have hcm : CostModulus x ω (fun k => r (χ (k + N))) K := by
    intro e he
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt he
    refine ⟨δ m, hδ m, ?_⟩
    filter_upwards [hto.eventually (hgood (m+2))] with k hk i hi a ha a' ha' haa
    refine le_trans ?_ hm.le
    unfold cost
    rw [div_le_iff₀ (b_pos _)]
    by_contra hlt
    exact hk (Or.inl ⟨i, hi, a, ha, a', ha', haa, not_le.mp hlt⟩)
  obtain ⟨k, hk⟩ := joined hc g3 g2 g4 g1 g6 hr' hmv hcm hρ hε
    (fun k i hi => by
      by_contra hlt
      exact (hN₀ _ (hχN k)).2 ⟨i, hi, not_le.mp hlt⟩)
    (fun k u => by
      have h := (hN₀ _ (hχN k)).1
      have h' : x.finite (r (χ (k+N))) ω ∈ trunkApproximation (x.index (r (χ (k+N)))) (ε/8) K M :=
        not_not.mp h
      obtain ⟨i, hi, t, ht, hle⟩ := h'.2 u
      refine ⟨i, hi, t, ht, ?_⟩
      unfold cost
      rw [div_le_iff₀ (b_pos _)]
      exact hle)
    ((b_tendsto hR).comp ((index_tendsto hx).comp hr'.tendsto_atTop))
    (fun k => u (χ (k+N))) (fun k => v (χ (k+N))) z hz1 hz2
  exact absurd (hduv (χ (k+N))) (not_lt.mpr hk)

end CriticalFK.P526
