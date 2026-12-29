import CriticalFK.P508Placement
import CriticalFK.P368Flags
import CriticalFK.P418Flag
import CriticalFK.P266Interfaces
import CriticalFK.S02

/-! P526: words for the endpoint argument (pp. 179--180) and the selection of one sample point. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P526
open I01

variable {Ω : Type} [MeasurableSpace Ω]

theorem rho_eq (p q : ST1.Sphere) : ST1.rho p q = dist p q := rfl

/-- Place of a vertex (named by a dart) in the j-th map. -/
def loc (x : SpatialData Ω) (ω : Ω) (j : ℕ) (u : S19.FiniteDart (x.index j)) : ST1.Sphere :=
  S19.location (x.finite j ω).1 u

/-- Graph distance in the j-th map, in the unit of the paper. -/
def cost (x : SpatialData Ω) (ω : Ω) (j : ℕ) (u v : S19.FiniteDart (x.index j)) : ℝ :=
  S19.primalDistance (x.finite j ω).1 u v / b (x.index j)

/-- The completed metric of the limit surface. -/
def refd (x : SpatialData Ω) (D : ST2.DGMetric) (ω : Ω) : ST2.SphereDistance :=
  ST2.criticalMetric D (x.state ω).1

/-- An honest distance. -/
def IsDist (d : ST2.SphereDistance) : Prop :=
  (∀ p, d (p,p) = 0) ∧ (∀ p q, d (p,q) = 0 → p = q) ∧ (∀ p q, d (p,q) = d (q,p)) ∧
    ∀ p q r, d (p,r) ≤ d (p,q) + d (q,r)

theorem IsDist.nonneg {d : ST2.SphereDistance} (h : IsDist d) (p q : ST1.Sphere) : 0 ≤ d (p,q) := by
  have h1 := h.2.2.2 p q p
  rw [h.1, h.2.2.1 q p] at h1
  linarith

/-- Lower comparison for ALL vertex pairs, along every subsequence of this sample point. -/
def LowerAll (x : SpatialData Ω) (D : ST2.DGMetric) (c : ℝ≥0) (ω : Ω) : Prop :=
  ∀ r : ℕ → ℕ, StrictMono r → ∀ u v : (k : ℕ) → S19.FiniteDart (x.index (r k)),
    ∀ p q : ST1.Sphere, Tendsto (fun k => loc x ω (r k) (u k)) atTop (𝓝 p) →
      Tendsto (fun k => loc x ω (r k) (v k)) atTop (𝓝 q) →
      ∀ B : ℝ, (∀ k, cost x ω (r k) (u k) (v k) ≤ B) → (c : ℝ) * refd x D ω (p,q) ≤ B

/-- Upper comparison with free vertices near two arbitrary points. -/
def UpperFree (x : SpatialData Ω) (D : ST2.DGMetric) (c : ℝ≥0) (ω : Ω) : Prop :=
  ∀ p q : ST1.Sphere, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
    ∃ u v : S19.FiniteDart (x.index j), dist (loc x ω j u) p < ε ∧ dist (loc x ω j v) q < ε ∧
      cost x ω j u v ≤ (c : ℝ) * refd x D ω (p,q) + ε

theorem primalDistance_self {n : ℕ} (s : S19.FiniteSample n) (u : S19.FiniteDart n) :
    S19.primalDistance s u u = 0 := by simp [S19.primalDistance, ST1.graphDistance]

theorem primalDistance_comm {n : ℕ} (s : S19.FiniteSample n) (u v : S19.FiniteDart n) :
    S19.primalDistance s u v = S19.primalDistance s v u := by
  simp only [S19.primalDistance, ST1.graphDistance, SimpleGraph.dist_comm]

theorem primalDistance_nonneg {n : ℕ} (s : S19.FiniteSample n) (u v : S19.FiniteDart n) :
    0 ≤ S19.primalDistance s u v := Nat.cast_nonneg _

/-- One sample point for infinitely many sizes at once. Bad events may be arbitrary sets. -/
theorem exists_sample (μ : Measure Ω) [IsProbabilityMeasure μ] {F : ℕ → Set Ω}
    (hF : ∀ j, MeasurableSet (F j)) {η : ℝ≥0∞} (hη : ∀ j, η ≤ μ (F j))
    {B : ℕ → ℕ → Set Ω} {θ : ℕ → ℝ≥0∞} (hB : ∀ m, ∀ᶠ j in atTop, μ (B m j) ≤ θ m)
    (hθ : ∑' m, θ m < η) {P : Ω → Prop} (hP : ∀ᵐ ω ∂μ, P ω) :
    ∃ ω, P ω ∧ ∃ r : ℕ → ℕ, StrictMono r ∧ (∀ k, ω ∈ F (r k)) ∧
      ∀ m, ∀ᶠ k in atTop, ω ∉ B m (r k) := by
  choose J hJ using fun m => eventually_atTop.mp (hB m)
  let H : ℕ → ℕ → Set Ω := fun m j => if J m ≤ j then toMeasurable μ (B m j) else ∅
  have hH : ∀ m j, MeasurableSet (H m j) := fun m j => by
    dsimp only [H]; split_ifs
    · exact measurableSet_toMeasurable _ _
    · exact MeasurableSet.empty
  have hHm : ∀ m j, μ (H m j) ≤ θ m := fun m j => by
    dsimp only [H]; split_ifs with h
    · rw [measure_toMeasurable]; exact hJ m j h
    · simp
  let C : ℕ → Set Ω := fun j => F j \ ⋃ m, H m j
  have hC : ∀ j, MeasurableSet (C j) := fun j => (hF j).diff (MeasurableSet.iUnion fun m => hH m j)
  have hCm : ∀ j, η - ∑' m, θ m ≤ μ (C j) := fun j =>
    (tsub_le_tsub (hη j) ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun m => hHm m j))).trans
      le_measure_sdiff
  have hpos : 0 < η - ∑' m, θ m := tsub_pos_of_lt hθ
  have hlim : 0 < μ (limsup C atTop) := by
    refine hpos.trans_le ?_
    rw [limsup_eq_iInf_iSup_of_nat, iInf_eq_iInter]
    rw [(antitone_nat_of_succ_le fun n => ?_ : Antitone fun n => ⨆ i ≥ n, C i).measure_iInter]
    · refine le_iInf fun n => (hCm n).trans (measure_mono ?_)
      exact le_iSup₂_of_le n le_rfl le_rfl
    · intro n
      exact (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hC i).nullMeasurableSet
    · exact ⟨0, measure_ne_top _ _⟩
    · exact iSup₂_le fun i hi => le_iSup₂_of_le i ((Nat.le_succ n).trans hi) le_rfl
  have hne : (limsup C atTop ∩ {ω | P ω}).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have h0 : μ (limsup C atTop) ≤ μ {ω | P ω}ᶜ := measure_mono fun ω hω hp => by
      have : ω ∈ (∅ : Set Ω) := h ▸ ⟨hω, hp⟩
      exact this
    exact absurd (h0.trans_eq (ae_iff.mp hP)) (not_le.mpr hlim)
  obtain ⟨ω, hω, hp⟩ := hne
  rw [mem_limsup_iff_frequently_mem] at hω
  obtain ⟨r, hr, hr'⟩ := extraction_of_frequently_atTop hω
  refine ⟨ω, hp, r, hr, fun k => (hr' k).1, fun m => ?_⟩
  filter_upwards [hr.tendsto_atTop.eventually (eventually_ge_atTop (J m))] with k hk hb
  exact (hr' k).2 (mem_iUnion.mpr ⟨m, by simpa only [H, ite_eq_left hk] using subset_toMeasurable _ _ hb⟩)

end CriticalFK.P526
