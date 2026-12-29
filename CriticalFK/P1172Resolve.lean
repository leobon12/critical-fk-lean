import CriticalFK.P1172Defs
import CriticalFK.P914Good
import CriticalFK.P913Resolve
import CriticalFK.P655Measurable

/-! P1172: the resolution of a fine generation with fixed thresholds, in the SAME frame (`P914.uniform_of` changes the frame). -/
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1172
open S48 ST3

local instance closedsMS_res : MeasurableSpace (Closeds Sphere) := borel _
local instance closedsBS_res : BorelSpace (Closeds Sphere) := ⟨rfl⟩

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

/-- Every fine frame of the input `x` is resolved. -/
def Resolved (Φ : FanSpace T Z) (D : ℕ) (ε δ : ℝ) (x : FanInput) (z : Z) : Prop :=
  ∀ F : Frame x.1, I01.joinedDisk x.1.2 = some F.cap → SpatialNear δ (Φ.cells D z) F (Φ.rooted z []) → CallersNear Φ none D δ x F z →
    SpatialNear ε ∅ F (Φ.rooted z []) ∧ AreaNear ε ∅ F (Φ.rooted z [])

/-- The Borel form of `SpatialNear ε ∅ ∧ AreaNear ε ∅`. -/
def Test (Φ : FanSpace T Z) (ε : ℝ) {D : S08.Filling} (z : Z) (F : Frame D) : Prop :=
  (BoundaryNear ε F (Φ.rooted z []) ∧ FlagsNear ε (range fun i : Empty => (i.elim : Set ℂ)) F ∧
    P655.loopsFam ε (range fun i : Empty => (i.elim : Set ℂ)) F (Φ.rooted z [])) ∧ AreaNear ε ∅ F (Φ.rooted z [])

theorem test_iff {ε : ℝ} {D : S08.Filling} {z : Z} (hz : RegularDisk (Φ.rooted z [])) (F : Frame D) :
    Test Φ ε z F ↔ SpatialNear ε ∅ F (Φ.rooted z []) ∧ AreaNear ε ∅ F (Φ.rooted z []) := by
  unfold Test SpatialNear
  rw [P655.loopsFam_iff _ _ _ hz, range_eq_empty]

theorem test_measurable (h : IsFan Φ) {ε : ℝ} (hε : 0 < ε) {D : S08.Filling} (F : Frame D) :
    MeasurableSet {p : Z × P493.FrameCode F | Test Φ ε p.1 (p.2.frame F)} :=
  (P655.measurable_space F Prod.snd measurable_snd (fun p : Z × P493.FrameCode F => Φ.rooted p.1 [])
    ((P655.rooted_measurable h).comp measurable_fst) (I := Empty) (fun i _ => (i.elim : Set ℂ)) (fun i _ => (i.elim : Closeds Sphere))
    (fun i => i.elim) (fun i _ => i.elim) ε).inter
  (P655.measurable_area_near F Prod.snd measurable_snd (fun p : Z × P493.FrameCode F => Φ.rooted p.1 [])
    ((P655.rooted_measurable h).comp measurable_fst) hε.le)

theorem resolved_null (h : IsFan Φ) (D : ℕ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (x : FanInput) :
    NullMeasurableSet {z | Resolved Φ D ε δ x z} Φ.law := by
  obtain ⟨B, u⟩ := x
  cases hJ : I01.joinedDisk B.2 with
  | none =>
    convert P484.null_const (μ := Φ.law) True using 1
    ext z
    simp only [mem_ofPred_eq, iff_true]
    exact fun F hF => absurd (hF.symm.trans hJ) (by simp)
  | some J =>
    have hn := P655.null_case h (I := {a : List ℕ // a.length = D}) (fun a z => P655.vmap Φ z [] a.1 '' Metric.closedBall 0 1)
        (fun a => P655.cellK Φ a.1) (fun a => P655.measurable_cellK h a.1) (fun a z => P655.cellK_coe h a.1 z) none D hδ u J
        (fun z F => ¬ Test Φ ε z F) fun F => (test_measurable h hε F).compl
    refine hn.compl.congr ?_
    filter_upwards [P655.typical_ae h, P655.rooted_regular h] with z hz hr
    have hc : (range fun a : {a : List ℕ // a.length = D} => P655.vmap Φ z [] a.1 '' Metric.closedBall 0 1) = Φ.cells D z := by
      ext S
      constructor
      · rintro ⟨a, rfl⟩; exact ⟨a.1, a.2, ((P655.view_eq hz a.1 []).image_eq).symm⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, ha⟩, ((P655.view_eq hz a []).image_eq).symm⟩
    refine propext ?_
    change (¬ ∃ F : Frame B, _) ↔ Resolved Φ D ε δ (B, u) z
    rw [hc]
    constructor
    · intro H F hF h1 h2
      by_contra h3
      exact H ⟨F, Option.some.inj (hF.symm.trans hJ), h1, fun h4 => h3 ((test_iff hr F).1 h4), h2⟩
    · rintro H ⟨F, hF, h1, h2, h3⟩
      exact h2 ((test_iff hr F).2 (H F (by rw [hF]; exact hJ) h1 h3))

/-- Resolution at one sample, monotone in the depth, the tolerance and the perimeter. -/
theorem resolved_of {z : Z} (hn : P914.Nested Φ z) (h : P658.ResolvesAt Φ z) (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∃ δ > 0, ∃ N : ℕ, ∀ D' ≥ D, ∀ δ', 0 < δ' → δ' ≤ δ → ∀ x : FanInput, N ≤ x.1.1 → Resolved Φ D' ε δ' x z := by
  obtain ⟨D, -, δ, hδ, N, hN⟩ := h d ε hε
  refine ⟨D, δ, hδ, N, ?_⟩
  rintro D' hD δ' h0 hle ⟨B, u⟩ hx F hF h1 h2
  obtain ⟨g1, g2, -⟩ := hN (B, u) hx F hF (P492.spatialNear_mono hle (P914.spatialNear_family (hn D D' hD δ') h1))
    (P658.callersNear_mono h0 hle hD h2)
  exact ⟨g1, g2⟩

/-- **Fixed thresholds in the same frame.** -/
theorem uniform_frame (hΦ : IsFan Φ) (hres : ∀ᵐ z ∂Φ.law, P658.ResolvesAt Φ z) (d : ℕ) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ D : ℕ, d ≤ D ∧ ∃ δ > 0, δ ≤ ε / 2 ∧ ∃ N : ℕ, ∃ A : Set Z, MeasurableSet A ∧ Φ.law Aᶜ ≤ ENNReal.ofReal η ∧
      ∀ z ∈ A, ∀ x : FanInput, N ≤ x.1.1 → Resolved Φ D ε δ x z := by
  have := hΦ.2.2.2.1
  choose M hM using fun n => exists_nat_ge (1 / P914.tol ε n)
  choose S hS hrep using fun n => P914.exists_representatives none (d + n) (M n) (P914.tol_pos hε n)
  let G : ℕ → Set Z := fun n => {z | ∀ x ∈ S n, n ≤ x.1.1 → Resolved Φ (d + n) ε (2 * P914.tol ε n) x z}
  have hnull (n : ℕ) : NullMeasurableSet (G n) Φ.law := by
    have e : G n = ⋂ x ∈ S n, {z | n ≤ x.1.1 → Resolved Φ (d + n) ε (2 * P914.tol ε n) x z} := by ext z; simp [G]
    rw [e]
    refine NullMeasurableSet.biInter (hS n) fun x _ => ?_
    by_cases hx : n ≤ x.1.1
    · simpa only [hx, true_imp_iff] using resolved_null hΦ (d + n) hε (mul_pos two_pos (P914.tol_pos hε n)) x
    · simp only [hx, false_imp_iff, ofPred_true]; exact .univ
  have hev : ∀ᵐ z ∂Φ.law, ∀ᶠ n in atTop, z ∈ G n := by
    filter_upwards [hres, P914.nested_ae hΦ] with z hz hn
    obtain ⟨D, δ, hδ, N, h⟩ := resolved_of hn hz d hε
    have ht : Tendsto (fun n => 2 * P914.tol ε n) atTop (𝓝 0) := by simpa using (P914.tol_tendsto ε).const_mul 2
    filter_upwards [ht.eventually_lt_const hδ, eventually_ge_atTop D, eventually_ge_atTop N] with n h1 h2 h3
    exact fun x _ hx => h (d + n) (by omega) _ (mul_pos two_pos (P914.tol_pos hε n)) h1.le x (h3.trans hx)
  obtain ⟨n, hn⟩ := ((P492.measure_bad_tendsto hnull hev).eventually_lt_const (ENNReal.ofReal_pos.2 hη)).exists
  obtain ⟨A, hA, hAm, hAe⟩ := (hnull n).exists_measurable_subset_ae_eq
  refine ⟨d + n, by omega, P914.tol ε n, P914.tol_pos hε n, (P914.tol_le hε n).trans (by linarith), n, A, hAm, ?_, ?_⟩
  · rw [measure_congr hAe.compl]; exact hn.le
  · rintro z hz ⟨B, u⟩ hx F hF h1 h2
    obtain ⟨u', hu, hag⟩ := hrep n B u
    exact hA hz (B, u') hu hx F hF (P492.spatialNear_mono (by linarith [P914.tol_pos hε n]) h1)
      (P914.callersNear_transfer (P914.tol_pos hε n) (P914.tol_pos hε n).le (by linarith) (hM n) le_rfl (hag _ hF) h2)

#print axioms uniform_frame
end CriticalFK.P1172
