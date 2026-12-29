import IGBlueprint.Lib.N29_7FinDense
import IGBlueprint.Lib.N21_1DiskCutoff
import IGBlueprint.Lib.N25_2Pin
import CriticalFK.P1210Green

/-! P1318: a countable list of cutoffs, and a countable list of nonnegative tests which is dense,
with supports inside each open set, for all fields and for the mass. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory TopologicalSpace IGBlueprint
open scoped Distributions
namespace CriticalFK.P1318
open LQGMetric IGBlueprint.Lib.N29_7Fin

abbrev Idx : Type := Finset (countableBasis ℂ) × ℕ

instance : Countable Idx := inferInstanceAs (Countable (Finset (countableBasis ℂ) × ℕ))

/-- Countably many cutoffs serve every compact subset of every open set. -/
theorem exists_cuts : ∃ ρ : Idx → PlaneTest, (∀ c z, 0 ≤ ρ c z ∧ ρ c z ≤ 1) ∧
    ∀ (O : Window) (K : Set ℂ), IsCompact K → K ⊆ points O →
      ∃ c, tsupport (ρ c) ⊆ points O ∧ ∀ z ∈ K, ρ c z = 1 := by
  choose χ h1 h2 using Lib.N21_1Pair.exists_disk_cutoffs
  refine ⟨fun c => ⟨χ (piece c.1) c.2, (χ (piece c.1) c.2).contDiff,
    (χ (piece c.1) c.2).hasCompactSupport, subset_univ _⟩, fun c z => h1 _ _ z, ?_⟩
  intro O K hK hKO
  obtain ⟨s, hs, hsO⟩ := exists_piece hK O.isOpen hKO
  obtain ⟨n, hn⟩ := (h2 (piece s) K hK hs).exists
  exact ⟨(s, n), (χ (piece s) n).tsupport_subset.trans hsO, fun z hz => hn hz⟩

/-- The product of two tests. -/
def mulT (φ ρ : PlaneTest) : PlaneTest :=
  ⟨fun z => φ z * ρ z, φ.contDiff.mul ρ.contDiff, φ.hasCompactSupport.mul_right, subset_univ _⟩

theorem mulT_apply (φ ρ : PlaneTest) (z : ℂ) : mulT φ ρ z = φ z * ρ z := rfl

theorem tsupport_mulT_left (φ ρ : PlaneTest) : tsupport (mulT φ ρ) ⊆ tsupport φ :=
  tsupport_mul_subset_left

theorem tsupport_mulT_right (φ ρ : PlaneTest) : tsupport (mulT φ ρ) ⊆ tsupport ρ :=
  tsupport_mul_subset_right

/-- The mass is the value of a field. -/
theorem exists_massField : ∃ M : PlaneField, ∀ φ : PlaneTest, M φ = mass φ :=
  ⟨shift 0 1, fun φ => by
    rw [Lib.N25_2Pin.shift_apply]
    show (0 : ℝ) + 1 * _ = _
    rw [zero_add, one_mul]⟩

/-- **A countable dense list of nonnegative tests.** -/
theorem exists_tests : ∃ f : Idx × ℕ → PlaneTest, (∀ i z, 0 ≤ f i z) ∧
    ∀ (A : Window) (φ : PlaneTest), (∀ z, 0 ≤ φ z) → tsupport φ ⊆ points A →
      ∃ i : ℕ → Idx × ℕ, (∀ n, tsupport (f (i n)) ⊆ points A) ∧
        ∀ g : PlaneField, Tendsto (fun n => g (f (i n))) atTop (𝓝 (g φ)) := by
  let K : Idx → Compacts ℂ := fun c => exhaustK (piece c.1) c.2
  let S : ∀ c, Set 𝓓^{⊤}_{K c}(ℂ, ℝ) := fun c => {ψ | ∀ z, 0 ≤ ψ z}
  have hne : ∀ c, Nonempty (S c) := fun c => ⟨⟨0, fun _ => le_rfl⟩⟩
  have hKt : ∀ c, (K c : Set ℂ) ⊆ (⊤ : Opens ℂ) := fun _ _ _ => trivial
  refine ⟨fun i => TestFunction.ofSupportedIn (hKt i.1) (denseSeq (S i.1) i.2).1,
    fun i z => (denseSeq (S i.1) i.2).2 z, ?_⟩
  intro A φ h0 hφ
  obtain ⟨s, hs, hsA⟩ := exists_piece φ.hasCompactSupport.isCompact A.isOpen hφ
  obtain ⟨n, hn⟩ := exists_exhaustK_superset (piece s) φ.hasCompactSupport.isCompact hs
  let c : Idx := (s, n)
  let ψ : S c := ⟨⟨φ, φ.contDiff, fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hn h)⟩, h0⟩
  have hψ : TestFunction.ofSupportedIn (hKt c) ψ.1 = φ := by ext; rfl
  obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.1 (denseRange_denseSeq (S c) ψ)
  choose k hk using hu
  refine ⟨fun m => (c, k m), fun m => ?_, fun g => ?_⟩
  · refine (closure_minimal (fun z hz => ?_) (K c).isCompact.isClosed).trans
      ((exhaustK_subset (piece s) n).trans hsA)
    by_contra hn
    exact hz ((denseSeq (S c) (k m)).1.zero_on_compl hn)
  · have hc : Continuous fun χ : S c => g (TestFunction.ofSupportedIn (hKt c) χ.1) :=
      ((map_continuous g).comp (TestFunction.ofSupportedInCLM ℝ (hKt c)).continuous).comp
        continuous_subtype_val
    have h1 := (hc.tendsto ψ).comp hut
    simp only [hψ] at h1
    refine h1.congr fun m => ?_
    show g (TestFunction.ofSupportedIn (hKt c) (u m).1) = _
    rw [← hk m]

end CriticalFK.P1318
