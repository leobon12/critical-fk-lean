import CriticalFK.I01DefsSurface

/-! P1600: lower profile = upper profile, along subsequences. This replaces the convergence of the values at a fixed buffer in the
chart `marks` (`I01.HasSurfaceLimits`): the profiles do not change along a subsequence, and at one sample a subsequence
can be chosen along which all values converge. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal
namespace CriticalFK.P1600
open I01

/-- Lower and upper profile do not change along a subsequence if they agree. -/
theorem env_sub {A : ℕ → ℕ → ℝ≥0∞} (h : ⨆ k, liminf (A k) atTop = ⨆ k, limsup (A k) atTop) {s : ℕ → ℕ}
    (hs : StrictMono s) : ⨆ k, liminf (A k ∘ s) atTop = ⨆ k, liminf (A k) atTop ∧
      ⨆ k, limsup (A k ∘ s) atTop = ⨆ k, limsup (A k) atTop := by
  have h1 : ⨆ k, liminf (A k) atTop ≤ ⨆ k, liminf (A k ∘ s) atTop :=
    iSup_mono fun k => (liminf_le_liminf_of_le hs.tendsto_atTop).trans_eq (liminf_comp (A k) s atTop).symm
  have h2 : ⨆ k, liminf (A k ∘ s) atTop ≤ ⨆ k, limsup (A k ∘ s) atTop := iSup_mono fun k => liminf_le_limsup
  have h3 : ⨆ k, limsup (A k ∘ s) atTop ≤ ⨆ k, limsup (A k) atTop :=
    iSup_mono fun k => (limsup_comp (A k) s atTop).trans_le (limsup_le_limsup_of_le hs.tendsto_atTop)
  exact ⟨le_antisymm (h2.trans (h3.trans h.ge)) h1, le_antisymm h3 (h.ge.trans (h1.trans h2))⟩

/-- If all values converge, lower and upper profile agree. -/
theorem env_of_tendsto {A : ℕ → ℕ → ℝ≥0∞} (h : ∀ k, ∃ c, Tendsto (A k) atTop (𝓝 c)) :
    ⨆ k, liminf (A k) atTop = ⨆ k, limsup (A k) atTop :=
  iSup_congr fun k => (h k).elim fun _ hc => hc.liminf_eq.trans hc.limsup_eq.symm

/-- Countably many extended numbers converge along a common subsequence. -/
theorem exists_common {ι : Type*} [Countable ι] (A : ι → ℕ → ℝ≥0∞) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ i, ∃ c, Tendsto (A i ∘ s) atTop (𝓝 c) := by
  obtain ⟨c, s, hs, h⟩ := CompactSpace.tendsto_subseq fun (j : ℕ) (i : ι) => A i j
  exact ⟨s, hs, fun i => ⟨c i, tendsto_pi_nhds.1 h i⟩⟩

/-- The profiles are determined by the values. -/
theorem profiles_eq_of {u v : ℕ → StageValues} (h : ∀ a q, (⨆ k, liminf (fun j => (u j a q k).1) atTop =
      ⨆ k, liminf (fun j => (v j a q k).1) atTop ∧ ⨆ k, limsup (fun j => (u j a q k).1) atTop =
      ⨆ k, limsup (fun j => (v j a q k).1) atTop) ∧ ⨆ k, liminf (fun j => (u j a q k).2) atTop =
      ⨆ k, liminf (fun j => (v j a q k).2) atTop ∧ ⨆ k, limsup (fun j => (u j a q k).2) atTop =
      ⨆ k, limsup (fun j => (v j a q k).2) atTop) :
    (fun a q => (((⨆ k, liminf (fun j => (u j a q k).1) atTop, ⨆ k, limsup (fun j => (u j a q k).1) atTop),
      (⨆ k, liminf (fun j => (u j a q k).2) atTop, ⨆ k, limsup (fun j => (u j a q k).2) atTop)) :
        (ℝ≥0∞ × ℝ≥0∞) × (ℝ≥0∞ × ℝ≥0∞))) =
    fun a q => ((⨆ k, liminf (fun j => (v j a q k).1) atTop, ⨆ k, limsup (fun j => (v j a q k).1) atTop),
      (⨆ k, liminf (fun j => (v j a q k).2) atTop, ⨆ k, limsup (fun j => (v j a q k).2) atTop)) := by
  funext a q
  exact Prod.ext (Prod.ext (h a q).1.1 (h a q).1.2) (Prod.ext (h a q).2.1 (h a q).2.2)

variable {X : ℕ → Σ k : ℕ, FiniteSample k} {f : ℕ → C(ST1.Sphere, ST1.Sphere)} {T : CostUnits}

/-- **Profiles along a subsequence.** -/
theorem profilesOf_sub (h : ∀ a q, (profilesOf X f T a q).1.1 = (profilesOf X f T a q).1.2 ∧
      (profilesOf X f T a q).2.1 = (profilesOf X f T a q).2.2) {s : ℕ → ℕ} (hs : StrictMono s) :
    profilesOf (fun j => X (s j)) (fun j => f (s j)) (T.restrict s) = profilesOf X f T :=
  profiles_eq_of (u := fun j => valuesOf X f T (s j)) (v := valuesOf X f T) fun a q =>
    ⟨env_sub (A := fun k j => (valuesOf X f T j a q k).1) (h a q).1 hs,
      env_sub (A := fun k j => (valuesOf X f T j a q k).2) (h a q).2 hs⟩

/-- At one sample all values converge along some subsequence. -/
theorem exists_values (X : ℕ → Σ k : ℕ, FiniteSample k) (f : ℕ → C(ST1.Sphere, ST1.Sphere)) (T : CostUnits) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ v : StageValues, Tendsto (fun j => valuesOf X f T (s j)) atTop (𝓝 v) := by
  obtain ⟨v, s, hs, h⟩ := CompactSpace.tendsto_subseq (valuesOf X f T)
  exact ⟨s, hs, v, h⟩

variable {Ω : Type} [MeasurableSpace Ω]

theorem surfaceProfiles_restrict {x : RawSurfaceData Ω} {g : ReadChart} {ω : Ω}
    (h : ∀ a q, (surfaceProfiles g x T ω a q).1.1 = (surfaceProfiles g x T ω a q).1.2 ∧
      (surfaceProfiles g x T ω a q).2.1 = (surfaceProfiles g x T ω a q).2.2) {s : ℕ → ℕ} (hs : StrictMono s) :
    surfaceProfiles g (x.restrict s) (T.restrict s) ω = surfaceProfiles g x T ω := profilesOf_sub h hs

end CriticalFK.P1600
