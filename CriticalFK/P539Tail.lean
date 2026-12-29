import CriticalFK.P539Regauge
import CriticalFK.P191Uniformized
import CriticalFK.P191Placement
import CriticalFK.P266Observables

/-! P539: the comparisons are properties of the tail of a sequence of finite maps, and pass to subsequences. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P539
open I01 S09 ST3

/-- A placement of one finite map with all its loops. -/
structure Shown (z : PalmSample) where
  H : Source (markOf z).1 ≃ₜ ST3.Sphere
  pos : PositivePlacement (markOf z).1 H
  tour : SourceLoop (markOf z).1 → ParametrizedLoop
  tour_spec : ∀ i, Function.Injective (tour i) ∧ range (tour i) = H ''
    ST1.interfaceTrace (ST1.representative (markOf z).1.2.1).1.val (ST1.representative (markOf z).1.2.1).2 i
  mark : ParametrizedLoop
  mark_spec : Function.Injective mark ∧ range mark = H ''
    ST1.interfaceTrace (ST1.representative (markOf z).1.2.1).1.val (ST1.representative (markOf z).1.2.1).2 (markOf z).2.1

theorem shown_exists (z : PalmSample) : Nonempty (Shown z) := by
  obtain ⟨H, η, h1, h2⟩ := P191.everySamplePlaced_of (P191.FinitePlacement_of P266.FiniteSetup_of) (markOf z).1
  exact ⟨⟨H, h1, η, h2, η (markOf z).2.1, h2 _⟩⟩

abbrev Exhibit := Σ z : PalmSample, Shown z

/-- Placements of one sequence serve every sequence with the same tail. -/
theorem fill {z z' : ℕ → PalmSample} {t : ℕ → ℕ} (h : ∀ᶠ n in atTop, z' n = z (t n)) (d : ∀ n, Shown (z n)) :
    ∃ d' : ∀ n, Shown (z' n), ∀ᶠ n in atTop, (⟨z' n,d' n⟩ : Exhibit) = ⟨z (t n),d (t n)⟩ := by
  have h1 (n) : ∃ e : Shown (z' n), z' n = z (t n) → (⟨z' n,e⟩ : Exhibit) = ⟨z (t n),d (t n)⟩ := by
    by_cases hn : z' n = z (t n)
    · rw [hn]; exact ⟨d (t n), fun _ => rfl⟩
    · exact ⟨(shown_exists _).some, fun h => (hn h).elim⟩
  choose d' hd' using h1
  exact ⟨d', h.mono fun n hn => hd' n hn⟩

theorem tail_all {p : ℝ → Exhibit → Prop} {σ σ' : ℕ → Exhibit} {t : ℕ → ℕ} (ht : Tendsto t atTop atTop)
    (h : ∀ᶠ n in atTop, σ' n = σ (t n)) (hp : ∀ ε > 0, ∀ᶠ n in atTop, p ε (σ n)) : ∀ ε > 0, ∀ᶠ n in atTop, p ε (σ' n) := by
  intro ε hε
  filter_upwards [h, ht.eventually (hp ε hε)] with n h1 h2
  rw [h1]; exact h2

theorem tail_lim {X : Type*} [TopologicalSpace X] {a : X} {f : Exhibit → X} {σ σ' : ℕ → Exhibit} {t : ℕ → ℕ}
    (ht : Tendsto t atTop atTop) (h : ∀ᶠ n in atTop, σ' n = σ (t n)) (hp : Tendsto (fun n => f (σ n)) atTop (𝓝 a)) :
    Tendsto (fun n => f (σ' n)) atTop (𝓝 a) :=
  (hp.comp ht).congr' (h.mono fun _ hn => (congrArg f hn).symm)

variable {S : SphereMarked} {z z' : ℕ → PalmSample} {t : ℕ → ℕ}

theorem tail_area {σ σ' : ℕ → Exhibit} {ν : Measure ST3.Sphere} (ht : Tendsto t atTop atTop)
    (h : ∀ᶠ n in atTop, σ' n = σ (t n))
    (hp : FiniteWeakly (fun n => placedArea (markOf (σ n).1).1 (σ n).2.H) ν) :
    FiniteWeakly (fun n => placedArea (markOf (σ' n).1).1 (σ' n).2.H) ν :=
  ⟨fun n => have := P192.placedArea_prob (markOf (σ' n).1).1 (σ' n).2.H; inferInstance, hp.2.1, fun f hf hb =>
    tail_lim (f := fun e => ∫ x, f x ∂placedArea (markOf e.1).1 e.2.H) ht h (hp.2.2 f hf hb)⟩

/-- The matching clause for one map. -/
def Matches (y : SphereSample) (ε : ℝ) (e : Exhibit) : Prop :=
  ∃ (A : Set (SourceLoop (markOf e.1).1)) (B : Set (Occurrence y.1.2)) (f : A ≃ B),
    (∀ i : A, dLoop (loopOf (e.2.tour i.val)) (occurrenceLoop (f i).val) < ε ∧
      |(S03.bluePerimeter (ST1.representative (markOf e.1).1.2.1) i.val : ℝ) / S03.B (markOf e.1).1.1 -
        intrinsicLength y.1.1 (occurrenceLoop (f i).val)| < ε ∧
      |(S03.redPerimeter (ST1.representative (markOf e.1).1.2.1) i.val : ℝ) / S03.B (markOf e.1).1.1 -
        intrinsicLength y.1.1 (occurrenceLoop (f i).val)| < ε) ∧
    (∀ i, i ∉ A → (loopOf (e.2.tour i)).diameter ≤ ε) ∧ ∀ j, j ∉ B → (occurrenceLoop j).diameter ≤ ε

theorem tail_normalizes (ht : Tendsto t atTop atTop) (h : ∀ᶠ n in atTop, z' n = z (t n)) (hz : Normalizes z S) :
    Normalizes z' S := by
  obtain ⟨H, h1, h2, h3, ⟨η, hη, h4⟩, h5, h6⟩ := hz
  obtain ⟨d', hd'⟩ := fill h fun n => ⟨H n, h1 n, η n, hη n, η n (markOf (z n)).2.1, hη n _⟩
  let σ : ℕ → Exhibit := fun n => ⟨z n,⟨H n, h1 n, η n, hη n, η n (markOf (z n)).2.1, hη n _⟩⟩
  let σ' : ℕ → Exhibit := fun n => ⟨z' n,d' n⟩
  have hσ : ∀ᶠ n in atTop, σ' n = σ (t n) := hd'
  refine ⟨fun n => (d' n).H, fun n => (d' n).pos, ?_, tail_area ht hσ h3, ⟨fun n => (d' n).tour,
    fun n => (d' n).tour_spec, ?_⟩, fun k => ?_, ?_⟩
  · exact tail_all (σ := σ) (σ' := σ') (p := fun ε e => ∀ f : ST1.Flag (markOf e.1).1.1, ∀ p q : ST1.Triangle,
      rho (e.2.H (ST1.flagInclusion _ f p)) (e.2.H (ST1.flagInclusion _ f q)) < ε) ht hσ h2
  · exact tail_all (σ := σ) (σ' := σ') (p := Matches S.1) ht hσ h4
  · exact tail_lim (σ := σ) (σ' := σ') (f := fun e => e.2.H (e.1.2.1.1.2.val k)) ht hσ (h5 k)
  · rw [Metric.tendstoUniformly_iff] at h6 ⊢
    exact tail_all (σ := σ) (σ' := σ') (p := fun ε e => ∀ w, dist (S16.prescribedNormalization S.1.2 w)
      (ST4.uniformization (ST1.representative e.1.2.1.1.1).1 e.1.2.1.1.2 (e.2.H.symm w)) < ε) ht hσ h6

theorem tail_marked (ht : Tendsto t atTop atTop) (h : ∀ᶠ n in atTop, z' n = z (t n))
    (hz : MarkedComparison (fun j => markOf (z j)) S) : MarkedComparison (fun j => markOf (z' j)) S := by
  obtain ⟨H, ζ, h1, h2, h3, ⟨η, hη, h4⟩, hζ, h5, h6, h7, h8, h9⟩ := hz
  obtain ⟨d', hd'⟩ := fill h fun n => ⟨H n, h1 n, η n, hη n, ζ n, hζ n⟩
  let σ : ℕ → Exhibit := fun n => ⟨z n,⟨H n, h1 n, η n, hη n, ζ n, hζ n⟩⟩
  let σ' : ℕ → Exhibit := fun n => ⟨z' n,d' n⟩
  have hσ : ∀ᶠ n in atTop, σ' n = σ (t n) := hd'
  refine ⟨fun n => (d' n).H, fun n => (d' n).mark, fun n => (d' n).pos, ?_, tail_area ht hσ h3,
    ⟨fun n => (d' n).tour, fun n => (d' n).tour_spec, ?_⟩, fun n => (d' n).mark_spec, ?_, fun side => ?_, fun k => ?_,
    fun flip => ?_, ?_⟩
  · exact tail_all (σ := σ) (σ' := σ') (p := fun ε e => ∀ f : ST1.Flag (markOf e.1).1.1, ∀ p q : ST1.Triangle,
      rho (e.2.H (ST1.flagInclusion _ f p)) (e.2.H (ST1.flagInclusion _ f q)) < ε) ht hσ h2
  · exact tail_all (σ := σ) (σ' := σ') (p := Matches S.1) ht hσ h4
  · exact tail_lim (σ := σ) (σ' := σ') (f := fun e => dLoop (loopOf e.2.mark) S.2.1) ht hσ h5
  · exact tail_lim (σ := σ) (σ' := σ') (f := fun e =>
      (placedArea (markOf e.1).1 e.2.H (S08.sideDomain (loopOf e.2.mark) side)).toReal) ht hσ (h6 side)
  · exact tail_lim (σ := σ) (σ' := σ') (f := fun e => e.2.H (e.1.2.1.1.2.val k)) ht hσ (h7 k)
  · exact tail_lim (σ := σ) (σ' := σ') (f := fun e => markedFillingArea (markOf e.1)
      (if flip then !(markOf e.1).2.2 else (markOf e.1).2.2)) ht hσ (h8 flip)
  · exact tail_lim (σ := σ) (σ' := σ') (f := fun e => (markedDegree (markOf e.1) : ℝ) / S03.B (markOf e.1).1.1) ht hσ h9

end CriticalFK.P539
