import CriticalFK.P1600Defs
import CriticalFK.P703Profiles

/-! P1600: if the readings converge in charts g j which are uniformly close to f j, then lower and upper profile agree in the
charts f j. This is what remains of the limits in the chart `marks`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1600
open I01

variable {X : ℕ → Σ k : ℕ, FiniteSample k} {f g : ℕ → C(ST1.Sphere, ST1.Sphere)}

theorem envelope_aux {A B : ℕ → ℕ → ℝ≥0∞} {v : ℕ → ℝ≥0∞} (h : ∀ k, Tendsto (fun j => B j k) atTop (𝓝 (v k)))
    (h1 : ∀ k, ∀ᶠ j in atTop, A j k ≤ B j (k + 1)) (h2 : ∀ k, ∀ᶠ j in atTop, B j k ≤ A j (k + 1)) :
    ⨆ k, liminf (fun j => A j k) atTop = ⨆ k, limsup (fun j => A j k) atTop := by
  refine le_antisymm (iSup_mono fun k => liminf_le_limsup) (iSup_le fun k => ?_)
  calc limsup (fun j => A j k) atTop ≤ limsup (fun j => B j (k + 1)) atTop := limsup_le_limsup (h1 k)
    _ = liminf (fun j => B j (k + 1)) atTop := (h (k + 1)).limsup_eq.trans (h (k + 1)).liminf_eq.symm
    _ ≤ liminf (fun j => A j (k + 2)) atTop := liminf_le_liminf (h2 (k + 1))
    _ ≤ _ := le_iSup (fun k => liminf (fun j => A j k) atTop) (k + 2)

theorem envelopes_of_near (T : CostUnits) {v : StageValues} (hfh : P703.Homeos f) (hgh : P703.Homeos g)
    (hg : Tendsto (valuesOf X g T) atTop (𝓝 v))
    (h : ∀ ε > 0, ∀ᶠ j in atTop, ∀ z, dist (f j z) (g j z) ≤ ε) : SameEnvelopes (profilesOf X f T) := by
  have hg' := fun a q k => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hg a) q) k
  have pos : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1) := fun k => by
    rw [sub_pos]; apply one_div_lt_one_div_of_lt <;> push_cast <;> [positivity; linarith]
  have h1 : ∀ a q k, ∀ᶠ j in atTop, (valuesOf X f T j a q k).1 ≤ (valuesOf X g T j a q (k + 1)).1 ∧
      (valuesOf X f T j a q k).2 ≤ (valuesOf X g T j a q (k + 1)).2 := fun a q k =>
    (h _ (pos k)).mono fun j hj => P703.values_le (X := X) T a q hfh hgh hj
  have h2 : ∀ a q k, ∀ᶠ j in atTop, (valuesOf X g T j a q k).1 ≤ (valuesOf X f T j a q (k + 1)).1 ∧
      (valuesOf X g T j a q k).2 ≤ (valuesOf X f T j a q (k + 1)).2 := fun a q k =>
    (h _ (pos k)).mono fun j hj => P703.values_le (X := X) (f := g) (g := f) T a q hgh hfh
      fun z => (dist_comm _ _).trans_le (hj z)
  intro a q
  exact ⟨envelope_aux (A := fun j k => (valuesOf X f T j a q k).1) (B := fun j k => (valuesOf X g T j a q k).1)
      (fun k => (hg' a q k).fst_nhds) (fun k => (h1 a q k).mono fun _ h => h.1) fun k => (h2 a q k).mono fun _ h => h.1,
    envelope_aux (A := fun j k => (valuesOf X f T j a q k).2) (B := fun j k => (valuesOf X g T j a q k).2)
      (fun k => (hg' a q k).snd_nhds) (fun k => (h1 a q k).mono fun _ h => h.2) fun k => (h2 a q k).mono fun _ h => h.2⟩

end CriticalFK.P1600
