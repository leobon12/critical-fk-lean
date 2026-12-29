import CriticalFK.P462Tour
import MoT.S29N0F
import IGBlueprint.Lib.N37_3Uniq

/-! P462, 4: a path has at most one change to capacity time, and one driver. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P462
open S44

variable {p : ℝ≥0 → ℂ} {θ θ' : ℝ≥0 → ℝ≥0} {W W' : ℝ≥0 → ℝ}

/-- `(θ, W)` changes the path `p` to capacity time. -/
structure Cap (p : ℝ≥0 → ℂ) (θ : ℝ≥0 → ℝ≥0) (W : ℝ≥0 → ℝ) : Prop where
  tc : Tc θ
  cont : Continuous W
  zero : W 0 = 0
  gen : InteractingSLE.IsGeneratingTrace W ⊤ (p ∘ θ)

theorem cap_iff {h : HField} : IsCapacity h θ W ↔ Cap (slow h) θ W :=
  ⟨fun C => ⟨⟨C.1, C.2.1, C.2.2.1, C.2.2.2.1⟩, C.2.2.2.2.1, C.2.2.2.2.2.1, C.2.2.2.2.2.2⟩,
    fun C => ⟨C.tc.cont, C.tc.mono, C.tc.zero, C.tc.top, C.cont, C.zero, C.gen⟩⟩

theorem Tc.image (T : Tc θ) (t : ℝ≥0) : θ '' Icc 0 t = Icc 0 (θ t) := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩; exact ⟨bot_le, T.mono.monotone hs.2⟩
  · intro r hr
    obtain ⟨s, rfl⟩ := T.surj r
    exact ⟨s, ⟨bot_le, T.mono.le_iff_le.1 hr.2⟩, rfl⟩

/-- The chain as a stage. -/
def stage (p : ℝ≥0 → ℂ) (θ : ℝ≥0 → ℝ≥0) (W : ℝ≥0 → ℝ) : Stage := ⟨⟨W, fun _ _ _ => 0, ⊤⟩, p ∘ θ⟩

theorem Cap.drives (C : Cap p θ W) (him : ∀ r, 0 ≤ (p r).im) (hfar : Tendsto (fun r => pt (p r)) atTop (𝓝 pole)) :
    MoT.Zip.Drives (stage p θ W) (stage p θ W).path where
  gen := ⟨C.gen, fun _ _ => him _, fun _ ht => absurd ht (not_le.2 ENNReal.coe_lt_top), fun _ => hfar.comp C.tc.top⟩
  life := rfl
  cont := C.cont
  zero := C.zero
  path := rfl

/-- **Capacity time and driver of a path are unique.** -/
theorem Cap.unique (hp : Continuous p) (him : ∀ r, 0 ≤ (p r).im) (hfar : Tendsto (fun r => pt (p r)) atTop (𝓝 pole))
    (C : Cap p θ W) (C' : Cap p θ' W') : θ = θ' ∧ W = W' := by
  have e : θ = θ' := by
    funext t'
    obtain ⟨t, ht⟩ := C.tc.surj (θ' t')
    have hi : (p ∘ θ) '' Icc 0 t = (p ∘ θ') '' Icc 0 t' := by
      rw [image_comp, image_comp, C.tc.image, C'.tc.image, ht]
    have h1 := IGBlueprint.Lib.N37_3Ed.hull_eq_of_image (a := stage p θ W) (b := stage p θ' W')
      (hp.comp C.tc.cont) (C.gen.2.2 t ENNReal.coe_lt_top) (C'.gen.2.2 t' ENNReal.coe_lt_top) hi
    have h2 := IGBlueprint.Lib.N37_3Ed.time_eq_of_hull (a := stage p θ W) (b := stage p θ' W') C.cont C'.cont C.zero C'.zero h1
    rw [← ht, h2]
  subst e
  have D := C.drives him hfar
  have D' : MoT.Zip.Drives (stage p θ W') (stage p θ W).path := C'.drives him hfar
  exact ⟨rfl, (D.unique D' 0).2.1⟩

theorem capacity_unique {h : HField} (H : Ok h) (C : IsCapacity h θ W) (C' : IsCapacity h θ' W') : θ = θ' ∧ W = W' :=
  (cap_iff.1 C).unique H.sc H.im H.far (cap_iff.1 C')

end CriticalFK.P462
