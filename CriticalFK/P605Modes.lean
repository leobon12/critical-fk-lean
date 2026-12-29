import CriticalFK.P605Defs
import MoT.S03F3

/-! Separate the Gaussian reconstruction problem from the numerical mixing
problem for independent one-dimensional Ornstein--Uhlenbeck modes. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P605

abbrev ModeIndex := ℕ × Bool
abbrev ModeSample := ModeIndex → C(ℝ, ℝ)
abbrev ModePast := ModeIndex → C(Icc (0 : ℝ) 1, ℝ)
abbrev ModeTail := ModeIndex → MoT.HalfPath

def modeLaw : Measure ModeSample :=
  Measure.infinitePi (fun i : ModeIndex => S03F3.modeLaw 1 (i.1 + 1))
def foldMode (a : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  ⟨fun t => (a t + a (-t)) / Real.sqrt 2, by fun_prop⟩
def modePast (a : ModeSample) : ModePast :=
  fun i => ⟨fun t => foldMode (a i) t, by fun_prop⟩
def modeTail (u : ℝ) (a : ModeSample) : ModeTail :=
  fun i => ⟨fun t => foldMode (a i) (u + t), by fun_prop⟩
def stationaryTail (a : ModeSample) : ModeTail :=
  fun i => ⟨fun t => a i t, by fun_prop⟩
def separatedModes (u : ℝ) : Measure (ModePast × ModeTail) :=
  modeLaw.map (fun a => (modePast a, modeTail u a))
def independentModes : Measure (ModePast × ModeTail) :=
  (modeLaw.map modePast).prod (modeLaw.map stationaryTail)

theorem TestClose.map {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ ν : Measure A} {e : ℝ≥0∞} (h : TestClose μ ν e)
    {f : A → B} (hf : Measurable f) : TestClose (μ.map f) (ν.map f) e := by
  intro F hF hF1
  rw [lintegral_map hF hf, lintegral_map hF hf]
  exact h (F ∘ f) (hF.comp hf) (fun x => hF1 (f x))

end CriticalFK.P605
