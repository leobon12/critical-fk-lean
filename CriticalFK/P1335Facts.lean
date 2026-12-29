import CriticalFK.P1335Tree

/-! P1335: the statements on which the plan rests (the gaps of `P1335Plan` have the same text). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1335
open I01

def LevelFact : Prop := ∀ ε : ℝ, 0 < ε → Tendsto (fun P : ℝ => pairLaw P {x | ¬ Thin (ε * P) x}) atTop (𝓝 0)

def OrderFact : Prop := ∀ x : PalmSample,
  (∀ A B D, Sep x A B → Sep x B D → Sep x A D) ∧ (∀ A B, Sep x A B → ¬ Sep x B A) ∧
  (∀ A B D, Sep x A D → Sep x B D → A = B ∨ Sep x A B ∨ Sep x B A) ∧ ∑ L, size x L = 2 * (x.1 + 1)

def RingFact : Prop := ∀ x : PalmSample, x.2.2.2 = false → ∃ φ : S12.Address → ℕ → Loop x,
  (∀ a i e side runs, (mosaicTrace x a)[i]? = some e → e.step = .face side runs →
    φ a i ≠ center x ∧ depth x (φ a i) ≤ a.length ∧
      ((blue x (φ a i) = runs.length ∧ red x (φ a i) = runs.sum) ∨ (blue x (φ a i) = runs.sum ∧ red x (φ a i) = runs.length))) ∧
  ∀ a i e side runs a' i' e' side' runs', (mosaicTrace x a)[i]? = some e → e.step = .face side runs →
    (mosaicTrace x a')[i']? = some e' → e'.step = .face side' runs' → φ a i = φ a' i' →
      (a = a' → i = i') ∧ ∃ c c', mosaicCaller x a = some c ∧ mosaicCaller x a' = some c' ∧ c.disk.key = c'.disk.key

def NearFact : Prop :=
  (∀ (x : PalmSample) (L : Loop x), L ≠ center x →
    (Finset.univ.filter fun s => loopAt x s = L ∧ s.2 = false).card = size x L ∧
    ∀ s, loopAt x s = L → s.2 = false → ∃! t : Code × ℕ × ℕ, Cut x L s t.1 t.2.1 t.2.2) ∧
  ∃ Θ : Code → Bool × Reading, ∀ (x : PalmSample) (L : Loop x) s c l v, Cut x L s c l v →
    (x.2.2.2, nearRead x L) = Θ c ∧ near x L = c.2.1 ∧ far x L = l ∧ vol x L = v

def SwapFact : Prop := ∃ B : Code → ℝ≥0∞, ∀ (c : Code) (l v : ℕ),
  ∫⁻ x, ENNReal.ofReal (S03.normalizedZ (x.1 + 1) / (4 * (x.1 + 1))) *
    ∑ L ∈ Finset.univ.filter (fun L => L ≠ center x),
      ((Finset.univ.filter fun s => Cut x L s c l v).card : ℝ≥0∞) / (size x L : ℝ≥0∞) ∂palmSource =
    B c * farMass c.2.1 l {(v : ℤ)}

def KernelFact : Prop := ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ v₀ R₁ : ℝ, 0 < v₀ ∧ ∀ η : ℝ, 0 < η → ∃ v : ℝ, 0 < v ∧
  ∀ᶠ P : ℝ in atTop, ∀ k : ℕ, δ * P ≤ k → (k : ℝ) ≤ P / δ →
    (∀ l : ℕ, δ * P ≤ l → (l : ℝ) ≤ P / δ → ringWeight k l ≤ ENNReal.ofReal η *
      ∑ l ∈ Finset.range (⌊2 * P / δ⌋₊ + 1), farMass k l {j | v₀ * unit P ≤ j ∧ (j : ℝ) ≤ R₁ * unit P}) ∧
    ∑ l ∈ (Finset.range (⌊P / δ⌋₊ + 1)).filter (fun l => δ * P ≤ (l : ℕ)), farMass k l {j | (j : ℝ) < v * unit P} ≤ ENNReal.ofReal η *
      ∑ l ∈ Finset.range (⌊2 * P / δ⌋₊ + 1), farMass k l {j | v₀ * unit P ≤ j ∧ (j : ℝ) ≤ R₁ * unit P}

def CentralFact : Prop := ∀ κ : ℤ, Tendsto (fun P : ℝ => pairLaw P {x | (palmBlue x : ℤ) - palmRed x = κ}) atTop (𝓝 0)

end CriticalFK.P1335
