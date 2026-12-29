import CriticalFK.P525Defs

/-! P1434: the repaired texts. The old statements ask for ONE null set which serves all
sample-dependent subsequences of all trunks; here every size has its own event, whose
probability is small. `nonconstant_of_good` shows that this is enough for the user (P526). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1434

/-- The point is in a closed flag which the loop `L` crosses. The trunk runs along vertices and
monochromatic edges (`P1286`: after a left ring the tip does not even move), so it need not
touch the interface itself; the flags become small in the limit. -/
def Meets {n : ℕ} (x : I01.FiniteSample n)
    (L : ST1.Interface (ST1.representative x.1.1).1.val (ST1.representative x.1.1).2)
    (z : ST1.Sphere) : Prop :=
  ∃ t : ST1.Flag (ST4.size n), (ST1.interfaceGraph (ST1.representative x.1.1).1.val
      (ST1.representative x.1.1).2).connectedComponentMk t = L ∧
    z ∈ ST4.uniformization (ST1.representative x.1.1).1 x.1.2 ''
      range (ST1.flagInclusion (ST1.representative x.1.1).1.val t)

/-- Two distinct interfaces of the original map met by the trunk in `[a,b]`, all four
perimeters at least `ε` in the unit of perimeter. -/
def LoopPair {n : ℕ} (x : I01.FiniteSample n) (t : S19.Trunk) (a b ε : ℝ) : Prop :=
  let M := ST1.representative x.1.1
  ∃ L₁ L₂ : ST1.Interface M.1.val M.2, L₁ ≠ L₂ ∧
    (∃ u ∈ Icc a b, Meets x L₁ (t.curve u)) ∧ (∃ v ∈ Icc a b, Meets x L₂ (t.curve v)) ∧
    ε ≤ (S03.bluePerimeter M L₁ : ℝ) / S03.B (n+1) ∧
    ε ≤ (S03.redPerimeter M L₁ : ℝ) / S03.B (n+1) ∧
    ε ≤ (S03.bluePerimeter M L₂ : ℝ) / S03.B (n+1) ∧
    ε ≤ (S03.redPerimeter M L₂ : ℝ) / S03.B (n+1)

/-- Two contacts of a trunk with large boundary, for an arbitrary family of trunks: with probability near one every
trunk of band at most `K` meets two large interfaces in EVERY time interval of length `h`. -/
def ContactsOf (T : ∀ {n : ℕ}, I01.FiniteSample n → List S19.Trunk) : Prop :=
  ∀ K : ℕ, ∀ h > 0, ∀ η > 0, ∃ ε > 0, ∀ᶠ n in atTop,
    I01.finiteLaw n {x | ∃ i : Fin (T x).length, (T x)[i].band ≤ K ∧
      ∃ a b : ℝ, 0 ≤ a ∧ a + h ≤ b ∧ b ≤ (T x)[i].lifetime ∧
        ¬ LoopPair x (T x)[i] a b ε} ≤ ENNReal.ofReal η

/-- Two contacts of a trunk with large boundary, in probability. -/
def Gap1 : Prop := ContactsOf fun x => I01.sphereTrunks x

/-- Repaired `I01.U10_10_nonconstant`: with probability near one no trunk of band at most `K`
stays for a time `h` in a set of diameter `δ`. -/
def Nonconstant : Prop :=
  ∀ K : ℕ, ∀ h > 0, ∀ η > 0, ∃ δ > 0, ∀ᶠ n in atTop,
    I01.finiteLaw n {x | ∃ i : Fin (I01.sphereTrunks x).length,
      (I01.sphereTrunks x)[i].band ≤ K ∧
      ∃ a b : ℝ, 0 ≤ a ∧ a + h ≤ b ∧ b ≤ (I01.sphereTrunks x)[i].lifetime ∧
        ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, ST1.rho ((I01.sphereTrunks x)[i].curve u)
          ((I01.sphereTrunks x)[i].curve v) ≤ δ} ≤ ENNReal.ofReal η

/-- What P526 needs at its one sample point: if along the chosen sizes the bad events of
`Nonconstant` for `h = 1/(m+1)` stop, then every limit of trunks of band `≤ K` moves. -/
theorem nonconstant_of_good (s : ℕ → S19.Trunk) (t : S19.Trunk) {δ : ℕ → ℝ} (hδ : ∀ m, 0 < δ m)
    (hgood : ∀ m : ℕ, ∀ᶠ k in atTop, ¬ ∃ a b : ℝ, 0 ≤ a ∧ a + 1/((m:ℝ)+1) ≤ b ∧ b ≤ (s k).lifetime ∧
      ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, ST1.rho ((s k).curve u) ((s k).curve v) ≤ δ m)
    (hc : S19.TrunkConverges s t) : t.Nonconstant := by
  intro a b ha hab hb
  by_contra hno
  push Not at hno
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show (0:ℝ) < (b-a)/2 by linarith)
  have hb0 : 0 < b := by linarith
  have h1 : ∀ᶠ k in atTop, (a+b)/2 < (s k).lifetime := hc.1.eventually_const_lt (by linarith)
  obtain ⟨k, h1, h2, h3⟩ := (h1.and ((hc.2 b hb0 (δ m / 2) (half_pos (hδ m))).and (hgood m))).exists
  refine h3 ⟨a, (a+b)/2, ha, by linarith, h1.le, fun u hu v hv => ?_⟩
  have hu' : u ∈ Icc a b := ⟨hu.1, by linarith [hu.2]⟩
  have hv' : v ∈ Icc a b := ⟨hv.1, by linarith [hv.2]⟩
  have e1 : dist ((s k).curve u) (t.curve u) < δ m / 2 := h2 u ⟨by linarith [hu'.1], hu'.2⟩
  have e2 : dist ((s k).curve v) (t.curve v) < δ m / 2 := h2 v ⟨by linarith [hv'.1], hv'.2⟩
  have e3 := dist_triangle_right ((s k).curve u) ((s k).curve v) (t.curve u)
  rw [hno u hu' v hv'] at e3 e1
  change dist ((s k).curve u) ((s k).curve v) ≤ δ m
  linarith

end CriticalFK.P1434
