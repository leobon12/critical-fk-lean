import CriticalFK.S04DefsMarks
import MoT.SrfFan
import MoT.SrfCut
import MoT.SRO3A

/-! S41, definitions 1: beads and chains.

All surfaces are fields on `ℍ` with the marks 0 and ∞ (`MoT.HField`), modulo dilations
(`MoT.Bead γ`), as in the cutting theorems of MoT: `RawChain`, `CutData`, `sector` make sense
for every `γ`. Only the length `MoT.qLen` and the area `MoT.qArea` vanish at `γ = 2`; they are replaced by
`lenM`, `area`, which are in the units of S04 for `√3 < γ ≤ 2` (at 2: the critical measures).
Banks: `Side.left` = negative ray, `Side.right` = positive ray, both read from 0 to ∞.
(Side convention of S05/S07: their first coordinate `.1` = positive ray = `Side.right`.)

`D_W(l,·)` of the text is `beadBy γ W s l`: an explicit measure at EVERY prescribed length `l` of ONE bank;
prescribing both lengths is a disintegration, right for almost every pair only (`beadAt`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.S41

/-! ## Parameters -/

/-- The range of the first two cuts, `κ = γ² ∈ (3,4]`. -/
def Near (γ : ℝ) : Prop := Real.sqrt 3 < γ ∧ γ ≤ 2
def NearBelow (γ : ℝ) : Prop := Real.sqrt 3 < γ ∧ γ < 2

/-- `w = (κ-2)/2`, weight of the two chains of the first cut; 1 at `γ = 2`. -/
def chainWeight (γ : ℝ) : ℝ := (γ ^ 2 - 2) / 2
/-- `w + 2 = κ - w = (κ+2)/2`, weight of their beads; 3 at `γ = 2`. -/
def beadWeight (γ : ℝ) : ℝ := (γ ^ 2 + 2) / 2

/-- `2c/γ`, `c` the radial drift: the Lévy exponent of the length of a bead of weight `W`.
`4/κ - 1` for `W = 2`, `2/κ` for `W = beadWeight γ`. -/
def rate (γ W : ℝ) : ℝ := 2 * wedgeDrift γ W / γ

/-! ## Length and area in the units of S04 -/

/-- Boundary length on the two open rays; `S04.halfLength`. -/
def lenM (γ : ℝ) (h : HField) : Measure ℝ := S04.halfLength γ h

/-- Length on one bank as a function of the distance to the mark 0 (`MoT.bankLen` in the units of S04). -/
def bank (γ : ℝ) (h : HField) (s : Side) : Measure ℝ :=
  ((lenM γ h).map fun x => s.sign * x).restrict (Ioi 0)

/-- Total length of a bank. -/
def len (γ : ℝ) (s : Side) (h : HField) : ℝ≥0∞ := lenM γ h s.ray

/-- Left and right length. -/
def sideLens (γ : ℝ) (h : HField) : ℝ × ℝ := ((len γ .left h).toReal, (len γ .right h).toReal)

/-- Area, `S01.criticalChaos` at 2. -/
def area (γ : ℝ) {U : Window} (h : Fld U) : Measure ℂ :=
  if γ = 2 then S01.criticalChaos h else S01.normalizedChaos γ h

/-! ## Beads (thick disks with two marks) of weight `W ≥ γ²/2` -/

abbrev Noise := S04.StripNoise
/-- Radial Brownian motions and lateral field. -/
def noise : Measure Noise := S04.stripNoiseLaw
instance : IsProbabilityMeasure noise := by unfold noise S04.stripNoiseLaw; infer_instance

/-- The bead with radial maximum 0. -/
def beadShape (γ W : ℝ) (ω : Noise) : HField := beadOf γ (wedgeDrift γ W) 2 (ω, 0)

/-- `e^{-cm} dm`. (`MoT.maxInt 2 c` is `c` times this, and `c → 0` for `W = 2`, `γ → 2`.) -/
def heightLaw (c : ℝ) : Measure ℝ := volume.withDensity fun m => ENNReal.ofReal (Real.exp (-c * m))
instance (c : ℝ) : SFinite (heightLaw c) := by unfold heightLaw; infer_instance

/-- **`D_W`**, both lengths free: an infinite measure on beads of weight `W`. -/
def beadLaw (γ W : ℝ) : Measure HField :=
  (noise.prod (heightLaw (wedgeDrift γ W))).map (beadOf γ (wedgeDrift γ W) 2)
instance (γ W : ℝ) : SFinite (beadLaw γ W) := by unfold beadLaw; infer_instance

/-- Add the constant which gives the bank `s` the length `l`. -/
def setLen (γ : ℝ) (s : Side) (l : ℝ) (h : HField) : HField :=
  shift h (2 / γ * Real.log (l / (len γ s h).toReal))

/-- **`D_W` with the length `l` on the bank `s`** (density `dl`), the other length free; explicit for every
`l > 0`: `(2/γ) l^{-1-rate} E[len^{rate}; shape + const]`. -/
def beadBy (γ W : ℝ) (s : Side) (l : ℝ) : Measure HField :=
  ENNReal.ofReal (2 / γ * l ^ (-1 - rate γ W)) •
    (noise.withDensity fun ω => len γ s (beadShape γ W ω) ^ rate γ W).map
      fun ω => setLen γ s l (beadShape γ W ω)

/-- `n_W(a,b)`: density of (left length, right length) under `D_W`. A class for almost every pair. -/
def beadDensity (γ W : ℝ) : ℝ × ℝ → ℝ≥0∞ := ((beadLaw γ W).map (sideLens γ)).rnDeriv volume

/-- The open quadrant of pairs of lengths. -/
def quadrant : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0

/-- A jointly measurable version of `D_W(a,b)`. -/
def IsLengthKernel {X : Type} [MeasurableSpace X] (M : Measure X) (ℓ : X → ℝ × ℝ)
    (K : ℝ × ℝ → Measure X) : Prop :=
  Measurable K ∧ (∀ᵐ p ∂volume.restrict quadrant, IsFiniteMeasure (K p) ∧ ∀ᵐ x ∂K p, ℓ x = p) ∧
    M = (volume.restrict quadrant).bind K

/-- **`D_W(a,b)`**, one chosen version: to be read under `da db` only. -/
def beadAt (γ W : ℝ) : ℝ × ℝ → Measure HField :=
  if H : ∃ K, IsLengthKernel (beadLaw γ W) (sideLens γ) K then H.choose else 0

/-! ## Chains (thin disks) of weight `0 < W < γ²/2` -/

/-- Poisson process of intensity `du ⊗ D_{γ²-W}` on `u > 0`: the infinite chain of weight `W`. It is
`MoT.thinRaw γ W` up to the (constant) speed of the label `u`. -/
def chainLaw (γ W : ℝ) : Measure (RawChain HField) :=
  poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod (beadLaw γ (γ ^ 2 - W)))
instance (γ W : ℝ) : IsProbabilityMeasure (chainLaw γ W) := by unfold chainLaw; infer_instance

/-- The beads with label at most `u`. -/
def upTo {X : Type} (u : ℝ) (r : RawChain X) : RawChain X := fun n => if lab r n ≤ u then r n else none

/-- Total length of the bank `s` of a chain. -/
def chainLen (γ : ℝ) (s : Side) (r : RawChain HField) : ℝ≥0∞ :=
  ∑' n, (r n).elim 0 fun p => len γ s p.2

def chainLens (γ : ℝ) (r : RawChain HField) : ℝ × ℝ :=
  ((chainLen γ .left r).toReal, (chainLen γ .right r).toReal)

/-- **`D_W` for a chain**: `∫_0^∞ du` (chain up to `u`), both lengths free. -/
def chainUpTo (γ W : ℝ) : Measure (RawChain HField) :=
  ((volume.restrict (Ioi (0 : ℝ))).prod (chainLaw γ W)).map fun p => upTo p.1 p.2

def setChainLen (γ : ℝ) (s : Side) (l : ℝ) (r : RawChain HField) : RawChain HField :=
  r.map fun h => shift h (2 / γ * Real.log (l / (chainLen γ s r).toReal))

/-- **`D_W(·,T)`, `D_W(T,·)` for a chain**: the bank `s` has the length `T` (density `dT`), explicit for every
`T > 0` by scaling the chain up to `u = 1`: `b T^{b-1} E[τ^{-b}; chain scaled by T/τ]`, `b = rate γ (γ²-W)`. Labels have no
meaning: read it through `plainBeads γ`. -/
def chainBy (γ W : ℝ) (s : Side) (T : ℝ) : Measure (RawChain HField) :=
  ENNReal.ofReal (rate γ (γ ^ 2 - W) * T ^ (rate γ (γ ^ 2 - W) - 1)) •
    ((chainLaw γ W).withDensity fun r => chainLen γ s (upTo 1 r) ^ (-rate γ (γ ^ 2 - W))).map
      fun r => setChainLen γ s T (upTo 1 r)

/-- Density of (left, right) length of a chain. -/
def chainDensity (γ W : ℝ) : ℝ × ℝ → ℝ≥0∞ := ((chainUpTo γ W).map (chainLens γ)).rnDeriv volume

/-! ## The four surfaces at `γ = 2` and their masses -/

/-- `D_2`: `|D_2(a,b)| = (a+b)^{-2}` exactly. -/
abbrev D2 : Measure HField := beadLaw 2 2
/-- `D_3`: radial drift 1/2. -/
abbrev D3 : Measure HField := beadLaw 2 3
/-- `D_1`: chains of `D_3` beads. -/
abbrev D1 : Measure (RawChain HField) := chainUpTo 2 1

/-- `n_3(a,b)`, `n_1(a,b)`; both symmetric, homogeneous of degree -5/2 and -3/2. -/
def n3 (a b : ℝ) : ℝ≥0∞ := beadDensity 2 3 (a, b)
def n1 (a b : ℝ) : ℝ≥0∞ := chainDensity 2 1 (a, b)

/-! ## `∫_0^∞ dT K(T) ⊗ K'(T)`, a single disk as a chain -/

/-- The integral of `F` under `∫_0^∞ dT K(T) ⊗ K'(T)`. Written with test functions, so that nothing is hidden in
a `bind` of a family which might not be measurable. -/
def weldInt {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (K : ℝ → Measure X) (K' : ℝ → Measure Y)
    (F : X → Y → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ T in Ioi 0, ∫⁻ x, ∫⁻ y, F x y ∂K' T ∂K T

/-- `D_W` with one length, as a chain with one bead. -/
def diskBy (γ W : ℝ) (s : Side) (l : ℝ) : Measure (RawChain HField) := (beadBy γ W s l).map RawChain.single

/-! ## Checks -/

example : chainWeight 2 = 1 := by norm_num [chainWeight]
example : beadWeight 2 = 3 := by norm_num [beadWeight]
example (γ : ℝ) : γ ^ 2 - chainWeight γ = beadWeight γ := by unfold chainWeight beadWeight; ring
example (γ : ℝ) : γ ^ 2 - 2 * chainWeight γ = 2 := by unfold chainWeight; ring
theorem rate_two_two : rate 2 2 = 0 := by norm_num [rate, wedgeDrift]
theorem rate_two_three : rate 2 3 = 1 / 2 := by norm_num [rate, wedgeDrift]
theorem rate_disk {γ : ℝ} (h : γ ≠ 0) : rate γ 2 = 4 / γ ^ 2 - 1 := by
  unfold rate wedgeDrift; field_simp; ring
theorem rate_bead {γ : ℝ} (h : γ ≠ 0) : rate γ (beadWeight γ) = 2 / γ ^ 2 := by
  unfold rate wedgeDrift beadWeight; field_simp; ring
/-- `beadLaw` is the image under a map which is a.e. measurable. -/
theorem aemeasurable_beadOf (γ W : ℝ) :
    AEMeasurable (beadOf γ (wedgeDrift γ W) (U := hWin) 2) (noise.prod (heightLaw (wedgeDrift γ W))) :=
  SRO3.aemeasurable_radField (X := fun p : Noise × ℝ => fun x => p.2 + hat 2 (wedgeDrift γ W) p.1.1 x) γ
    (measurable_fst.snd.add
      ((measurable_hat 2 _).comp (measurable_fst.fst.fst.prodMk measurable_snd)))
    measurable_fst.snd
    ((Measure.quasiMeasurePreserving_fst.ae (SRO3.ae_good_sample latH)).mono fun _ h =>
      SRO3.GoodPath.add_const (SRO3.hat_good (by norm_num) _ h) _)

/-- The disks of MoT are these with the factor `c` which tends to 0 (warning of H05). -/
theorem diskField_eq {γ W : ℝ} (hc : 0 ≤ wedgeDrift γ W) :
    diskField γ W = ENNReal.ofReal (wedgeDrift γ W) • beadLaw γ W := by
  have e : maxInt 2 (wedgeDrift γ W) = ENNReal.ofReal (wedgeDrift γ W) • heightLaw (wedgeDrift γ W) := by
    unfold maxInt heightLaw
    rw [← withDensity_smul _ (by fun_prop)]
    congr 1
    funext m
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul hc]
    congr 2 <;> ring_nf
  unfold diskField beadMeasure beadLaw noise S04.stripNoiseLaw
  rw [e, Measure.prod_smul_right]
  exact Measure.map_smul _ (aemeasurable_beadOf γ W)

end CriticalFK.S41
