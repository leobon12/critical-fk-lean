import CriticalFK.P1682Defs

/-! P1682: the statements which are left open, with their vocabulary (the plan is in `P1682Plan`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1682
open I01 S08 P965 P1153 P1645 P1680 P1681

/-! ## Probability -/

open S48 in
/-- **One pair of fans.** Given the length, the paths and source numbers at any finite set of addresses of both sides which are not below `a` on the side
`s`, and the size at `a`: the source number at `a` is free, then the path at `a` is free. -/
def FanOthers : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [MeasurableSpace Z] (T : TreeSpace Ω) (Φ : FanSpace T Z), IsFan Φ → Φ.start = none →
    ∀ (s : Bool) (a : List ℕ) (N : ℕ) (bs : Fin N → Bool × List ℕ), (∀ i, ¬ ((bs i).1 = s ∧ a <+: (bs i).2)) →
    let past : ℝ × (Bool → Z) → (Fin N → S07.CornerPath × ℝ) × ℝ × ℝ := fun q =>
      (fun i => (Φ.path (q.2 (bs i).1) (bs i).2, Φ.marks (q.2 (bs i).1) (bs i).2 0), q.1, Φ.size (q.2 s) a)
    AEMeasurable past (pairFanLaw Φ) ∧
    (pairFanLaw Φ).map (fun q => (past q, Φ.marks (q.2 s) a 0)) ≪ ((pairFanLaw Φ).map past).prod seedLaw ∧
    (pairFanLaw Φ).map (fun q => ((past q, Φ.marks (q.2 s) a 0), Φ.path (q.2 s) a)) ≪
      ((pairFanLaw Φ).map fun q => (past q, Φ.marks (q.2 s) a 0)).prod (S07.uniformSplitLaw 1)

/-- Paths (in the unit `P`) and sources of one finite sample at finitely many addresses of both sides. The areas are left out on purpose: the areas of the two
sides have the sum n. -/
def obs2 {N : ℕ} (as : Fin N → Bool × List ℕ) (P : ℝ) (x : PalmSample) : P1679.Vals N :=
  fun i => P1679.num P (P1679.obs (as i).1 (fun _ : Fin 1 => (as i).2) x) 0

/-- The caller `b` is there, and its length is in the window. -/
def Hole (M : ℝ) (P : ℝ) (b : Bool × List ℕ) (x : PalmSample) : Prop :=
  M⁻¹ ≤ tot (obs2 (fun _ : Fin 1 => b) P x 0).1 0 ∧ tot (obs2 (fun _ : Fin 1 => b) P x 0).1 0 ≤ M

/-- **The finite bound for both sides at once**: a caller `b` which is not read, nor any caller below it, is the reservoir. -/
def TwoSides : Prop :=
  ∀ (N : ℕ) (as : Fin N → Bool × List ℕ) (b : Bool × List ℕ), (∀ i, ¬ (b.1 = (as i).1 ∧ b.2 <+: (as i).2)) → ∀ M : ℝ, 1 < M →
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop, ∀ V : Set (P1679.Vals N), MeasurableSet V →
      exactPalmLaw n (unitScale n) {x | Hole M (unitScale n) b x ∧ obs2 as (unitScale n) x ∈ V} ≤ K * pairLaw (unitScale n) {x | obs2 as (unitScale n) x ∈ V}

/-! ## One sample -/

variable {Ω : Type} [MeasurableSpace Ω]

/-- **Every first coordinate is an item**, and different coordinates are different items. -/
def Named : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), Extraction p → HasMosaicLimits p → ∀ (c : FiniteChartCode) (bound : ℕ),
    ∀ᵐ z ∂(p.law.prod mosaicMarkLaw), z ∈ stableChartEvent p c bound →
      ∃ it : Fin c.key.schema.first.length → Item, Function.Injective it ∧ ∀ i, (it i).Ok p z c.key.requests ∧
        ∀ᶠ j in atTop, P881.coordY p c z j i = (it i).num (p.finite j z.1) (p.scale j) c.key.requests z.2

/-- The place of the target of `n` in the rim of its birth: up to the sign its place on the rim of `n`, plus a reading above `n`. -/
def Place (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (ε q f : ℤ) (y : ℕ → ℤ) : Prop :=
  (ε = 1 ∨ ε = -1) ∧ (Fixed y ∨ ∃ n₁, P1680.Parent p ω h m n₁ n ∧ Seen false (fun j => p.finite j ω) p.scale h m n₁ y) ∧
    ∀ᶠ j in atTop, birthMarkValue (p.finite j ω) (targetKey (p.finite j ω) n) =
      ε * sideLen (p.finite j ω) n 0 .left + q * rimLen (p.finite j ω) n + f * sourceAt (p.finite j ω) n + y j

/-- **Targets.** -/
def TargetPlace : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), Extraction p → HasMosaicLimits p → ∀ h, ∀ᵐ z ∂(p.law.prod mosaicMarkLaw),
    eventuallyAdmissible p z.1 h z.2 → ∀ n, (Item.target n).Ok p z h → ∃ ε q f y, Place p z.1 h z.2 n ε q f y

/-- No own relation at one sample. -/
def OwnFree (p : PrimaryData Ω) (z : Ω × MosaicMarks) (h : ℕ) : Prop :=
  ∀ l : List (ℤ × Item), (l.map Prod.snd).Nodup → (∀ q ∈ l, q.2.Ok p z h) → (∀ k, markCoeff h l k = 0) →
    (∀ n a v, (p.limit z.1).tree a = .inr v → P873.Follows p z.1 n a → ∀ (c : F14.Side → ℤ) (d : ℤ), Gone h z.2 (path v) (own h n c l) d →
      (∀ q ∈ l, q.2.On h n → q.1 = 0) ∧ c .left = c .right) ∧
    (loopCoeff h l = 0 → ∀ q ∈ l, q.2.Central h → q.1 = 0)

/-- **Order of the cuts of one caller, and of the slices of one ring.** -/
def OwnFreeAe : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), Extraction p → HasMosaicLimits p → ∀ h, ∀ᵐ z ∂(p.law.prod mosaicMarkLaw),
    eventuallyAdmissible p z.1 h z.2 → OwnFree p z h

end CriticalFK.P1682
