import CriticalFK.P965Defs
import CriticalFK.P661
import CriticalFK.P1311Fan
import CriticalFK.S48DefsFan
import CriticalFK.P145Polarity

/-! P1645: the readings of which every marked place is an integer combination, and their limits.
A combination of side minima, source slots and ring cuts along one line of bridge children is eventually constant or of the order of the scale
(`Tame`). `P965.PlacesSharp` follows from this (`P1645Places`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1645
open I01 S08 P965 P1153

/-- Constant from some size on, or of the exact order of the scale. -/
def Tame (P : ℕ → ℝ) (y : ℕ → ℤ) : Prop :=
  Fixed y ∨ ∃ c : ℝ, c ≠ 0 ∧ Tendsto (fun j => (y j : ℝ) / P j) atTop (𝓝 c)

def Neutral (t : MosaicTime) : Prop := ∃ lo hi k, t = .mark lo hi k

/-- The readings which are seen at the caller `n`: its side minima, its source, everything seen at its parent if it is cut off by a bridge at
a designated jump, and (only for `ring = true`) the neutral cuts of rings: outer numbers at the caller, inner numbers at the disk inside. Closed under differences. -/
inductive Seen (ring : Bool) (X : ℕ → PalmSample) (P : ℕ → ℝ) (h : ℕ) (m : MosaicMarks) : S12.Address → (ℕ → ℤ) → Prop
  | const (n) (c : ℤ) : Seen ring X P h m n fun _ => c
  | low {n s t u} : IsCut h n t → IsCut h n u → Seen ring X P h m n (lowAt X P h m n t u s)
  | source (n) : Seen ring X P h m n fun j => sourceAt (X j) n
  | sub {n y y'} : Seen ring X P h m n y → Seen ring X P h m n y' → Seen ring X P h m n fun j => y j - y' j
  | congr {n y y'} : Seen ring X P h m n y → y =ᶠ[atTop] y' → Seen ring X P h m n y'
  | up {n n' i r y} : (mosaicRequests h)[i]? = some r → r.address = n → r.isJump = true → Seen ring X P h m n y →
      (∀ᶠ j in atTop, ∃ z e s k, BornAt (X j) (P j) h m n n' i z e ∧ e.step = .bridge s k) → Seen ring X P h m n' y
  | slice {n i ε a b t} {N : ℕ → ℕ} : ring = true → (mosaicRequests h)[i]? = some (.chunk n ε a b) → (t = a ∨ t = b) → Neutral t →
      (∀ᶠ j in atTop, ∃ z e s runs, jumpAt (X j) (P j) h m n i z e ∧ e.step = .face s runs ∧ N j = runs.length) →
      Seen ring X P h m n fun j => ⌊(N j : ℝ) * mosaicTime m t⌋₊
  | blue {a b t} : ring = true → .central a b ∈ mosaicRequests h → (t = a ∨ t = b) → Neutral t →
      Seen ring X P h m [] fun j => ⌊(palmBlue (X j) : ℝ) * mosaicTime m t⌋₊
  | red {a b t} : ring = true → .central a b ∈ mosaicRequests h → (t = a ∨ t = b) → Neutral t →
      Seen ring X P h m [0] fun j => innerBefore (centralPanel (X j)) ⌊(palmBlue (X j) : ℝ) * mosaicTime m t⌋₊
  | inner {n n' i ε a b t} {y : ℕ → ℤ} : ring = true → (mosaicRequests h)[i]? = some (.chunk n ε a b) → (t = a ∨ t = b) → Neutral t →
      (∀ᶠ j in atTop, ∃ z e s runs, BornAt (X j) (P j) h m n n' i z e ∧ e.step = .face s runs ∧
        y j = innerBefore (facePanel (X j).2.1 z e) ⌊(runs.length : ℝ) * mosaicTime m t⌋₊) → Seen ring X P h m n' y

/-- All readings are tame, at almost every sample and choice of marks. -/
def SeenTame (ring : Bool) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), Extraction p → HasMosaicLimits p →
    ∀ h, ∀ᵐ z ∂(p.law.prod mosaicMarkLaw), eventuallyAdmissible p z.1 h z.2 →
      ∀ n y, Seen ring (fun j => p.finite j z.1) p.scale h z.2 n y → Tame p.scale y

/-! Limits of the side minima. -/

/-- A cut of a path: a time, and `false` if the cut is just before the jump at this time. -/
abbrev Cut := ℝ≥0 × Bool

def ix : F14.Side → Fin 2
  | .left => 0
  | .right => 1

def sideVal (w : S12.SidePath) (s : F14.Side) (t : ℝ≥0) : ℝ := w t (ix s)

/-- The values of one side between two cuts (the ends included, in the order "before the jump, after the jump"); empty in the wrong order. -/
def lowSet (w : S12.SidePath) (s : F14.Side) (c c' : Cut) : Set ℝ :=
  {x | ∃ r : ℝ≥0, c.1 ≤ r ∧ r ≤ c'.1 ∧ (r = c'.1 → c'.2 = true) ∧ x = sideVal w s r} ∪
    {x | c.2 = false ∧ c.1 ≤ c'.1 ∧ x = Function.leftLim (sideVal w s) c.1}

/-- Infimum of one side between two cuts; 0 in the wrong order, as for `P965.low`. -/
def lowLim (w : S12.SidePath) (s : F14.Side) (c c' : Cut) : ℝ := sInf (lowSet w s c c')

/-- `τ` is the time of the jump of rank `r` (in the order of time) among those of kind `f` (`true`: face) and size above `κ > 0`. -/
def IsRank (w : S12.SidePath) (κ : ℚ) (f : Bool) (r : ℕ) (τ : ℝ≥0) : Prop :=
  0 < κ ∧ (κ : ℝ) < |G w τ| ∧ decide (0 < G w τ) = f ∧ {σ | σ < τ ∧ (κ : ℝ) < |G w σ| ∧ decide (0 < G w σ) = f}.ncard = r

def rankTime (w : S12.SidePath) (κ : ℚ) (f : Bool) (r : ℕ) : ℝ≥0 := if h : ∃ τ, IsRank w κ f r τ then h.choose else 0

/-- A cut by its name: a fixed time, or a designated jump `(κ, f, r)` with the bit of `Cut`. -/
abbrev Spec := ℝ≥0 ⊕ (ℚ × Bool × ℕ × Bool)

def cutOf (w : S12.SidePath) : Spec → Cut
  | .inl t => (t, true)
  | .inr (κ, f, r, b) => (rankTime w κ f r, b)

/-- The cut lies on the path before its end. -/
def GoodSpec (w : S12.SidePath) : Spec → Prop
  | .inl t => 0 < tot w t
  | .inr (κ, f, r, _) => 0 < κ ∧ ∃ τ, IsRank w κ f r τ

def jumpSpec (q : MosaicRequests) (m : MosaicMarks) (i : ℕ) (b : Bool) : Spec :=
  match q[i]? with
  | some (.bridge _ ε) => .inr (ε, false, m.2[i]?.getD 0, b)
  | some (.face _ ε) | some (.chunk _ ε _ _) => .inr (ε, true, m.2[i]?.getD 0, b)
  | _ => .inl 0

/-- The limit cut which belongs to a time of a request. -/
def specOf (q : MosaicRequests) (m : MosaicMarks) : MosaicTime → Spec
  | .beforeJump i => jumpSpec q m i false
  | .afterJump i => jumpSpec q m i true
  | .mark lo hi k => .inl (mosaicTime m (.mark lo hi k)).toNNReal
  | .start | .stop => .inl 0

/-- The limit of the least length of the side `s` between the times `t` and `u`. -/
def limLow (h : ℕ) (m : MosaicMarks) (w : S12.SidePath) (s : F14.Side) (t u : MosaicTime) : ℝ :=
  lowLim w s (cutOf w (specOf (mosaicRequests h) m t)) (cutOf w (specOf (mosaicRequests h) m u))

/-- **Limits of the side minima**: all cuts are good, and the minima converge in the unit of the scale. -/
def LowsConverge : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), Extraction p → HasMosaicLimits p →
    ∀ h, ∀ᵐ z ∂(p.law.prod mosaicMarkLaw), eventuallyAdmissible p z.1 h z.2 →
      ∀ n a v, (p.limit z.1).tree a = .inr v → P873.Follows p z.1 n a →
        (∀ t, IsCut h n t → GoodSpec (path v) (specOf (mosaicRequests h) z.2 t)) ∧
        ∀ s t u, IsCut h n t → IsCut h n u →
          Tendsto (fun j => (lowAt (fun j => p.finite j z.1) p.scale h z.2 n t u s j : ℝ) / p.scale j) atTop
            (𝓝 (limLow h z.2 (path v) s t u))

/-- **Equal limits, equal minima**: two side minima of one caller and one side with the same limit differ by a constant from some size on; a side minimum
with limit 0 is constant (it belongs to a window in the wrong order). -/
def EqualLows : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), Extraction p → HasMosaicLimits p →
    ∀ h, ∀ᵐ z ∂(p.law.prod mosaicMarkLaw), eventuallyAdmissible p z.1 h z.2 →
      ∀ n a v, (p.limit z.1).tree a = .inr v → P873.Follows p z.1 n a →
        ∀ s t u, IsCut h n t → IsCut h n u →
          (limLow h z.2 (path v) s t u = 0 → Fixed (lowAt (fun j => p.finite j z.1) p.scale h z.2 n t u s)) ∧
          ∀ t' u', IsCut h n t' → IsCut h n u' → limLow h z.2 (path v) s t u = limLow h z.2 (path v) s t' u' →
            Fixed fun j => lowAt (fun j => p.finite j z.1) p.scale h z.2 n t u s j - lowAt (fun j => p.finite j z.1) p.scale h z.2 n t' u' s j

/-- **No accidental relation on one path.** The only integer relations between the infima of the two sides between fixed cuts, and a constant, are:
equal values cancel, and the two starting lengths add up to the whole length `l`. -/
def PathGeneric : Prop :=
  ∀ (l : ℝ), 0 < l → ∀ (c : ℝ) (N : ℕ) (W : Fin N → F14.Side × Spec × Spec) (e : Fin N → ℤ), ∀ᵐ v ∂S07.uniformSplitLaw 1,
    let w := P661.limPath v l
    let y := fun k => lowLim w (W k).1 (cutOf w (W k).2.1) (cutOf w (W k).2.2)
    (∀ k, GoodSpec w (W k).2.1 ∧ GoodSpec w (W k).2.2) → ∑ k, (e k : ℝ) * y k = c →
      ∃ d : ℤ, c = d * l ∧ ∀ (s : F14.Side) (x : ℝ), x ≠ 0 →
        ∑ k with (W k).1 = s ∧ y k = x, e k = if x = sideVal w s 0 then d else 0

/-- The path in the plane started at `z`, without an end, in the unit `1/l`. -/
def rawSides (z : ℝ × ℝ) (l : ℝ) (w : S07.RawPath) : S12.SidePath := P661.limPath (⊤, P145.shiftPath z w) l

/-- A cut of a path without an end. -/
def RawSpec (w : S12.SidePath) : Spec → Prop
  | .inl _ => True
  | .inr (κ, f, r, _) => 0 < κ ∧ ∃ τ, IsRank w κ f r τ

/-- **No accidental relation on the raw path** (two independent Cauchy processes from a fixed point of the quadrant): in a relation between the infima of the
two sides between fixed cuts and a constant, all equal values cancel, except the two starting values. -/
def RawGeneric : Prop :=
  ∀ (P : Measure S07.RawPath), S07.IsRawCauchyLaw P → ∀ z : ℝ × ℝ, 0 < z.1 → 0 < z.2 → ∀ l : ℝ, 0 < l →
    ∀ (c : ℝ) (N : ℕ) (W : Fin N → F14.Side × Spec × Spec) (e : Fin N → ℤ), ∀ᵐ v ∂P,
      let w := rawSides z l v
      let y := fun k => lowLim w (W k).1 (cutOf w (W k).2.1) (cutOf w (W k).2.2)
      (∀ k, RawSpec w (W k).2.1 ∧ RawSpec w (W k).2.2) → ∑ k, (e k : ℝ) * y k = c →
        ∀ (s : F14.Side) (x : ℝ), x ≠ 0 → x ≠ sideVal w s 0 → ∑ k with (W k).1 = s ∧ y k = x, e k = 0

/-- Infima between cuts, and "the cut is good", are measurable up to null sets, for measurable paths and cuts. -/
def LowMeasurable : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [SFinite μ] (w : X → S12.SidePath) (σ σ' : X → Spec), Measurable w → Measurable σ → Measurable σ' →
    (∀ s, NullMeasurable (fun x => lowLim (w x) s (cutOf (w x) (σ x)) (cutOf (w x) (σ' x))) μ) ∧
    NullMeasurableSet {x | GoodSpec (w x) (σ x)} μ ∧ NullMeasurable (fun x => (cutOf (w x) (σ x)).1) μ

/-! The path at an address against everything above it. -/

open S48 in
/-- **One fan.** Paths and source numbers at the strict ancestors, then the source number at `a`, then the path at `a`: each is absolutely continuous to a free
one given the former. -/
def FanChain : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [MeasurableSpace Z] (T : TreeSpace Ω) (Φ : FanSpace T Z), IsFan Φ → Φ.start = none → ∀ a : List ℕ,
    let above : Z → (Fin a.length → S07.CornerPath) × (Fin a.length → ℝ) := fun z => (fun i => Φ.path z (a.take i), fun i => Φ.marks z (a.take i) 0)
    Φ.law.map (fun z => (above z, Φ.marks z a 0)) ≪ (Φ.law.map above).prod seedLaw ∧
    Φ.law.map (fun z => ((above z, Φ.marks z a 0), Φ.path z a)) ≪ (Φ.law.map fun z => (above z, Φ.marks z a 0)).prod (S07.uniformSplitLaw 1)

def pathAt (L : PrimaryLimit) (A : S12.Address) : S12.SidePath := path (P661.nodePart (L.tree A))

/-- What is above the address `a` on the side `s` of the central loop: paths and source numbers at the strict ancestors on this side, and the length. -/
def above (L : PrimaryLimit) (s : Bool) (a : List ℕ) : (Fin a.length → S12.SidePath) × (Fin a.length → ℝ) × ℝ :=
  (fun i => pathAt L (S48.sideAddress s (a.take i)), fun i => L.sources (Encodable.encode (S48.sideAddress s (a.take i))),
    L.perimeter (S48.sideAddress s a))

/-- **The same in the limit of both kinds of extraction**, in the unit of the scale. -/
def ChainLaw : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), Extraction p → HasMosaicLimits p → ∀ (s : Bool) (a : List ℕ),
    let src := fun ω => (p.limit ω).sources (Encodable.encode (S48.sideAddress s a))
    let up := fun ω => above (p.limit ω) s a
    AEMeasurable up p.law ∧ AEMeasurable src p.law ∧ AEMeasurable (fun ω => pathAt (p.limit ω) (S48.sideAddress s a)) p.law ∧
    p.law.map (fun ω => (up ω, src ω)) ≪ (p.law.map up).prod seedLaw ∧
    p.law.map (fun ω => ((up ω, src ω), pathAt (p.limit ω) (S48.sideAddress s a))) ≪
      ((p.law.map fun ω => (up ω, src ω)).prod (S07.uniformSplitLaw 1)).map fun q => (q.1, P661.limPath q.2 q.1.1.2.2)

end CriticalFK.P1645
