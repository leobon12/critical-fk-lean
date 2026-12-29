import CriticalFK.P1295Plan

/-! P1558: the repaired form of `P1295.Gap2`. New is one hypothesis,
`Chain`: all callers between the entry d and the caller c' are inherited, and each one which is
detached by a bridge starts at the slot where the route into the detached disk goes on. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1558
open I01 P559 P1295

/-- The slot `u` is the active one of a route which enters the disk detached by the bridge `e`:
it is the slot of this disk next to the paired slot. (For other steps nothing is said.) -/
def Goes {k : ℕ} (x : FiniteSample k) (e : PeelEvent (ST1.representative x.1.1)) (u : ℕ) : Prop :=
  ∀ (z : PeelState (ST1.representative x.1.1)) (s : F14.Side) (j : ℕ), IsPeelEvent x z e →
    e.step = .bridge s j → (z.frame.sideList s)[(z.frame.sideList s).length - j]? = some u

/-- Every caller on the way b' (below d) is inherited, and starts at the right slot of its pinch.
The second half holds for every right bridge (`P1558.goes_right`). -/
def Chain {k : ℕ} (x : FiniteSample k) (d : FanCaller (ST1.representative x.1.1))
    (b' : S12.Address) : Prop :=
  ∀ (a : S12.Address) (i : ℕ), a ++ [i] <+: b' → ∀ f h, descendCaller x d a = some f →
    (callerChildren x f)[i]? = some h → h.fresh = false ∧
      ∀ e ∈ callerTrace x f, h = detachedCaller x f e → Goes x e h.active

/-- `P1295.Invariant` with the hypothesis `Chain`; nothing else is changed. -/
def Invariant {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (c : FiniteChartCode)
    (b : Fin c.blocks) (bound : ℕ) : Prop :=
  ∀ j, ∀ᵐ z ∂finiteChartMeasure p c bound j, ∀ i d, finiteEntry p c b j i z = some d →
    d.fresh = false →
    let x := (p.finite j z.1).2.1
    let tree := fun f => callerTree x f (p.scale j) (pairAreaUnit (p.scale j))
    ∀ (b' : S12.Address) (k : ℕ) (r : S12.Address) c' e, descendCaller x d b' = some c' →
      Chain x d b' →
      c'.fresh = false → e ∈ callerTrace x c' →
      (callerChildren x c')[k]? = some (detachedCaller x c' e) →
      (r ≠ [] → (detachedCaller x c' e).fresh = true) → 0 < e.child.filling.1 →
      ∀ (q : DiskEntry) (g : ℕ), q.1 = 0 → (mapQuery x d.disk q).target x = some g →
        g ∈ e.after.disk.boundary → g ≠ e.after.frame.active →
        (∀ h ∈ (mapQuery x d.disk q).eligible, h ∉ e.child.boundary) →
        ∃ k' : ℕ, ∀ r' : S12.Address, r' = [] ∨ r' = r →
          nodeArea (tree (mapQuery x d.disk q) (k' :: r')) = nodeArea (tree d (b' ++ k :: r')) ∧
          |nodePerim (tree (mapQuery x d.disk q) (k' :: r')) -
            nodePerim (tree d (b' ++ k :: r'))| ≤ 2 / p.scale j

/-- `P1295.Gap2` for the repaired statement. -/
def Gap2Repaired : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω)
    (F : LocalReaders) (L : BlockLimits Ω), IsBlockExtraction p F L → ∀ c, c.Separable →
    ∀ (b : Fin c.blocks) bound, Invariant p c b bound

end CriticalFK.P1558
