import CriticalFK.P800Measurable
import CriticalFK.P800Padding

/-! P800: the fixed-disk comparison needed before applying the Boltzmann law. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P800
open I01 S48

/-- Side lengths depend on the cyclic positions, not on the names of the darts. -/
def canonicalSplit (k s t : ℕ) : S08.SideLengths :=
  (frameAt (List.range k) s t).lengths

/-- The filling read from its chosen source occurrence. -/
def rerootF (D : S08.Filling) (s : ℕ) : S08.Filling :=
  ⟨D.1,(reroot D.2 s).getD D.2⟩

/-- Read the word and detached children, with no stopped survivor. -/
def routeReadout (D : S08.Filling) (s t : ℕ) (u : Seeds) :
    List F14.Step × Fillings :=
  match joinedDisk D.2 with
  | none => ([],fun _ => P480.ptF)
  | some J =>
    let tr := routeTrace (seeded J u) J.interior s t
    (tr.map (·.step),P480.seqOf (tr.map (fun a => a.child.filling)))

theorem routeReadout_congr (D : S08.Filling) (s t : ℕ) (u v : Seeds)
    (h : ∀ i, loopSign u i = loopSign v i) :
    routeReadout D s t u = routeReadout D s t v := by
  cases hJ : joinedDisk D.2 with
  | none => simp only [routeReadout,hJ]
  | some J =>
    have ht : routeTrace (seeded J u) J.interior s t =
        routeTrace (seeded J v) J.interior s t :=
      P800.peelTrace_congr J.sample u v
        (fun a => h (physicalLoopKey (ST1.representative J.sample.1) a)) _ _
    simp only [routeReadout,hJ,ht]

theorem routeReadout_measurable (D : S08.Filling) (s t : ℕ) :
    Measurable (routeReadout D s t) := by
  letI : Nonempty (List F14.Step × Fillings) := ⟨([],fun _ => P480.ptF)⟩
  cases hJ : joinedDisk D.2 with
  | none =>
    have he : routeReadout D s t = fun _ => ([],fun _ => P480.ptF) := by
      funext u
      simp only [routeReadout,hJ]
    rw [he]
    exact measurable_const
  | some J =>
    have hm : Measurable (fun u : Seeds => fun a : ST1.Flag (ST4.size J.index) =>
        physicalDirection (seeded J u) a) :=
      measurable_pi_iff.2 (P800.physicalDirection_measurable J.sample)
    apply P800.measurable_fibres _ hm
    intro u v h
    have ht : routeTrace (seeded J u) J.interior s t =
        routeTrace (seeded J v) J.interior s t :=
      P800.peelTrace_congr J.sample u v (congrFun h) _ _
    simp only [routeReadout,hJ,ht]

/-- Comparison on each individual disk; no Boltzmann mixing is in this statement. -/
def PhysicalRouteLaw : Prop :=
  ∀ k, 2 ≤ k → ∀ (D : S03.Disk k) (s t : ℕ), s < k → t < k → s ≠ t →
    seedsLaw.map (routeReadout ⟨k,D⟩ s t) =
      P480.seqLaw.map (fun u => detachedEx (canonicalSplit k s t) (rerootF ⟨k,D⟩ s,u))

-- Minimal perimeter and both extreme target positions.
example : canonicalSplit 2 0 1 = ⟨0,0⟩ := by decide
example : canonicalSplit 6 0 1 = ⟨0,4⟩ := by decide
example : canonicalSplit 6 0 5 = ⟨4,0⟩ := by decide
example (d : Fillings) : pad 0 d = fun _ => P480.ptF := by
  funext i
  simp only [pad,Nat.not_lt_zero,ite_false]

end CriticalFK.P800

#print axioms CriticalFK.P800.routeReadout_measurable
#print axioms CriticalFK.P800.routeReadout_congr
