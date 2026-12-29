import CriticalFK.P800Transport
import CriticalFK.P800Readout

/-! P800: measurable filling readout, including junk inputs. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P800
open I01 S48

local instance (p : ℕ) : MeasurableSpace (Option (Fin p)) := ⊤
local instance (p : ℕ) : DiscreteMeasurableSpace (Option (Fin p)) := ⟨fun _ => trivial⟩

theorem fillings_measurable (w : P657.Window) : Measurable (P657.fillings w) := by
  apply measurable_from_prod_countable_right
  intro D
  change Measurable (fun u : Seeds => fun i : ℕ => P657.fillings w (D,u) i)
  cases hJ : joinedDisk D.2 with
  | none => simpa only [P657.fillings,hJ] using
      (measurable_const : Measurable (fun _ : Seeds => fun _ : ℕ =>
        (⟨0,S03.pointDisk⟩ : S08.Filling)))
  | some J =>
    let f : List (PeelEvent (ST1.representative J.sample.1)) → Fillings := fun tr i =>
      ((tr[i]?).map (fun ev => ev.child.filling)).getD ⟨0,S03.pointDisk⟩
    have hm := P800.measurable_varying (fun o =>
      P800.trace_readout_measurable J.sample (P800.startWithSlot J w o) f)
      ((P800.cyclicSlot_measurable _).comp (measurable_pi_apply (1,J.interior.key,0)))
    simpa only [P657.fillings,hJ,seeded,P800.startCaller_eq,sourceSeed,f,Function.comp_apply] using hm

theorem observation_measurable (w : P657.Window) : Measurable (observation w) :=
  (((rootRecord_measurable w).fst).prodMk (rootRecord_measurable w).snd.fst).prodMk
    P657.rootNumbers_measurable

end CriticalFK.P800

#print axioms CriticalFK.P800.fillings_measurable
#print axioms CriticalFK.P800.rootRecord_measurable
