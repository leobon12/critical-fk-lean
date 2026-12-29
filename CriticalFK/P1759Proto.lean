import CriticalFK.P1602Moved
import CriticalFK.P1241Node

/-! The model ring `P1602.protoWindow` is connected (proof of P1895, here so that the assemblies of the pools can use it). -/
noncomputable section
open Set
namespace CriticalFK.P1759

theorem protoWindow_connected : IsPreconnected (P1602.protoWindow : Set ℂ) := by
  have h := (IGBlueprint.Lib.N79_2.isPreconnected_annulus (a := 1/2) (b := 3) (by norm_num) (by norm_num)).image (fun z : ℂ => z + 10) (by fun_prop)
  convert h using 1
  ext z
  constructor
  · intro hz; exact ⟨z - 10, hz, by ring⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨by simpa using hw.1, by simpa using hw.2⟩

end CriticalFK.P1759
