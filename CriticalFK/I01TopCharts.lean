import CriticalFK.I01StatementsChartReadouts
import CriticalFK.I01StatementsS15General3
import CriticalFK.I01StatementsS15General1
import CriticalFK.S15

/-! The Section 8 logical assemblies use only closed I01 obligations. -/
noncomputable section
namespace CriticalFK.I01

theorem P8_3_of (h : U8_5_transverse) : P8_3 := by
  intro Ω _ x hx hs
  exact S15.P8_3_of (rawPrototype x) (h Ω x hx hs)

theorem E8_1_of (hp : P8_3) (hs : U8_5_scale_equivalence) : E8_1 := by
  intro Ω _ x hx hi
  exact S15.E8_1_of (rawPrototype x) (hp Ω x hx hi) hs

theorem C8_4_on_of (ha : C8_4a) (hb : C8_4b) (hv : U8_5_volume) : C8_4_on :=
  ⟨ha,hb,hv⟩

#print axioms P8_3_of
#print axioms E8_1_of
#print axioms C8_4_on_of

end CriticalFK.I01
