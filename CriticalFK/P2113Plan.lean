import CriticalFK.P2113Good
import CriticalFK.P2113Far

/-! P2113: LENGTHS OF ARCS ARE RIGID (`P2069.Gap4`), from the pieces of the plan `P2114Plan`. No own pieces are left.
The proof: `far_near` (places far apart in x have the same strict order in y; this is the only use of the pieces of P2114), `pt_ae` (what holds for one surface almost surely), `Duo.rigid` (deterministic: two good points with this order are rigid). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2113
open I01 P1995 P2067 P2069 P2110 P1645

/-- **The rigidity of the lengths, from the order of the places which are far apart.** -/
theorem Gap4_far (hi : CriticalFK.I01.FieldInputMeasurable) (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (hC : CriticalFK.S02.T1_1) (h9 : CriticalFK.S08.P5_9)
    (H : Near (Clock ⊗ Walk ⊗ Adm) FarOrder) : CriticalFK.P2069.Gap4 := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr z a Z ha U W hW K hK hKW e G hG hg ρ hρ hZ m Γ hΓ hl
  obtain ⟨N₁,m1,n1,a1⟩ := H κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr z a Z ha U W hW K hK hKW e G hG hg ρ hρ hZ m Γ hΓ hl
  have hN := ae_all_iff.2 fun h' : ℕ => pt_ae hT hF hC h9 hy.1 h'
  obtain ⟨N₀,s0,m0,n0⟩ := exists_measurable_superset_of_null (ae_iff.1 hN)
  refine ⟨N₁ ∪ N₀,m1.union m0,measure_union_null n1 n0,?_⟩
  have fx := hΓ.fst_ae (sample_ae hi hx.1 (Measure.ae_ae_of_ae_prod (pt_ae hT hF hC h9 hx.1 e.1.key.requests)))
  filter_upwards [a1,fx] with r b1 b2
  filter_upwards [b1,b2] with u c1 c2 hGu hB h' l' w₀ X
  obtain ⟨V,hV,d1⟩ := c1 hGu hB h' l' w₀ X
  refine ⟨V,hV,fun w hw hwN hA => ?_⟩
  obtain ⟨bound,hb⟩ := (hg _ hGu).1.2.1
  have hbd : ∀ᶠ j in atTop, (r.1.1,u) ∈ finiteChartEvent x.primary e.1 bound j := hb
  have yy : ∀ h₁ : ℕ, eventuallyAdmissible y.primary r.2.1 h₁ (mix (blockMarks e) w₀ w,l') → Pt y.primary (mixed e r.2.1 l' w₀ w) h₁ := by
    by_contra hh
    exact hwN (.inr (s0 hh))
  have D : Duo x.primary (r.1.1,u) e.1.key.requests y.primary (mixed e r.2.1 l' w₀ w) h' :=
    ⟨c2 (hbd.mono fun j hj => hj.2.1),yy h' hA.2.2,X.form,hA.1,hA.2.1,d1 w hw (fun h => hwN (.inl h)) hA⟩
  exact D.rigid

/-- **THE PLAN.** -/
theorem Gap4_plan (hi : CriticalFK.I01.FieldInputMeasurable) (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (hC : CriticalFK.S02.T1_1) (h9 : CriticalFK.S08.P5_9)
    (g1 : CriticalFK.P2114.Gap1) (g2 : CriticalFK.P2114.Gap2) (g3 : CriticalFK.P2114.Gap3) (g4 : CriticalFK.P2114.Gap4) (g6 : CriticalFK.P2114.Gap6) (g7 : CriticalFK.P2114.Gap7)
    (g8 : CriticalFK.P2114.Gap8) : CriticalFK.P2069.Gap4 :=
  Gap4_far hi hT hF hC h9 (far_near hi hT hF hC h9 g1 g2 g3 g4 g6 g7 g8)

end CriticalFK.P2113
#print axioms CriticalFK.P2113.Gap4_plan
