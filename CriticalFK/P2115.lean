import CriticalFK.P2115Whole
import CriticalFK.P2069Assembly
import CriticalFK.P2067Plan
import CriticalFK.P1681
import CriticalFK.P1648Main

/-! P2115: **the ports of two linked charts agree** (`P2069.Gap6`). If they differ for infinitely many sizes, take an ultrafilter on these sizes; both sequences together are a `Duo`, whose signature is constant. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2115
open I01 P1995 P2069

/-- **The signature is constant along both sequences.** -/
theorem Duo.signature (D : Duo) : Fixed D.F fun z => portSignature (P965.portLabels (D.Z z).x (D.Z z).P (D.Z z).h (D.Z z).m) := by
  have hc : ∀ b c, chartPorts (D.A c).h b = chartPorts (D.A false).h b := fun b c => by cases c; exacts [rfl, chart_ports D.form b]
  refine signature_settles (W := D.world) (bs := fun z => P965.portLabels (D.Z z).x (D.Z z).P (D.Z z).h (D.Z z).m)
    (k := (chartPorts (D.A false).h true ++ chartPorts (D.A false).h false).length) (.of_forall fun z => ?_) fun r _ => ?_
  · simp only [P965.portLabels, List.length_map]
    rw [show chartPorts (D.Z z).h true = _ from hc true z.1, show chartPorts (D.Z z).h false = _ from hc false z.1]
  · cases hr : (chartPorts (D.A false).h true ++ chartPorts (D.A false).h false)[r]? with
    | none => exact (Good.nil.congr (.of_forall fun z => by
        simp only [P965.portLabels, List.getElem?_map]
        rw [show chartPorts (D.Z z).h true = _ from hc true z.1, show chartPorts (D.Z z).h false = _ from hc false z.1, hr]; rfl)).okay
    | some a => exact (D.port a.1 a.2.1 a.2.2).okay.congr (.of_forall fun z => by
        simp only [P965.portLabels, List.getElem?_map]
        rw [show chartPorts (D.Z z).h true = _ from hc true z.1, show chartPorts (D.Z z).h false = _ from hc false z.1, hr]; rfl)

/-- **The ports agree**, at two points where the charts are regular. -/
theorem ports_of {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {c : FiniteChartCode} {h' : ℕ} {p : Ω × MosaicMarks} {p' : Ω' × MosaicMarks}
    (Ex : P1649.Env x.primary p.1 p.2 c.key.requests) (Ey : P1649.Env y.primary p'.1 p'.2 h') (hR : ∀ᶠ j in atTop, c.Realized (x.primary.finite j p.1) (x.primary.scale j) p.2)
    (form : SameForm (mosaicRequests c.key.requests) (mosaicRequests h')) (a1 : Clock (stages x c.key.requests p) (stages y h' p')) (a2 : Walk (stages x c.key.requests p) (stages y h' p'))
    (a3 : Rigid (stages x c.key.requests p) (stages y h' p')) (a4 : Order (stages x c.key.requests p) (stages y h' p')) : Ports (stages x c.key.requests p) (stages y h' p') := by
  by_contra hn
  obtain ⟨S, hS⟩ : ∃ S : Set ℕ, S = {j | ¬ portSignature (P965.portLabels (stages y h' p' j).x (stages y h' p' j).P (stages y h' p' j).h (stages y h' p' j).m) =
      portSignature (P965.portLabels (stages x c.key.requests p j).x (stages x c.key.requests p j).P (stages x c.key.requests p j).h (stages x c.key.requests p j).m)} := ⟨_, rfl⟩
  have hf : ∃ᶠ j in atTop, j ∈ S := by rw [hS]; exact not_eventually.1 hn
  have ne : (atTop ⊓ 𝓟 S).NeBot := frequently_mem_iff_neBot.1 hf
  obtain ⟨U, hU⟩ : ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ⊓ 𝓟 S := Ultrafilter.exists_le _
  let D : Duo :=
    { A := fun b => match b with
        | false => ⟨Ω, _, x.primary, p.1, p.2, c.key.requests⟩
        | true => ⟨Ω', _, y.primary, p'.1, p'.2, h'⟩
      E := fun b => by cases b; exacts [Ex, Ey]
      U := U
      top := hU.trans inf_le_left
      form := form
      clock := a1
      walk := a2
      rigid := a3
      order := a4
      real := ⟨c, rfl, hR⟩ }
  obtain ⟨t, ht⟩ := D.signature
  have hbad : ∀ᶠ j in (U : Filter ℕ), j ∈ S := le_principal_iff.1 (hU.trans inf_le_right)
  obtain ⟨j, h1, h2, h3⟩ := (hbad.and (Duo.pair ht)).exists
  rw [hS] at h1
  exact h1 (h3.trans h2.symm)

/-- **`P2069.Gap6`.** -/
theorem Gap6_of (hi : CriticalFK.I01.FieldInputMeasurable) (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P2069.Gap6 := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr z a Z ha U W hW K hK hKW e G hG hg ρ hρ hZ m Γ hΓ hl
  have env : ∀ {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}, IsSurface κ x → ∀ h, ∀ᵐ q ∂(x.primary.law.prod mosaicMarkLaw), eventuallyAdmissible x.primary q.1 h q.2 → P1649.Env x.primary q.1 q.2 h := fun hx h => by
    obtain ⟨h1, h2⟩ := P1821.parts hx
    exact P1649.env_ae hT hF (P1681.Gap8_of hT hF (P1648.tame_false hT hF)) (P1648.tops_fixed hT hF) h1 h2 h
  obtain ⟨N', s1, m1, n1⟩ := exists_measurable_superset_of_null (ae_iff.1 (ae_all_iff.2 fun h => env hy.1 h))
  refine ⟨N', m1, n1, ?_⟩
  have : IsProbabilityMeasure x.primary.law := (P589.surface_core _ x hx.1).1
  have fx := hΓ.fst_ae (P2067.sample_ae hi hx.1 (Measure.ae_ae_of_ae_prod (env hx.1 e.1.key.requests)))
  filter_upwards [fx] with r Ex
  filter_upwards [Ex] with u Ex hu hB h' l' w₀ hE
  refine ⟨univ, univ_mem, fun w _ hN ⟨a1, a2, a3, a4, a5⟩ => ?_⟩
  have hR : ∀ᶠ j in atTop, e.1.Realized (x.primary.finite j r.1.1) (x.primary.scale j) u := by
    obtain ⟨bound, hb⟩ := (hg _ hu).1.2.1
    exact Eventually.mono hb fun j hj => hj.2
  have Ey : P1649.Env y.primary (mixed e r.2.1 l' w₀ w).1 (mixed e r.2.1 l' w₀ w).2 h' := by
    by_contra h
    exact hN (s1 fun k => h (k h' a3))
  exact ports_of (Ex (hR.mono fun j hj => hj.1)) Ey hR hE.form a1 a2 a4 a5

end CriticalFK.P2115
#print axioms CriticalFK.P2115.Gap6_of
#check (CriticalFK.P2115.Gap6_of : CriticalFK.I01.FieldInputMeasurable → CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.P2069.Gap6)
