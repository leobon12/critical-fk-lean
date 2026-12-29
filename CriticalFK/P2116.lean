import CriticalFK.P2116Whole
import CriticalFK.P2069Assembly
import CriticalFK.P2067Plan
import CriticalFK.P1681
import CriticalFK.P1648Main
import CriticalFK.P1338Main
import CriticalFK.P964

/-! P2116: **the transports out of sweeps have the same orientation and as many branches in two linked charts** (`P2069.Gap7`). If they differ for infinitely many sizes, take an ultrafilter on these sizes; both sequences together
are a `Duo`, along which orientation and number of branches are constant (`to_all`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2116
open I01 P1995 P2069
open P2115 (Duo)

/-- What is used of a sample with marks and an admissible list. -/
structure Fit {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks) (h : ℕ) : Prop where
  env : P1649.Env p ω m h
  good : P1338.Good p ω h m
  keys : ∃ l, ∀ᶠ j in atTop, chartMarkKeys (p.finite j ω) h = l

theorem fit_ae (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x) (h : ℕ) :
    ∀ᵐ q ∂(x.primary.law.prod mosaicMarkLaw), eventuallyAdmissible x.primary q.1 h q.2 → Fit x.primary q.1 q.2 h := by
  obtain ⟨h1, h2⟩ := P1821.parts hx
  filter_upwards [P1649.env_ae hT hF (P1681.Gap8_of hT hF (P1648.tame_false hT hF)) (P1648.tops_fixed hT hF) h1 h2 h, P1338.good_ae hT hF h1 h2 h, P964.Gap3_of hT hF Ω _ h1 h2 h] with q a b c hq
  exact ⟨a hq, b hq, c hq⟩

/-- **The transports out of sweeps agree**, at two points where the charts are regular. -/
theorem carry_of {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {c : FiniteChartCode} {h' : ℕ} {p : Ω × MosaicMarks} {p' : Ω' × MosaicMarks}
    (Ex : Fit x.primary p.1 p.2 c.key.requests) (Ey : Fit y.primary p'.1 p'.2 h') (hR : ∀ᶠ j in atTop, c.Realized (x.primary.finite j p.1) (x.primary.scale j) p.2)
    (form : SameForm (mosaicRequests c.key.requests) (mosaicRequests h')) (a1 : Clock (stages x c.key.requests p) (stages y h' p')) (a2 : Walk (stages x c.key.requests p) (stages y h' p'))
    (a3 : Rigid (stages x c.key.requests p) (stages y h' p')) (a4 : Order (stages x c.key.requests p) (stages y h' p')) : Carry MosaicRequest.isSweep (stages x c.key.requests p) (stages y h' p') := by
  intro i k i' k'
  by_contra hn
  obtain ⟨S, hS⟩ : ∃ S : Set ℕ, S = {j | ¬ ∀ r, (stages x c.key.requests p j).req i = some r → r.isSweep = true →
    ((stages y h' p' j).carry i k i' k').1 = ((stages x c.key.requests p j).carry i k i' k').1 ∧ ((stages y h' p' j).carry i k i' k').2.length = ((stages x c.key.requests p j).carry i k i' k').2.length} := ⟨_, rfl⟩
  have hf : ∃ᶠ j in atTop, j ∈ S := by rw [hS]; exact not_eventually.1 hn
  have ne : (atTop ⊓ 𝓟 S).NeBot := frequently_mem_iff_neBot.1 hf
  obtain ⟨U, hU⟩ : ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ⊓ 𝓟 S := Ultrafilter.exists_le _
  let D : Duo :=
    { A := fun b => match b with
        | false => ⟨Ω, _, x.primary, p.1, p.2, c.key.requests⟩
        | true => ⟨Ω', _, y.primary, p'.1, p'.2, h'⟩
      E := fun b => by cases b; exacts [Ex.env, Ey.env]
      U := U
      top := hU.trans inf_le_left
      form := form
      clock := a1
      walk := a2
      rigid := a3
      order := a4
      real := ⟨c, rfl, hR⟩ }
  have hbad : ∀ᶠ j in (U : Filter ℕ), j ∈ S := le_principal_iff.1 (hU.trans inf_le_right)
  obtain ⟨j₀, h0⟩ := hbad.exists
  rw [hS] at h0
  simp only [mem_ofPred_eq, not_forall] at h0
  obtain ⟨r, hr, hs, -⟩ := h0
  have hr : (mosaicRequests (D.A false).h)[i]? = some r := hr
  obtain ⟨t, ht⟩ := to_all (D := D) (fun b => by cases b; exacts [Ex.good, Ey.good]) (fun b => by cases b; exacts [Ex.keys, Ey.keys]) hr hs k i' k'
  obtain ⟨j, h1, h2, h3⟩ := (hbad.and (Duo.pair (D := D) ht)).exists
  rw [hS] at h1
  refine h1 fun _ _ _ => ?_
  have h4 : carry2 (port D i true k (true,j)) (port D i' false k' (true,j)) = carry2 (port D i true k (false,j)) (port D i' false k' (false,j)) := h3.trans h2.symm
  have h5 := congrArg Prod.fst h4
  have h6 := congrArg Prod.snd h4
  exact ⟨h5, h6⟩

/-- **`P2069.Gap7`.** -/
theorem Gap7_of (hi : CriticalFK.I01.FieldInputMeasurable) (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P2069.Gap7 := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr z a Z ha U W hW K hK hKW e G hG hg ρ hρ hZ m Γ hΓ hl
  obtain ⟨N', s1, m1, n1⟩ := exists_measurable_superset_of_null (ae_iff.1 (ae_all_iff.2 fun h => fit_ae hT hF hy.1 h))
  refine ⟨N', m1, n1, ?_⟩
  have : IsProbabilityMeasure x.primary.law := (P589.surface_core _ x hx.1).1
  have fx := hΓ.fst_ae (P2067.sample_ae hi hx.1 (Measure.ae_ae_of_ae_prod (fit_ae hT hF hx.1 e.1.key.requests)))
  filter_upwards [fx] with r Ex
  filter_upwards [Ex] with u Ex hu hB h' l' w₀ hE
  refine ⟨univ, univ_mem, fun w _ hN ⟨a1, a2, a3, a4, a5⟩ => ?_⟩
  have hR : ∀ᶠ j in atTop, e.1.Realized (x.primary.finite j r.1.1) (x.primary.scale j) u := by
    obtain ⟨bound, hb⟩ := (hg _ hu).1.2.1
    exact Eventually.mono hb fun j hj => hj.2
  have Ey : Fit y.primary (mixed e r.2.1 l' w₀ w).1 (mixed e r.2.1 l' w₀ w).2 h' := by
    by_contra h
    exact hN (s1 fun k => h (k h' a3))
  exact carry_of (Ex (hR.mono fun j hj => hj.1)) Ey hR hE.form a1 a2 a4 a5

end CriticalFK.P2116
#print axioms CriticalFK.P2116.Gap7_of
#check (CriticalFK.P2116.Gap7_of : CriticalFK.I01.FieldInputMeasurable → CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.P2069.Gap7)
