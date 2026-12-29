import CriticalFK.P2117Whole
import CriticalFK.P2115

/-! P2117: **the transports out of slices agree** (`P2069.Gap8`). If one differs for infinitely many sizes, take an ultrafilter on these sizes; both sequences together are a `P2115.Duo`, along which orientation and number of branches are constant (`to_all`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2117
open I01 P1995 P2069

/-- **The transports agree**, at two points where the charts are regular. -/
theorem transports_of {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {c : FiniteChartCode} {h' : ℕ} {p : Ω × MosaicMarks} {p' : Ω' × MosaicMarks}
    (Ex : P1649.Env x.primary p.1 p.2 c.key.requests) (Ey : P1649.Env y.primary p'.1 p'.2 h') (Gx : P1338.Good x.primary p.1 c.key.requests p.2) (Gy : P1338.Good y.primary p'.1 h' p'.2)
    (Kx : ∃ l, ∀ᶠ j in atTop, chartMarkKeys (x.primary.finite j p.1) c.key.requests = l) (Ky : ∃ l, ∀ᶠ j in atTop, chartMarkKeys (y.primary.finite j p'.1) h' = l)
    (hR : ∀ᶠ j in atTop, c.Realized (x.primary.finite j p.1) (x.primary.scale j) p.2)
    (form : SameForm (mosaicRequests c.key.requests) (mosaicRequests h')) (a1 : Clock (stages x c.key.requests p) (stages y h' p')) (a2 : Walk (stages x c.key.requests p) (stages y h' p'))
    (a3 : Rigid (stages x c.key.requests p) (stages y h' p')) (a4 : Order (stages x c.key.requests p) (stages y h' p')) :
    Carry MosaicRequest.isChunk (stages x c.key.requests p) (stages y h' p') := by
  intro i k i' k'
  by_contra hn
  obtain ⟨S, hS⟩ : ∃ S : Set ℕ, S = {j | ¬ ∀ r, (stages x c.key.requests p j).req i = some r → r.isChunk = true → ((stages y h' p' j).carry i k i' k').1 = ((stages x c.key.requests p j).carry i k i' k').1 ∧
      ((stages y h' p' j).carry i k i' k').2.length = ((stages x c.key.requests p j).carry i k i' k').2.length} := ⟨_, rfl⟩
  have hf : ∃ᶠ j in atTop, j ∈ S := by rw [hS]; exact not_eventually.1 hn
  have ne : (atTop ⊓ 𝓟 S).NeBot := frequently_mem_iff_neBot.1 hf
  obtain ⟨U, hU⟩ : ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ⊓ 𝓟 S := Ultrafilter.exists_le _
  let D : P2115.Duo :=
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
  have hbad : ∀ᶠ j in (U : Filter ℕ), j ∈ S := le_principal_iff.1 (hU.trans inf_le_right)
  cases hr : (mosaicRequests c.key.requests)[i]? with
  | none =>
    obtain ⟨j, hj⟩ := hbad.exists
    rw [hS] at hj
    exact hj fun r h => by cases hr.symm.trans h
  | some r =>
    by_cases hc : r.isChunk = true
    swap
    · obtain ⟨j, hj⟩ := hbad.exists
      rw [hS] at hj
      exact hj fun r' h h1 => by cases hr.symm.trans h; exact (hc h1).elim
    obtain ⟨t, ht⟩ := to_all (D := D) (fun b => by cases b; exacts [Gx, Gy]) (fun b => by cases b; exacts [Kx, Ky]) hr hc k i' k'
    obtain ⟨j, h1, h2, h3⟩ := (hbad.and (P2115.Duo.pair (D := D) ht)).exists
    rw [hS] at h1
    refine h1 fun r' _ _ => ?_
    have h4 := h3.trans h2.symm
    exact ⟨(Prod.ext_iff.1 h4).1, (Prod.ext_iff.1 h4).2⟩

/-- **`P2069.Gap8`.** -/
theorem Gap8_of (hi : CriticalFK.I01.FieldInputMeasurable) (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P2069.Gap8 := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr z a Z ha U W hW K hK hKW e G hG hg ρ hρ hZ m Γ hΓ hl
  have env : ∀ {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}, IsSurface κ x → ∀ h, ∀ᵐ q ∂(x.primary.law.prod mosaicMarkLaw), eventuallyAdmissible x.primary q.1 h q.2 →
      P1649.Env x.primary q.1 q.2 h ∧ P1338.Good x.primary q.1 h q.2 ∧ ∃ l, ∀ᶠ j in atTop, chartMarkKeys (x.primary.finite j q.1) h = l := fun hx h => by
    obtain ⟨h1, h2⟩ := P1821.parts hx
    filter_upwards [P1649.env_ae hT hF (P1681.Gap8_of hT hF (P1648.tame_false hT hF)) (P1648.tops_fixed hT hF) h1 h2 h, P1338.good_ae hT hF h1 h2 h, P964.Gap3_of hT hF _ _ h1 h2 h] with q q1 q2 q3 hq
    exact ⟨q1 hq, q2 hq, q3 hq⟩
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
  obtain ⟨Ey, Gy, Ky⟩ : P1649.Env y.primary (mixed e r.2.1 l' w₀ w).1 (mixed e r.2.1 l' w₀ w).2 h' ∧ P1338.Good y.primary (mixed e r.2.1 l' w₀ w).1 h' (mixed e r.2.1 l' w₀ w).2 ∧
      ∃ l, ∀ᶠ j in atTop, chartMarkKeys (y.primary.finite j (mixed e r.2.1 l' w₀ w).1) h' = l := by
    by_contra h
    exact hN (s1 fun k => h (k h' a3))
  obtain ⟨Ex, Gx, Kx⟩ := Ex (hR.mono fun j hj => hj.1)
  exact transports_of Ex Ey Gx Gy Kx Ky hR hE.form a1 a2 a4 a5

end CriticalFK.P2117
#print axioms CriticalFK.P2117.Gap8_of
#check (CriticalFK.P2117.Gap8_of : CriticalFK.I01.FieldInputMeasurable → CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.P2069.Gap8)
