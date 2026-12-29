import CriticalFK.P2134Side
import CriticalFK.P2134Loose
import CriticalFK.P2046Secure
import CriticalFK.K19Bridges
import CriticalFK.P1692Parts
import CriticalFK.P1819

/-! P2134: `P2051.Gap8`. The clause "no piece stands twice in a group" (K19) leaves the sides of the rings. If a code has a stable chart at a typical sample, then it has a good realization
(`model_ae`), so its tables have one value in the entries `FoundRight`, and any scene with the same data has its rings on the same sides (`Model.sided`). Otherwise its charts have small mass
at large sizes (`P2046.case_stable`), and nothing is to do. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2134
open I01 I01.Wiring S03 P1856 P2051 P865

/-- **Scenes with the same data have their rings on the same sides**, if the code of one of them has a good realization. -/
theorem Model.sided {S S' : Scene} {x₀ P₀ m₀} (M : Model S.code x₀ P₀ m₀) (hF : S.Fit) (hF' : S'.Fit) (hd : S'.data = S.data) : Sided S S' := by
  have hq : localNumber ⟨S'.code, S'.block⟩ = localNumber ⟨S.code, S.block⟩ := congrArg Prod.fst hd
  have ht : tables ⟨S'.code, S'.block⟩ = tables ⟨S.code, S.block⟩ := congrArg Prod.fst (sameLocal_of_number hq).1
  have h1 : K16.tableAt ⟨S'.code, S'.block⟩ S'.real.sample S'.real.scale S'.real.marks ∈ tables ⟨S'.code, S'.block⟩ := ⟨_, _, _, hF'.2, rfl⟩
  rw [ht] at h1
  obtain ⟨x, P, m, hx, hM⟩ := h1
  intro k p p' hp hp'
  obtain ⟨i, hi, hpi⟩ := Option.bind_eq_some_iff.1 hp
  obtain ⟨i', hi', hpi'⟩ := Option.bind_eq_some_iff.1 hp'
  have h2 := congrArg (fun T => ((T[k]?).bind (·[k]?)).map (·.1)) hM
  simp only [K16.tableAt, List.getElem?_map, hi, hi', Option.map_some, Option.bind_some, Option.some.injEq] at h2
  rw [M.link hx hF.2 i] at h2
  simp only [linkAt, hpi, hpi'] at h2
  exact (decide_eq_decide.1 h2).symm

section case
variable (C : Case)

/-- Almost every stable chart shows good realizations of the code. -/
theorem model_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : ∀ᵐ s ∂C.law,
    (∀ᶠ j in atTop, C.c.Realized (C.x.primary.finite j s.1) (C.x.primary.scale j) s.2) →
      ∃ x P m, Model C.c x P m := by
  have := P599.Cut.markLaw_sfinite
  have hx := C.blocks.1
  have := (P589.surface_core C.kind C.x hx).1
  have hb := P1692.base_ae (P1621.kind_of_surface hx) h1 h3
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb,
    P1160.quiet_ae (P1819.tree_measurable hx) (hb.mono fun ω h => h.2), P2123.distinct_ae C.x.primary.law] with s a1 a2 a3 hR
  have H : P1514.Typ C.x.primary s.1 s.2 C.c.key.requests := ⟨a1.1, a1.2, a2, hR.mono fun j hj => hj.1.2.1⟩
  have long : ∀ᶠ j in atTop, ∀ (i : ℕ) (r : MosaicRequest), (mosaicRequests C.c.key.requests)[i]? = some r → isRing r = true →
      ∀ (e : PeelEvent (ST1.representative (C.x.primary.finite j s.1).2.1.1.1)) side runs,
      (mosaicTrace (C.x.primary.finite j s.1) r.address)[firstAt (C.x.primary.finite j s.1) (C.x.primary.scale j) s.2 (mosaicRequests C.c.key.requests) i]? = some e →
        e.step = F14.Step.face side runs → 4 ≤ ⌊(runs.length : ℝ) * mosaicTime s.2 (P2123.fin r)⌋₊ := by
    refine fin_ev fun i r hi => ?_
    by_cases hr : isRing r = true
    swap; · exact .of_forall fun j h => absurd h hr
    -- the end of a slice is a positive time
    have hu : 0 < mosaicTime s.2 (P2123.fin r) := by
      obtain ⟨j, hj⟩ := hR.exists
      have hv := (adm_of hj.1).valid i r hi
      obtain ⟨_, e, _, side, runs, -, he, -, -, -, hs, l0, -, -⟩ := ring_read hr hv
      have o2 := (P1514.ring_outer hr hv he hs).2
      rw [P2123.cuts_eq r hr] at o2
      by_contra hn
      rw [Nat.floor_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_lt.1 hn))] at o2
      omega
    filter_upwards [P1800.ring_grows H hi hr ⌈4 / mosaicTime s.2 (P2123.fin r)⌉₊] with j hj _ e side runs he hs
    refine Nat.le_floor ?_
    have h4 := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).2 (hj e side runs he hs))
    rw [div_le_iff₀ hu] at h4
    exact_mod_cast h4
  obtain ⟨j, k1, k2, k3, k4⟩ := (hR.and ((P1514.sit_ev H).and ((loose_ev H).and long))).exists
  exact ⟨_, _, _, k1, k2, k3, a3, k4⟩

/-- **Sides**: `P2051.Gap8`, half (a). -/
theorem window_of_sided (hB : Base) (h : K19.SidedWindow C) : C.Window := by
  intro Z₁ Z hZ ε hε bound θ hθ
  by_cases hM : ∃ x P m, Model C.c x P m
  · obtain ⟨x, P, m, M⟩ := hM
    obtain ⟨η, hη, H⟩ := h Z₁ Z hZ ε hε bound θ hθ
    refine ⟨η, hη, H.mono fun j hj => (measure_mono ?_).trans hj⟩
    rintro s ⟨hs, Λ, S', c, c', hn⟩
    exact ⟨hs, Λ, S', c, c', fun hf => hn (hf (Model.sided (S := C.scene j s) M c.fit c'.fit c'.data))⟩
  · refine ⟨1, one_pos, ?_⟩
    have hz : ∀ᵐ z ∂C.law.restrict (stableChartEvent C.x.primary C.c bound), ∀ᶠ j in atTop, z ∉ (fun _ : ℕ => (univ : Set (C.Ω × MosaicMarks))) j := by
      obtain ⟨mf, -⟩ := P865.Products.surface_measurable C.blocks.1
      have hS : MeasurableSet (stableChartEvent C.x.primary C.c bound) := measurableSet_setOfPred.2
        (P1819.ev_measurable fun j => measurableSet_setOfPred.1 (P1115.event_measurable C.x.primary C.c bound j (mf j)))
      refine (ae_restrict_iff' hS).2 ?_
      filter_upwards [model_ae C hB.1 hB.2.1] with z hz h1
      exact absurd (hz ((h1 : ∀ᶠ j in atTop, _).mono fun j hj => hj.2)) hM
    filter_upwards [(P2046.case_stable C bound).vanish (C := fun _ => univ) (fun _ => .univ) hz hθ] with j hj
    exact (measure_mono (subset_univ _)).trans hj
end case

/-- **`P2051.Gap8`.** -/
theorem Gap8_of : CriticalFK.P2051.Gap8 := K19.Gap8_of_sides fun hB _ _ h C => window_of_sided C hB (h C)

end CriticalFK.P2134
#print axioms CriticalFK.P2134.Gap8_of
