import CriticalFK.P2244Ring
import CriticalFK.P2052Plan

/-! P2244: `P2052.Gap1`: **two scenes with the same data order the pieces alike.** If a code has a stable chart at a typical sample, it has a good realization (`firm_ae`), and then the entries `Older` and `Joined`
of all its tables are read from the text (`Firm.link`). Otherwise its charts have small mass at large sizes. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2244
open I01 I01.Wiring S03 P1856 P2051 P865

variable {c : FiniteChartCode} {x x₀ : PalmSample} {P P₀ : ℝ} {m m₀ : MosaicMarks}

theorem Firm.good (M : Firm c x₀ P₀ m₀) : Good x₀ P₀ (P865.reqs c) m₀ := ⟨adm_of M.real.1, M.sit, M.tight, M.distinct, M.real.1.1.2.2⟩

/-- The entries `Older` and `Joined` of the tables of a code with a good realization. -/
theorem Firm.link (M : Firm c x₀ P₀ m₀) (hx : c.Realized x P m) (i j : ℕ) :
    (linkAt c x P m i j).2.1 = (linkAt c x₀ P₀ m₀ i j).2.1 ∧ (linkAt c x P m i j).2.2.1 = (linkAt c x₀ P₀ m₀ i j).2.2.1 := by
  have get : ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks) (k : ℕ), (finiteMosaicPieces x P c.key.requests m)[k]? =
      ((P865.reqs c)[k]?).map (readMosaicPiece x P (P865.reqs c) m k) := fun x P m k => P865.pieces_get x P c.key.requests m k
  unfold linkAt
  rw [get, get, get, get]
  cases hi : (P865.reqs c)[i]? with
  | none => exact ⟨rfl, rfl⟩
  | some r =>
    cases hj : (P865.reqs c)[j]? with
    | none => exact ⟨rfl, rfl⟩
    | some s =>
      have G := M.good
      have A := adm_of hx.1
      have hm := hx.1.1.2.2
      exact ⟨decide_eq_decide.2 (G.older_all A hm hi hj), decide_eq_decide.2 ((G.joined_iff A hm hi hj).trans (G.joined_iff G.adm G.marks hi hj).symm)⟩

/-- **Scenes with the same data have their pieces in the same order**, if the code of one of them has a good realization. -/
theorem Firm.linked {S S' : Scene} (M : Firm S.code x₀ P₀ m₀) (hF : S.Fit) (hF' : S'.Fit) (hd : S'.data = S.data) : P2052.Linked S S' := by
  have hq : localNumber ⟨S'.code, S'.block⟩ = localNumber ⟨S.code, S.block⟩ := congrArg Prod.fst hd
  have ht : tables ⟨S'.code, S'.block⟩ = tables ⟨S.code, S.block⟩ := congrArg Prod.fst (sameLocal_of_number hq).1
  have h1 : K16.tableAt ⟨S'.code, S'.block⟩ S'.real.sample S'.real.scale S'.real.marks ∈ tables ⟨S'.code, S'.block⟩ := ⟨_, _, _, hF'.2, rfl⟩
  rw [ht] at h1
  obtain ⟨x, P, m, hx, hM⟩ := h1
  intro k l p r p' r' hp hr hp' hr'
  obtain ⟨i, hi, hpi⟩ := Option.bind_eq_some_iff.1 hp
  obtain ⟨j, hj, hrj⟩ := Option.bind_eq_some_iff.1 hr
  obtain ⟨i', hi', hpi'⟩ := Option.bind_eq_some_iff.1 hp'
  obtain ⟨j', hj', hrj'⟩ := Option.bind_eq_some_iff.1 hr'
  have h2 := congrArg (fun T => (T[k]?).bind (·[l]?)) hM
  simp only [K16.tableAt, List.getElem?_map, hi, hi', hj, hj', Option.map_some, Option.bind_some, Option.some.injEq] at h2
  obtain ⟨a1, a2⟩ := M.link hx i j
  obtain ⟨b1, b2⟩ := M.link hF.2 i j
  have c1 := (congrArg (·.2.1) h2).trans (a1.trans b1.symm)
  have c2 := (congrArg (·.2.2.1) h2).trans (a2.trans b2.symm)
  simp only [linkAt, hpi, hpi', hrj, hrj'] at c1 c2
  exact ⟨(decide_eq_decide.1 c1).symm, (decide_eq_decide.1 c2).symm⟩

/-- **`P2052.Gap1`.** -/
theorem Gap1_of : CriticalFK.P2052.Gap1 := by
  intro hB C Z _ bound θ hθ
  by_cases hM : ∃ x P m, Firm C.c x P m
  · obtain ⟨x, P, m, M⟩ := hM
    refine ⟨1, one_pos, .of_forall fun j => ?_⟩
    refine (measure_mono (t := ∅) ?_).trans (by simp)
    rintro s ⟨hs, Λ, S', c, c', hn⟩
    exact hn (Firm.linked (S := C.scene j s) M c.fit c'.fit c'.data)
  · refine ⟨1, one_pos, ?_⟩
    have hz : ∀ᵐ z ∂C.law.restrict (stableChartEvent C.x.primary C.c bound), ∀ᶠ j in atTop, z ∉ (fun _ : ℕ => (univ : Set (C.Ω × MosaicMarks))) j := by
      obtain ⟨mf, -⟩ := P865.Products.surface_measurable C.blocks.1
      have hS : MeasurableSet (stableChartEvent C.x.primary C.c bound) := measurableSet_setOfPred.2
        (P1819.ev_measurable fun j => measurableSet_setOfPred.1 (P1115.event_measurable C.x.primary C.c bound j (mf j)))
      refine (ae_restrict_iff' hS).2 ?_
      filter_upwards [firm_ae C hB.1 hB.2.1] with z hz h1
      exact absurd (hz ((h1 : ∀ᶠ j in atTop, _).mono fun j hj => hj.2)) hM
    filter_upwards [(P2046.case_stable C bound).vanish (C := fun _ => univ) (fun _ => .univ) hz hθ] with j hj
    exact (measure_mono (subset_univ _)).trans hj

end CriticalFK.P2244
#print axioms CriticalFK.P2244.Gap1_of
