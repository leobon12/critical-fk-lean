import CriticalFK.P1348Setup
import CriticalFK.P1348Base

/-! P1348, 10: the pieces of the sample. From the fibres over the base record back to the law:
the reversal of the label, and the good events of the child cell and of the base side. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1348
open S10 P801 P1018 P1065 P1207 P1210 P1211 MoT.S05M2

theorem good_restrict {W D : Window} (hD : D ≤ W) (l : ℝ) (k : PlaneField) :
    Good D l (restrictField W k) ↔ Good D l k := by
  have h : restrictField D (restrictField W k) = restrictField D k := by
    refine Lib.N25_2Pin.fld_ext fun φ => ?_
    have h1 : tsupport φ ⊆ points D := φ.tsupport_subset
    rw [Lib.N4_7.restrictField_apply hD, Lib.N4_7.restrictField_apply le_top,
      Lib.N4_7.restrictField_apply le_top, Lib.N2_3.coe_asTest φ (h1.trans hD)]
  unfold Good
  rw [h]

section
variable {Ω : Type} {𝒞 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {Q : Measure Ω} {W : Window} {c : ℝ} {K g : Ω → PlaneField} {O : Ω → Window} {v : Ω → ℂ → ℝ}

/-- The good event in every bounded cell. -/
theorem Fib.child_good (F : Fib 𝒞 Q W c K g O v) : ∀ᵐ x ∂Q, ∀ i, Lead rationalPoint (O x) i →
    Bornology.IsBounded (points (cel (O x) i)) → Good (cel (O x) i) (lab (g x) i) (K x) := by
  have hm := F.mR.prodMk (F.mL.mono F.le le_rfl)
  filter_upwards [ae_of_ae_map hm.aemeasurable (cell_events F.dir F.couple), F.geo]
    with x h1 ⟨h2, _⟩ i hi hb
  have h3 := h1 i ((index_lyr h2 _ i).2 hi)
  simp only [cell_lyr h2] at h3
  exact (good_restrict ((cel_le _ _).trans h2) _ _).1 (h3 hb)

end

section Half
variable {a : ST3.Sphere} {ρ : Measure WallSample} {s : Side}

local instance : StandardBorelSpace S10.Wall := P206.wall_standardBorel
local instance : StandardBorelSpace AuxiliaryField := P206.auxiliary_standardBorel

/-- The height of the base side. -/
abbrev hgt (l : ℤ) (s : Side) : ℝ := sideHeight (integerHeight l) s

/-- The piece: level `l`, cell number `i`, which is bounded. -/
def Ev (a : ST3.Sphere) (H : Half ρ s) (l : ℤ) (i : ℕ) : Set WallSample :=
  baseEvent a H l ∩ {x | Lead rationalPoint (H.OC x) i ∧
    Bornology.IsBounded (points (cel (H.OC x) i))}

/-- The high label. -/
def Uv (H : Half ρ s) (l : ℤ) (i : ℕ) : Set WallSample :=
  {x | lab (H.gC x) i = hgt l s + 2 * heightGap}

variable (H : Half ρ s) (l : ℤ) (i : ℕ)

theorem mV : Measurable fun x => cel (H.OC x) i :=
  (measurable_cel i).comp (H.mOC.mono H.leC le_rfl)

theorem mLab : Measurable fun x => lab (H.gC x) i :=
  (measurable_lab i).comp (H.mgC.mono H.leC le_rfl)

theorem m_base : MeasurableSet (baseEvent a H l) :=
  (H.le.trans H.leC) _ (m_baseEvent H l)

theorem m_Ev : MeasurableSet (Ev a H l i) :=
  (m_base H l).inter (((H.mOC.mono H.leC le_rfl) (measurableSet_lead rationalPoint i)).inter
    (mV H i meas_bdd))

theorem m_Uv : MeasurableSet (Uv H l i) := mLab H i (measurableSet_singleton _)

/-- The good event is measurable along measurable data. -/
theorem m_good {X : Type} [MeasurableSpace X] {D : X → Window} {e : X → ℝ} {k : X → PlaneField}
    (hD : Measurable D) (he : Measurable e) (hk : Measurable k) :
    MeasurableSet {x | Good (D x) (e x) (k x)} := by
  have h := (hD.prodMk (he.prodMk hk)) (P1194.measurableLocal_cellEvent ⊤)
  convert h using 1
  ext x
  exact ⟨fun h => ⟨le_top, h⟩, fun h => h.2⟩

variable [IsProbabilityMeasure ρ] (hρ : RootLaw a ρ)
  (hp : ∀ᵐ x ∂ρ, ∀ W, Occurs x.2 W → pole ∉ W.loop.trace)
include hρ hp

/-- From nice fibres to the law, for null events. -/
theorem null_of_nice {N : Set WallSample} (hN : MeasurableSet N) (hNB : N ⊆ baseEvent a H l)
    (h : ∀ (Q : Measure WallSample) (W : S10.Wall), Nice a H l Q W →
      (∀ᵐ x ∂Q, ∀ q, P1348.Rdb (rationalPoint q) (H.K x)) → Q N = 0) : ρ N = 0 := by
  obtain ⟨κ, hκ⟩ := exists_fibres H.𝓑 ρ (H.le.trans H.leC) H.genB
  have hr : ∀ᵐ x ∂ρ, ∀ q, Rdb (rationalPoint q) (H.K x) := by
    have h1 : ∀ᵐ J ∂auxiliaryLaw, ∀ q : ℕ, ∀ h, IsRealLift J h → Rdb (rationalPoint q) h :=
      ae_all_iff.2 fun q => ae_rdb _
    rw [← hρ.field] at h1
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h1] with x hx q
    exact hx q _ (H.lift x)
  refine null_of_fibres hκ hN ?_
  filter_upwards [half_fibres hρ hp H l hκ, hκ.ae _ hr] with x h1 h2
  rcases h1 with h0 | ⟨W, hW⟩
  · exact measure_mono_null hNB h0
  · exact h _ W hW h2

theorem child_good : ∀ᵐ x ∂ρ, x ∈ Ev a H l i →
    Good (cel (H.OC x) i) (lab (H.gC x) i) (H.K x) := by
  have hN : MeasurableSet (Ev a H l i \ {x | Good (cel (H.OC x) i) (lab (H.gC x) i) (H.K x)}) :=
    (m_Ev H l i).diff (m_good (mV H i) (mLab H i) H.mK)
  have h0 := null_of_nice H l hρ hp hN (fun x hx => hx.1.1) fun Q W hW _ => by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hW.fib.child_good] with x h1 h2
    exact h2.2 (h1 i h2.1.2.1 h2.1.2.2)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x h1 h2
  by_contra h3
  exact h1 ⟨h2, h3⟩

theorem base_good (q : ℕ) : ∀ᵐ x ∂ρ, x ∈ baseEvent a H l →
    pt (rationalPoint q) ∈ (H.wall x).side s.opp →
    Good (sideWindow (P1183.mv (rationalPoint q) (H.wall x)) s) (hgt l s)
      (rd (rationalPoint q) (H.K x)) := by
  have hw : Measurable H.wall := H.mwall.mono (H.le.trans H.leC) le_rfl
  have hD : Measurable fun x => sideWindow (P1183.mv (rationalPoint q) (H.wall x)) s :=
    (P206.measurable_sideWindow s).comp ((P1063.measurable_mapWall _).comp hw)
  let N : Set WallSample := (baseEvent a H l ∩ {x | pt (rationalPoint q) ∈ (H.wall x).side s.opp}) \
    {x | Good (sideWindow (P1183.mv (rationalPoint q) (H.wall x)) s) (hgt l s)
      (rd (rationalPoint q) (H.K x))}
  have hN : MeasurableSet N := ((m_base H l).inter (hw (P209.measurableSet_side _ _))).diff
    (m_good hD measurable_const ((measurable_rd _).comp H.mK))
  have h0 := null_of_nice H l hρ hp hN (fun x hx => hx.1.1) fun Q W hW hr => by
    have := hW.prob
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    by_cases hq : pt (rationalPoint q) ∈ W.side s.opp
    · have hc : pt (rationalPoint q) ∉ closure (W.side s) := fun h => by
        have hS := P209.sides hW.valid s
        exact (hS.disj.closure_left hS.openB).le_bot ⟨h, hq⟩
      filter_upwards [read_good hW.valid hc H.mK hW.fib.base (hr.mono fun x h => h q), hW.wall]
        with x h1 h2 h3
      refine h3.2 ?_
      show Good (sideWindow (P1183.mv _ (H.wall x)) s) _ _
      rw [h2]; exact h1
    · filter_upwards [hW.wall] with x h2 h3
      exact hq (h2 ▸ h3.1.2)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x h1 h2 h3
  by_contra h4
  exact h1 ⟨⟨h2, h3⟩, h4⟩

/-- **The reversal of the label on one piece.** -/
theorem piece_law (hF : S43.U6_1a)
    (hf : ∀ U : Window, IsDirichletDomain U → ∀ c : ℝ, P1247.LabelFlip U c) :
    (ρ.restrict (Ev a H l i ∩ Uv H l i)).map
        (fun x => (low (H.K x) (cel (H.OC x) i), cel (H.OC x) i)) =
      (ρ.restrict (Ev a H l i \ Uv H l i)).map (fun x => (H.K x, cel (H.OC x) i)) := by
  have hO : Measurable H.OC := H.mOC.mono H.leC le_rfl
  have m1 : Measurable fun x => low (H.K x) (cel (H.OC x) i) := measurable_low H.mK (mV H i)
  have m2 := m1.prodMk (mV H i)
  have m3 := H.mK.prodMk (mV H i)
  have hle := H.le.trans H.leC
  obtain ⟨κ, hκ⟩ := exists_fibres H.𝓑 ρ hle H.genB
  refine Measure.ext_prod fun {T S} hT hS => ?_
  rw [Measure.map_apply m2 (hT.prod hS), Measure.map_apply m3 (hT.prod hS),
    Measure.restrict_apply (m2 (hT.prod hS)), Measure.restrict_apply (m3 (hT.prod hS))]
  refine mass_of_fibres hκ hle H.genB ((m2 (hT.prod hS)).inter ((m_Ev H l i).inter (m_Uv H l i)))
    ((m3 (hT.prod hS)).inter ((m_Ev H l i).diff (m_Uv H l i))) ?_
  filter_upwards [half_fibres hρ hp H l hκ] with x h1
  rcases h1 with h0 | ⟨W, hW⟩
  · rw [measure_mono_null (fun y hy => hy.2.1.1) h0, measure_mono_null (fun y hy => hy.2.1.1) h0]
  obtain ⟨m, hm⟩ := hW.chars
  let S' : Set Window := {O | cel O i ∈ S ∧ Bornology.IsBounded (points (cel O i))}
  have hS' : MeasurableSet S' := (measurable_cel i hS).inter (measurable_cel i meas_bdd)
  have key := hW.fib.flip_law hF (hf _ hW.fib.dir _) m hm hS' i
    (P202.sideWindow_nonempty hW.valid s) hT
  have hgap := P201.gap_pos
  refine Eq.trans (measure_congr ?_) (key.trans (measure_congr ?_))
  · filter_upwards [hW.full] with y hy
    refine propext ⟨fun h => ⟨⟨⟨h.1.2, h.2.1.2.2⟩, h.2.1.2.1, h.2.2⟩, h.1.1⟩,
      fun h => ⟨⟨h.2, h.1.1.1⟩, ⟨hy, h.1.2.1, h.1.1.2⟩, h.1.2.2⟩⟩
  · filter_upwards [hW.full, hW.fib.geo] with y hy ⟨g1, _, _, g4, g5⟩
    refine propext ⟨fun h => ⟨⟨h.2, h.1.1.1⟩, ⟨hy, h.1.2.1, h.1.1.2⟩, fun hu => ?_⟩,
      fun h => ⟨⟨⟨h.1.2, h.2.1.2.2⟩, h.2.1.2.1, ?_⟩, h.1.1⟩⟩
    · have e1 : lab (H.gC y) i = hgt l s - 2 * heightGap := h.1.2.2
      have e2 : lab (H.gC y) i = hgt l s + 2 * heightGap := hu
      linarith
    · obtain ⟨e, he, hv⟩ := g5 i h.2.1.2.1
      have e1 := lab_eq g1 g4 h.2.1.2.1 hv
      rcases he with he | he
      · exact e1.trans he
      · exact (h.2.2 (e1.trans he)).elim

end Half
end CriticalFK.P1348
