import CriticalFK.P2047Rule
import CriticalFK.P2047Hint
import CriticalFK.P2046Late
import CriticalFK.P2142Places
import CriticalFK.P2142Geom

/-! P2047: the assembly: `P1856.Gap3` from the pieces of `P2047Goals`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2047
open I01 P1856
open P2046 (Holds)

/-- What the rule must do at one size. -/
def Ok (h : Hint) (S : Scene) : Prop := (S.real.sample.2.2.2 = false ∧ ∃ x P m, P2134.Model S.code x P m) ∧
  (∀ a ∈ h.2.2, ∀ r ∈ a.2.2, ∃ m, CutBy S a.1.1 r.2.1 m) ∧ ∀ q ∈ ruleOf h S.data, Holds S q

theorem ok_measurable (C : Case) (j : ℕ) (h : Hint) : MeasurableSet {s | Ok h (C.scene j s)} := by
  obtain ⟨mf, -⟩ := P865.Products.surface_measurable C.blocks.1
  have m : Measurable fun s => (C.scene j s).data := measurable_fst.comp (P2046.raw_measurable C j)
  have hd (A : Set Data) : MeasurableSet {s | (C.scene j s).data ∈ A} := m (MeasurableSet.of_discrete (s := A))
  refine MeasurableSet.inter (MeasurableSet.inter ?_ (MeasurableSet.const (∃ x P m, P2134.Model C.c x P m))) (MeasurableSet.inter ?_ ?_)
  · exact ((mf j).comp measurable_fst) P1734.flag_measurable
  · exact hd {d | ∀ a ∈ h.2.2, ∀ r ∈ a.2.2, ∃ m, ∃ (D : S13.TaggedDisk) (r' : ℕ), (P2138.rawDisks d.2)[r.2.1]? = some (D,(true,r',m)) ∧
      P2138.placeIn (P2138.kindsOf d.1) 1 r' = some a.1.1}
  · have h1 : {s | ∀ q ∈ ruleOf h (C.scene j s).data, Holds (C.scene j s) q} =
        ⋂ q : Entry, {s | (C.scene j s).data ∈ {d | q ∈ ruleOf h d}}ᶜ ∪ {s | Holds (C.scene j s) q} := by
      ext s
      simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, ← imp_iff_not_or]
    change MeasurableSet {s | ∀ q ∈ ruleOf h (C.scene j s).data, Holds (C.scene j s) q}
    rw [h1]
    exact .iInter fun q => .union (hd _).compl (P2046.holds_measurable C j q)

/-- Two halves of a triangle are near each other. -/
theorem halves_ae (hB : Base) (C : Case) : ∀ᵐ s ∂allChartMeasure C.x.primary C.c, ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop,
    ∀ t, ∀ p ∈ (C.scene j s).tile (S03.seam (C.scene j s).map t), ∃ p' ∈ (C.scene j s).tile t, dist p p' ≤ δ := by
  filter_upwards [P2142.setting_ae hB C] with s ⟨N, F⟩ δ hδ
  obtain ⟨η, hη, hcont⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous (P2142.chart C s).continuous) δ hδ
  have hflags := (P1471.shift_ev (Q := fun j => ∀ t q q', dist (C.x.primary.placement s.1 j (ST1.flagInclusion _ t q))
    (C.x.primary.placement s.1 j (ST1.flagInclusion _ t q')) < η / 3) N).1 (F.fine.flags (η / 3) (by positivity))
  filter_upwards [hflags] with j a3 t
  rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
  refine ⟨_, ⟨_, ⟨p, rfl⟩, rfl⟩, ?_⟩
  have g1 : dist (C.x.primary.placement s.1 j (ST1.flagInclusion _ (S03.seam (C.scene j s).map t) p)) (C.x.primary.placement s.1 j (ST1.flagInclusion _ t p)) < 3 * (η / 3) :=
    P2142.tri_near (ST1.representative (C.scene j s).real.sample.2.1.1.1) (f := C.x.primary.placement s.1 j) a3 (P70.triangleOf_seam _ t)
  exact (hcont (lt_of_lt_of_eq g1 (by ring))).le

theorem sight_type (C : Case) (s : C.Ω × MosaicMarks) (j : ℕ) : (seen C s).1 = (C.scene j s).data.1 := rfl

/-- For almost every sample with a fitting hint the rule is right for large sizes. -/
theorem ok_ae (hT : Twins) (hH : Held) (hF : Filled) (hM : Matched) (hS : Sweeps) (hB : Base) (C : Case) (n : ℕ) (h : Hint) :
    ∀ᵐ s ∂allChartMeasure C.x.primary C.c, Fits n h (seen C s) → ∀ᶠ j in atTop, Ok h (C.scene j s) := by
  filter_upwards [P2046.fit_ae C, P2046.bit_ae hB C, hS hB C, halves_ae hB C, P2046.charts_ae C (P2134.model_ae C hB.1 hB.2.1)] with s a1 a2 a3 a4 a5 H
  have hmod := a5 (a1.mono fun j hj => hj.2)
  have k1 := (Filter.eventually_all_finite h.2.2.finite_toSet).2 (sound hM hF a1 a3 H)
  have k2 : ∀ᶠ j in atTop, ∀ a ∈ h.2.2, ∀ B ∈ a.2.balls, ∀ t, ∀ p ∈ (C.scene j s).tile (S03.seam (C.scene j s).map t), ∃ p' ∈ (C.scene j s).tile t,
      dist p p' ≤ (B.2.2 : ℝ) / 2 := by
    refine (Filter.eventually_all_finite h.2.2.finite_toSet).2 fun a ha => (Filter.eventually_all_finite a.2.balls.finite_toSet).2 fun B hB => ?_
    have h0 : (0:ℝ) < B.2.2 := by exact_mod_cast ((H.good a ha).2 B hB).1
    exact a4 _ (half_pos h0)
  have k3 : ∀ᶠ j in atTop, ∀ a ∈ h.2.2, ∀ r ∈ a.2.2, ∃ m, CutBy (C.scene j s) a.1.1 r.2.1 m := by
    refine (Filter.eventually_all_finite h.2.2.finite_toSet).2 fun a ha => ?_
    obtain ⟨⟨k, t⟩, B, _ | ⟨⟨u₀, u₁⟩, e, B'⟩⟩ := a
    · exact .of_forall fun j r hr => by simp at hr
    · obtain ⟨hl, r, hr, -, -, -, ⟨v₁, -, g4⟩, -⟩ := (H.good _ ha).1
      have hk1 : kindAt (seen C s).1 k 1 := kind_of_place hr
      obtain ⟨a, m, J⟩ := (a3 k hk1).2.2 e r hl hr _ g4
      filter_upwards [J.cut] with j hj r' hr'
      obtain rfl := Option.some.inj hr'
      exact ⟨_, hj⟩
  filter_upwards [a1, k1, k2, k3] with j b1 b2 b3 b4
  exact ⟨⟨a2 j, hmod⟩, b4, rule_right hT hH ⟨b1, hmod⟩ (fun a ha B hB => ((H.good a ha).2 B hB).1) b2 b3⟩

/-- **From samples to charts** (the proof is the one of `P2046.secure_of`). -/
theorem secure_of (hP : Placed) (hT : Twins) (hH : Held) (C : Case) (n bnd : ℕ) (h : Hint) {A : Set MarkedReading} (hA : MeasurableSet A)
    (hV : ∀ᵐ s ∂allChartMeasure C.x.primary C.c, markedReading C.x C.T s ∈ A ↔ Fits n h (seen C s))
    (ho : ∀ᵐ s ∂allChartMeasure C.x.primary C.c, Fits n h (seen C s) → ∀ᶠ j in atTop, Ok h (C.scene j s)) (Z : Set ℂ) :
    C.Secure bnd {s | Fits n h (seen C s)} fun j => {s | ¬ (C.scene j s).Located (1 / (n + 1)) Z
      (fun i n => ∀ e < bound h, ¬ InDisk e (C.scene j s) i n ∧ ¬ OnRing e (C.scene j s) i n) (ruleOf h (C.scene j s).data)} := by
  intro ε hε
  have hS := P2046.case_stable C bnd
  have hV' := (ae_allCharts C.x.primary C.c _).1 hV bnd
  have ho' := (ae_allCharts C.x.primary C.c _).1 ho bnd
  rcases {s | Fits n h (seen C s)}.eq_empty_or_nonempty with h0 | ⟨s₀, hs₀⟩
  · rw [h0]; exact ⟨∅, univ, .empty, isOpen_univ, by simp, by simp⟩
  refine ⟨A, univ, hA, isOpen_univ, ?_, ?_⟩
  · refine le_of_eq_of_le (measure_eq_zero_iff_ae_notMem.2 ?_) zero_le
    filter_upwards [hV'] with s hs h1
    exact h1.2 ⟨hs.2 h1.1, trivial⟩
  · have h2 := hS.vanish (C := fun j => {s | markedReading C.x C.T s ∈ A} ∩ {s | Ok h (C.scene j s)}ᶜ)
      (fun j => (hS.read.nullMeasurableSet_preimage hA).inter (ok_measurable C j h).compl.nullMeasurableSet)
      (by
        filter_upwards [hV', ho'] with s h1 h2
        by_cases hs : Fits n h (seen C s)
        · filter_upwards [h2 hs] with j hj h3 using h3.2 hj
        · exact .of_forall fun j h3 => hs (h1.1 h3.1)) hε
    filter_upwards [h2] with j hj
    refine le_trans ?_ hj
    have hE : MeasurableSet (finiteChartEvent C.x.primary C.c bnd j) := by
      obtain ⟨mf, -⟩ := P865.Products.surface_measurable C.blocks.1
      exact P1115.event_measurable C.x.primary C.c bnd j (mf j)
    rw [Measure.restrict_apply' hE, Measure.restrict_apply' hE]
    refine measure_mono fun s hs => ⟨⟨hs.1.1.1, fun hok => hs.1.2 ?_⟩, hs.2⟩
    obtain ⟨⟨o1, o2⟩, o3, o4⟩ := hok
    have hG : Good (C.scene j s) := ⟨⟨⟨C.sep, o1⟩, hs.2.2⟩, o2⟩
    exact located hP hT hH hG (v := seen C s₀) rfl hs₀ o3 o4 Z

/-- **`P1856.Gap3` from the pieces.** -/
theorem Gap3_plan (hP : Placed) (hH : Held) (hT : Twins) (hF : Filled) (hR : Readable) (hM : Matched) (hS : Sweeps) (hRi : Rings) :
    CriticalFK.P1856.Gap3 := by
  intro hB
  have mv : Measurable view := measurable_fst.prodMk (measurable_snd.fst.prodMk (measurable_pi_iff.2 fun _ => (measurable_pi_apply _).comp measurable_snd.snd))
  refine ⟨fun h => bound (hintOf h), fun n h => {σ | Fits n (hintOf h) (view σ.1)}, fun _ h r => ruleOf (hintOf h) r.1, fun n h => ?_, fun n h => ?_,
    fun r hr n h σ u => hR.2.1 r hr n _ σ, fun C Z _ => ⟨?_, fun n h b => ?_⟩⟩
  · exact (mv.comp measurable_fst) (hR.1 n _)
  · exact (Measurable.of_discrete (f := ruleOf (hintOf h))).comp measurable_fst
  · filter_upwards [hS hB C, hRi hB C] with s a1 a2 _ n
    obtain ⟨h, hh⟩ := hint_exists hM a1 a2 n
    exact ⟨Encodable.encode h, by unfold hintOf; rw [Encodable.encodek]; exact hh⟩
  · obtain ⟨R, mR, hRe⟩ := hR.2.2 hB C
    refine (secure_of hP hT hH C n b (hintOf h) (A := R ⁻¹' {v | Fits n (hintOf h) v}) (mR (hR.1 n _)) ?_ (ok_ae hT hH hF hM hS hB C n _) Z).mono
      (fun s hs => hs.2) fun j => subset_rfl
    filter_upwards [hRe] with s hs
    change Fits n _ (R _) ↔ _
    rw [hs]

end CriticalFK.P2047
#print axioms CriticalFK.P2047.Gap3_plan
