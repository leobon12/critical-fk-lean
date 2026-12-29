import CriticalFK.P2266Side
import CriticalFK.P2181Plan

/-! P2266: **`P2181.Gap6`: slices against whole rims.** A remaining cell of a fresh caller of which nothing was explored reads its rim in one list. The slice runs with or against this rim (`blue_facts`, `red_facts`, `inner_facts`), or meets it in one long interval between places which are readings
without ring cuts (`outer_facts`), or not at all. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2266
open I01 S08 P965 P1548 P2153 P2254
open P598 (nodeAt sourceOf)

/-- One sample and one choice of marks: any slice, any fresh caller. -/
theorem whole_facts {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {A : S12.Address} {h i j0 : ℕ} {G : ℕ → List (ℕ × ℕ)} (W : Goal p ω h m A j0 G) {r : MosaicRequest}
    (hi : (mosaicRequests h)[i]? = some r) (hc : P1681.Cuts r) {k : ℕ} (hk : k < 2) :
    Facts p.scale (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) G (Turn p.scale (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) G) := by
  rcases hc with ⟨a, b, rfl⟩ | ⟨n, ε, a, b, rfl⟩ <;> interval_cases k
  · exact blue_facts W hi
  · exact red_facts W hi
  · exact outer_facts W hi
  · exact inner_facts W hi

/-- What is used of one sample and one choice of marks. -/
structure Good {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) : Prop where
  gen : Gen p ω h m
  ring : P1681.Site p ω h m

theorem good_ae (hT : S48.TreeExists) (hF : S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} (hp : Extraction p) (hm : HasMosaicLimits p) (h : ℕ) :
    ∀ᵐ z ∂p.law.prod mosaicMarkLaw, eventuallyAdmissible p z.1 h z.2 → Good p z.1 h z.2 := by
  have X : P964.Ext p := by
    rcases hp with hp | ⟨n, hp⟩
    · exact P964.ext_raw hT hF ⟨hp, hm⟩
    · exact P964.ext_exact hT hF hp
  have := X.prob
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := P599.marks_sfinite
  have hb : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, I01.SliceBalance p z.1 := Measure.quasiMeasurePreserving_fst.ae (X.mesh.mono fun ω h => h.2.2.2.2)
  filter_upwards [gen_ae hT hF hp hm h, hb, P1681.generic_ae p X.finite h] with z h1 h2 h3 ha
  exact ⟨h1 ha, (h1 ha).site.ready, h2, ha, (h1 ha).tame, h3⟩

/-- Almost every sample and choice of marks is good. -/
theorem goods (hT : S48.TreeExists) (hF : S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} (hp : Extraction p) (hm : HasMosaicLimits p) :
    ∀ᵐ ω ∂p.law, ∀ᵐ u ∂mosaicMarkLaw, ∀ h, eventuallyAdmissible p ω h u → Good p ω h u := by
  have : SFinite mosaicMarkLaw := P599.marks_sfinite
  exact Measure.ae_ae_of_ae_prod (p := fun z => ∀ h, eventuallyAdmissible p z.1 h z.2 → Good p z.1 h z.2) (ae_all_iff.2 fun h => good_ae hT hF hp hm h)

/-- A caller whose source in the limit is not the slot 0 is fresh. -/
theorem whole_fresh {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} (S : P1860.Fit y ω) {A a : S12.Address} (hA : P1995.TreeName (surfaceInput y ω) A a)
    (h : P2181.Whole (surfaceInput y ω) (.rest a .start)) : ∀ᶠ j in atTop, ∀ c, mosaicCaller (y.primary.finite j ω) A = some c → c.fresh = true := by
  have T := S.sam.typ
  obtain ⟨nd, h5, h6⟩ := h
  cases ((P2066.facts_of S).node_at a).symm.trans h5
  filter_upwards [P964.fresh_fin T.conv (T.keyed a), P2136.follows_of S A a hA] with j h1 h2 c h3
  rw [← h2, h3] at h1
  have h4 := Option.some.inj h1
  exact h4.trans (decide_eq_true h6)

/-- **`P2181.Gap6`.** -/
theorem Gap6_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P2181.Gap6 := by
  intro Ω _ _ y hy q _ K W _ _
  have hp : IsMarkedPrimaryExtraction y.primary := P591.marked_of_surface .free y hy
  refine ⟨{ω | P1860.Fit y ω ∧ ∀ᵐ u ∂mosaicMarkLaw, ∀ h, eventuallyAdmissible y.primary ω h u → Good y.primary ω h u}, univ, ?_,
    .of_forall fun _ => trivial, fun ω ⟨fit, hω⟩ r _ er => ?_⟩
  · filter_upwards [P1860.fit_ae hT hF hy, goods hT hF (.inl hp.1) hp.2] with ω h1 h2 using ⟨h1.1, h2⟩
  filter_upwards [hω] with u E e J π ok p i P s j Q s1 t1 hi k hk l hl hw
  have E := E _ (P2176.ok_admitted ok)
  obtain ⟨r1, a1, c1⟩ := P2181.chunk_cuts (P2176.spot_reads ok s1) hi
  have rd := P2176.spot_reads ok t1
  cases Q with
  | rest a e' =>
    cases e' with
    | start =>
      obtain ⟨A, t, h1, h2, h3⟩ := rd
      obtain rfl : t = .start := by cases t <;> first | rfl | exact h3.elim
      dsimp only at h2 hw
      rw [← er] at h2 hw
      have fr := whole_fresh fit h2 hw
      have ev : ∀ᶠ n in atTop, ∀ k', chartInterface (y.primary.finite n ω) (y.primary.scale n) (Block.h ⟨ω, r, u, e, J, π⟩) u (j, false, k') = ([(P1648.rimB (y.primary.finite n ω) A).zipIdx][k']?).getD [] := by
        filter_upwards [fr, P1647.trace_pos E.gen.env (P1514.named_of_occurs (P1514.occurs_of h1 term_cen))] with n h4 ⟨c, h5, _⟩ k'
        have h5 : mosaicCaller (y.primary.finite n ω) A = some c := h5
        rw [P1345.read_terminal h1 k' (P874.requestState_zero h5), ite_eq_left ⟨rfl, by rw [h5]; exact h4 c h5⟩, P1648.rimB_eq h5]
        rfl
      interval_cases l
      · have := whole_facts ⟨E.gen, E.ring, h1, fr, ev.mono fun n hn => hn 0⟩ a1 c1 hk
        have eR : P2181.Round y ⟨ω, r, u, e, J, π⟩ i j k 0 = Turn y.primary.scale (fun n => chartInterface (y.primary.finite n ω) (y.primary.scale n) (Block.h ⟨ω, r, u, e, J, π⟩) u (i, true, k))
            (fun n => chartInterface (y.primary.finite n ω) (y.primary.scale n) (Block.h ⟨ω, r, u, e, J, π⟩) u (j, false, 0)) := funext fun φ => propext ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
        rw [eR]
        exact this
      · refine off_facts E.gen.site.ready.base.scale (P2181.slice_full E.gen.env E.ring.slice a1 c1 hk).1 ?_ fun φ h => absurd h.1 one_ne_zero
        filter_upwards [ev] with n hn d c ⟨v, _, h6⟩
        have h6 : (v, c) ∈ chartInterface (y.primary.finite n ω) (y.primary.scale n) (Block.h ⟨ω, r, u, e, J, π⟩) u (j, false, 1) := h6
        rw [hn 1] at h6
        cases h6
    | _ => exact hw.elim
  | _ => exact hw.elim

end CriticalFK.P2266
#print axioms CriticalFK.P2266.Gap6_of
