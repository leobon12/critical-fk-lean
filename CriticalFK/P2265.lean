import CriticalFK.P2265Main
import CriticalFK.P2181Plan

/-! P2265: **`P2181.Gap5`: different branches out of a slice have different limits.** For two common slots the numbers in the passage (or remaining cell) differ by ± the numbers in the slice plus an offset; the offset is 0, or the offset and the
distance in the slice are both of the order of the scale (`P2265Main.Sep`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2265
open I01 S08 P965 P1548 P2153 P2254
open P598 (nodeAt sourceOf)

/-- Almost every sample and choice of marks is generic. -/
theorem gens (hT : S48.TreeExists) (hF : S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} (hp : Extraction p) (hm : HasMosaicLimits p) :
    ∀ᵐ ω ∂p.law, ∀ᵐ u ∂mosaicMarkLaw, ∀ h, eventuallyAdmissible p ω h u → Gen p ω h u := by
  have : SFinite mosaicMarkLaw := P599.marks_sfinite
  exact Measure.ae_ae_of_ae_prod (p := fun z => ∀ h, eventuallyAdmissible p z.1 h z.2 → Gen p z.1 h z.2) (ae_all_iff.2 fun h => gen_ae hT hF hp hm h)

/-- A caller which is fresh again and again is fresh in the limit. -/
theorem fresh_whole {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} (S : P1860.Fit y ω) {A a : S12.Address} (hA : P1995.TreeName (surfaceInput y ω) A a)
    (h : ¬ P2181.Whole (surfaceInput y ω) (.rest a .start)) :
    ∀ᶠ j in atTop, ¬ ((mosaicCaller (y.primary.finite j ω) A).map fun c : FanCaller (ST1.representative (y.primary.finite j ω).2.1.1.1) => c.fresh).getD false = true := by
  have T := S.sam.typ
  filter_upwards [P964.fresh_fin T.conv (T.keyed a), P2136.follows_of S A a hA] with j h1 h2 h3
  rw [h2] at h3
  have h4 := (iff_of_eq (congrArg (fun o : Option Bool => o.getD false = true) h1)).1 h3
  rw [Option.getD_some, decide_eq_true_iff] at h4
  exact h ⟨_, (P2066.facts_of S).node_at a, h4⟩

/-- **`P2181.Gap5`.** -/
theorem Gap5_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P2181.Gap5 := by
  intro Ω _ _ y hy q _ K W _ _
  have hp : IsMarkedPrimaryExtraction y.primary := P591.marked_of_surface .free y hy
  refine ⟨{ω | P1860.Fit y ω ∧ I01.SliceBalance y.primary ω ∧ ∀ᵐ u ∂mosaicMarkLaw, ∀ h, eventuallyAdmissible y.primary ω h u → Gen y.primary ω h u}, univ, ?_,
    .of_forall fun _ => trivial, fun ω ⟨fit, bal, hω⟩ r _ er => ?_⟩
  · filter_upwards [P1860.fit_ae hT hF hy, P872.mesh_of_marked hp, gens hT hF (.inl hp.1) hp.2] with ω h1 h2 h3 using ⟨h1.1, h2.2.2.2.2, h3⟩
  filter_upwards [hω] with u E e J π ok p i P s j Q s1 t1 hi k hk l hl hm hw σ o φ hc
  have E := E _ (P2176.ok_admitted ok)
  obtain ⟨r1, a1, c1⟩ := P2181.chunk_cuts (P2176.spot_reads ok s1) hi
  refine lone_moves E a1 c1 bal hk ?_ hl hc
  have rd := P2176.spot_reads ok t1
  cases Q with
  | sweep a e f => obtain ⟨A, t, t', h1, -⟩ := rd; exact .inl ⟨A, t, t', h1⟩
  | rest a e =>
    obtain ⟨A, t, h1, h2, h3⟩ := rd
    refine .inr ⟨A, t, h1, ?_⟩
    rintro rfl
    have he : e = .start := by cases e <;> first | rfl | exact h3.elim
    subst he
    dsimp only at h2 hw
    rw [← er] at h2 hw
    exact fresh_whole fit h2 hw
  | _ => exact hm.elim

end CriticalFK.P2265
#print axioms CriticalFK.P2265.Gap5_of
