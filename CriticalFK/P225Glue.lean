import CriticalFK.P225Obs
import CriticalFK.P225Det
import IGBlueprint.Lib.N11_1FinCur
import IGBlueprint.Lib.N56_3Fin
import IGBlueprint.Lib.N77_3FinPull

/-!
# P225: the reader of a region

`glue`: a measurable choice of the first of countably many measurable pieces. `exists_region_reader`: the path of a good sample up to the
exit of a region is a measurable function of the word and the field in the region. `cutRange`, `through_cutRange`: the bounded parts of
the protected range and the limit of the exits.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric

namespace CriticalFK.P225

open IGBlueprint IGBlueprint.Lib S11
open IGBlueprint.Lib.N72_8Fin.Tsn (StS)

theorem glue {ι X Z : Type*} [Countable ι] [MeasurableSpace X] [MeasurableSpace Z] {A : ι → Set X} (hA : ∀ i, MeasurableSet (A i))
    {f : ι → X → Z} (hf : ∀ i, Measurable (f i)) {d : X → Z} (hd : Measurable d) :
    ∃ g : X → Z, Measurable g ∧ ∀ x, (∃ i, x ∈ A i ∧ g x = f i x) ∨ ((∀ i, x ∉ A i) ∧ g x = d x) := by
  classical
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨d, hd, fun x => Or.inr ⟨fun i => h.elim i, rfl⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  let N : Set X := ⋂ n, (A (e n))ᶜ
  have hN : MeasurableSet N := MeasurableSet.iInter fun n => (hA _).compl
  let q : ℕ → X → Prop := fun n x => x ∈ A (e n) ∪ N
  have hex : ∀ x, ∃ n, q n x := fun x => by
    by_cases hx : ∃ n, x ∈ A (e n)
    · obtain ⟨n, hn⟩ := hx; exact ⟨n, Or.inl hn⟩
    · push Not at hx; exact ⟨0, Or.inr (mem_iInter.2 hx)⟩
  let F : ℕ → X → Z := fun n => N.piecewise d (f (e n))
  refine ⟨fun x => F (Nat.find (hex x)) x, Measurable.find (p := q) (fun n => Measurable.piecewise hN hd (hf _)) (fun n => (hA _).union hN) hex, fun x => ?_⟩
  by_cases hx : x ∈ N
  · right
    refine ⟨fun i hi => ?_, piecewise_eq_of_mem _ _ _ hx⟩
    obtain ⟨n, rfl⟩ := he i
    exact mem_iInter.1 hx n hi
  · left
    refine ⟨e (Nat.find (hex x)), (Nat.find_spec (hex x)).resolve_right hx, piecewise_eq_of_notMem _ _ _ hx⟩

/-- **The reader of a region.** -/
theorem exists_region_reader {E : Set StS} (hE : GoSet4 E) (hreg : ∀ w X g, (w, (X, g)) ∈ E → N42_1Fin.Reg w X ∧ 0 < X.life)
    {S : Set (WCode × HField)} (hS : MeasurableSet S) (hgood : ∀ b h, (b, h) ∈ S → GoodSample E b h) {O : Set ℂ} (hO : IsOpen O) (h0 : (0 : ℂ) ∈ O) :
    ∃ γ : WCode × Fld (win (Wr O)) → Curve, Measurable γ ∧ ∀ b h, (b, h) ∈ S →
      γ (b, restrictField (win (Wr O)) h) = (smp b h).path.through (pt '' O)ᶜ := by
  have : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have : StandardBorelSpace S := hS.standardBorel
  have hle : win (Wr O) ≤ hWin := fun z hz => (Wr_sub ((win_eq (Wr_open hO)).subset hz)).1
  have hA : IsClosed (pt '' O)ᶜ := (OnePoint.isOpenEmbedding_coe.isOpenMap _ hO).isClosed_compl
  have m1 : Measurable fun x : S => (x.1.1, restrictField (win (Wr O)) x.1.2) :=
    (measurable_fst.comp measurable_subtype_coe).prodMk ((N2_3R.measurable_restrictField hle).comp (measurable_snd.comp measurable_subtype_coe))
  have m2 : Measurable fun x : S => (Curve.ofRaw (PathMeasurable.raw (smp x.1.1 x.1.2))).through (pt '' O)ᶜ :=
    (N37_3.measurable_through hA).comp (PathMeasurable.measurable_path'.comp (measurable_smp.comp measurable_subtype_coe))
  have e : ∀ x : S, (Curve.ofRaw (PathMeasurable.raw (smp x.1.1 x.1.2))).through (pt '' O)ᶜ = (smp x.1.1 x.1.2).path.through (pt '' O)ᶜ := fun x => by
    rw [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated (hreg _ _ _ (hgood _ _ x.2).mem).1.gen)]
  have : Nonempty Curve := ⟨Curve.const pole⟩
  obtain ⟨γ, hγ, h⟩ := factor m1 m2 fun x x' hx => by
    obtain ⟨⟨b, h⟩, hb⟩ := x
    obtain ⟨⟨b', h'⟩, hb'⟩ := x'
    obtain ⟨rfl, h2⟩ := Prod.mk.inj hx
    rw [e, e]
    exact det hE (hgood _ _ hb) (hgood _ _ hb') hO h0 h2
  exact ⟨γ, hγ, fun b h' hb => (h ⟨(b, h'), hb⟩).trans (e ⟨(b, h'), hb⟩)⟩

/-! ### Bounded parts of the range -/

def cutWin (V : Window) (m : ℕ) : Window := ⟨points V ∩ ball 0 m, V.isOpen.inter isOpen_ball⟩

theorem measurable_cutWin (m : ℕ) : Measurable fun V => cutWin V m := by
  refine measurable_generateFrom ?_
  rintro _ ⟨A, hA, rfl⟩
  have e : (fun V => cutWin V m) ⁻¹' {V : Window | (A \ points V).Nonempty} = {V : Window | (A \ points V).Nonempty} ∪ {V | (A \ ball 0 m).Nonempty} := by
    ext V
    show (A \ (points V ∩ ball 0 m)).Nonempty ↔ _
    rw [sdiff_inter, union_nonempty]; rfl
  rw [e]
  have h1 : MeasurableSet {V : Window | (A \ points V).Nonempty} := MeasurableSpace.measurableSet_generateFrom ⟨A, hA, rfl⟩
  exact h1.union (MeasurableSet.const _)

/-- The code with a bounded part of its range. -/
def cutRange (T : ProtectionCode) (m : ℕ) : ProtectionCode := { T with rangeWindow := cutWin T.rangeWindow m }

theorem measurable_cutRange (m : ℕ) : Measurable fun T => cutRange T m := by
  refine StageLaw.measurable_of_comap (F := fun T : ProtectionCode =>
    (T.domain, T.chart, T.source, T.target, T.mean, T.incoming, T.flankWidth, T.rangeWindow, T.targetCutoff, T.innerCollar, T.outerCollar)) ?_
  have h := measurable_code
  exact h.fst.prodMk (h.snd.fst.prodMk (h.snd.snd.fst.prodMk (h.snd.snd.snd.fst.prodMk (h.snd.snd.snd.snd.fst.prodMk
    (h.snd.snd.snd.snd.snd.fst.prodMk (h.snd.snd.snd.snd.snd.snd.fst.prodMk (((measurable_cutWin m).comp measurable_range).prodMk
      h.snd.snd.snd.snd.snd.snd.snd.snd)))))))

theorem cutWin_sub (V : Window) (m : ℕ) : onSphere (cutWin V m) ⊆ onSphere V := image_mono inter_subset_left

section
attribute [-instance] curveTopology

/-- **The exits of the bounded parts.** -/
theorem through_cutRange (c : Curve) (A : Window) :
    Tendsto (fun m : ℕ => c.through (onSphere (cutWin A m))ᶜ) atTop (𝓝 (c.through (onSphere A)ᶜ)) := by
  have hc := N17_2Window.continuous_run c
  refine ((N77_3Fin.Sup.cont_cut c).tendsto _).comp ?_
  have hbd : ∀ B : Set Sph, BddBelow (insert (1 : ℝ) {t ∈ unitInterval | c.run t ∈ B}) := fun B =>
    ⟨0, by rintro s (rfl | hs); exacts [zero_le_one, hs.1.1]⟩
  have hle : ∀ m, c.firstTime (onSphere (cutWin A m))ᶜ ≤ c.firstTime (onSphere A)ᶜ := fun m =>
    csInf_le_csInf (hbd _) (insert_nonempty _ _) (insert_subset_insert fun t ht => ⟨ht.1, fun h => ht.2 (cutWin_sub _ _ h)⟩)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun m => (hle m).trans_lt ha⟩
  obtain ⟨s, hs1, hs2⟩ := exists_between ha
  have hin : ∀ t ∈ Icc 0 s, c.run t ∈ onSphere A := fun t ht => by
    by_contra hn
    have h1 : t ∈ unitInterval := ⟨ht.1, ht.2.trans (hs2.le.trans (csInf_le (hbd _) (mem_insert _ _)))⟩
    exact absurd (csInf_le (hbd _) (Or.inr ⟨h1, hn⟩)) (not_le.2 (ht.2.trans_lt hs2))
  have hK : IsCompact (pt ⁻¹' (c.run '' Icc 0 s)) := by
    refine OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage_iff ?_ |>.2 (isCompact_Icc.image hc)
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨z, -, e⟩ := hin t ht
    exact ⟨z, e⟩
  obtain ⟨M, hM⟩ := hK.isBounded.subset_ball 0
  filter_upwards [eventually_ge_atTop ⌈M⌉₊] with m hm
  refine hs1.trans_le (le_csInf (insert_nonempty _ _) ?_)
  have hs' : s ≤ 1 := hs2.le.trans (csInf_le (hbd _) (mem_insert _ _))
  rintro t (rfl | ht)
  · exact hs'
  · by_contra hn
    have h1 : t ∈ Icc 0 s := ⟨ht.1.1, (not_le.1 hn).le⟩
    obtain ⟨z, hz, e⟩ := hin t h1
    exact ht.2 ⟨z, ⟨hz, ball_subset_ball (Nat.ceil_le.1 hm) (hM (show z ∈ pt ⁻¹' _ from ⟨t, h1, e.symm⟩))⟩, e⟩

end

end CriticalFK.P225
