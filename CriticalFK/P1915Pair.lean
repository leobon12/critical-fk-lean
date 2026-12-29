import CriticalFK.P1915Draw
import CriticalFK.P1915Marks
import CriticalFK.P1827Good
import CriticalFK.P468TreeConditional

/-! P1915: the painted auxiliary field of a surface input, for two new marks: it is the painted field for the old marks, moved to the
chart of the new marks (`draw_new`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1915
open I01 S10 P705
open P1872 (loopsOf half measurable_loopsOf)

local instance : PolishSpace ST3.Loop := ST3.loop_polish
local instance : PolishSpace ST3.LoopCollection := ST3.collection_polish
local instance : StandardBorelSpace AuxiliaryField := P206.auxiliary_standardBorel
local instance : Nonempty AuxiliaryField := ⟨Quot.mk _ 0⟩

theorem comm_measurable (H : P1761.WallInputs) : MeasurableSet {q : (ℂ × ℂ) × AuxiliaryField | Comm q.1 q.2} := by
  have hw : Measurable (walls false) := (H.six.2.1 false).1.1
  have hW : Measurable fun q : (ℂ × ℂ) × AuxiliaryField => walls false q.2 := hw.comp measurable_snd
  have hL (n : ℕ) : Measurable fun q : (ℂ × ℂ) × AuxiliaryField => (selectedWall (walls false q.2) n).loop :=
    (P206.measurable_wallCode.comp ((P203.measurable_selectedWall n).comp hW)).fst
  have hb {f : (ℂ × ℂ) × AuxiliaryField → AuxiliaryField} (hf : Measurable f) {L : (ℂ × ℂ) × AuxiliaryField → ST3.Loop} (hL : Measurable L)
      {p : (ℂ × ℂ) × AuxiliaryField → ST1.Sphere} (hp : Measurable p) : MeasurableSet {q | Col (L q) (p q) (f q)} :=
    P589.Colours.wallBlue_measurable (w := fun q => (f q,walls false (f q))) hL hp (hf.prodMk (hw.comp hf))
  have e : {q : (ℂ × ℂ) × AuxiliaryField | Comm q.1 q.2} = ⋂ n, ({q | (walls false q.2 n).isSome = true}ᶜ ∪
      {q | Col (mvL q.1 (selectedWall (walls false q.2) n).loop) (pt 0) (pullm q.1 q.2) ↔
        Col (selectedWall (walls false q.2) n).loop (pt q.1.1) q.2}) := by
    ext q
    simp only [Comm, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, imp_iff_not_or]
  rw [e]
  refine MeasurableSet.iInter fun n => (hW (P203.measurableSet_wallSlot n)).compl.union ?_
  exact (hb pullm_measurable (mvL_measurable.comp (measurable_fst.prodMk (hL n))) measurable_const).iff
    (hb measurable_snd (hL n) (P49.measurable_pt.comp measurable_fst.fst))

theorem map_measurable {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] (K : Kernel A B) [IsSFiniteKernel K]
    {f : A → B → C} (hf : Measurable fun q : A × B => f q.1 q.2) : Measurable fun a => (K a).map (f a) := by
  refine Measure.measurable_of_measurable_coe _ fun D hD => ?_
  have hfa (a : A) : Measurable (f a) := hf.comp (measurable_prodMk_left (x := a))
  simp only [Measure.map_apply (hfa _) hD]
  exact Kernel.measurable_kernel_prodMk_left (κ := K) (hf hD)

theorem pair_set {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [StandardBorelSpace C] (K : Kernel B C)
    [IsMarkovKernel K] {P : A → C → C} (hP : Measurable fun q : A × C => P q.1 q.2) {T : A → B → B} (hT : Measurable fun q : A × B => T q.1 q.2)
    {R : A → C → Prop} (hR : MeasurableSet {q : A × C | R q.1 q.2}) :
    MeasurableSet {q : A × B | (K q.2).map (P q.1) = K (T q.1 q.2) ∧ ∀ᵐ J ∂K q.2, R q.1 J} := by
  have hs : Measurable (Prod.snd : A × B → B) := measurable_snd
  have h1 : Measurable fun q : A × B => (K q.2).map (P q.1) :=
    map_measurable (K.comap Prod.snd hs) (f := fun q J => P q.1 J) (hP.comp (measurable_fst.fst.prodMk measurable_snd))
  have h2 : Measurable fun q : A × B => K (T q.1 q.2) := K.measurable.comp hT
  refine (P705.measurableSet_kernel_eq h1 h2).inter ?_
  have hR' : MeasurableSet {r : (A × B) × C | R r.1.1 r.2} := (measurable_fst.fst.prodMk measurable_snd) hR
  exact P468.measurableSet_kernel_ae (K.comap Prod.snd hs) hR'

/-- A set of pairs (c,Γ) with full fibres, for a variable Γ which is independent of all the rest and has a law kept by T. -/
theorem spread_ae {S X G D C : Type} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace G] [MeasurableSpace D] [MeasurableSpace C]
    (Q : Measure (S × X)) [IsProbabilityMeasure Q] (γ : Measure G) [IsProbabilityMeasure γ] (κ : Kernel S D) [IsMarkovKernel κ]
    {T : X → G → G} (hT : Measurable fun q : X × G => T q.1 q.2) (hγ : ∀ x, γ.map (T x) = γ) {c : X → D → C}
    (hc : Measurable fun q : X × D => c q.1 q.2) {E : Set (C × G)} (hE : MeasurableSet E) (h : ∀ c, ∀ᵐ Γ ∂γ, (c,Γ) ∈ E) :
    ∀ᵐ y ∂(Q.prod γ).map (fun q => ((q.1.1,q.2),q.1.2)), ∀ᵐ p ∂κ y.1.1, (c y.2 p,T y.2 y.1.2) ∈ E := by
  have hG : MeasurableSet {r : ((S × X) × G) × D | (c r.1.1.2 r.2,T r.1.1.2 r.1.2) ∈ E} :=
    ((hc.comp (measurable_fst.fst.snd.prodMk measurable_snd)).prodMk (hT.comp (measurable_fst.fst.snd.prodMk measurable_fst.snd))) hE
  have hk : Measurable fun q : (S × X) × G => q.1.1 := measurable_fst.fst
  have h1 : ∀ᵐ q ∂Q.prod γ, ∀ᵐ p ∂κ q.1.1, (c q.1.2 p,T q.1.2 q.2) ∈ E := by
    have hB := P468.measurableSet_kernel_ae (κ.comap _ hk) (R := fun r : ((S × X) × G) × D => (c r.1.1.2 r.2,T r.1.1.2 r.1.2) ∈ E) hG
    refine (Measure.ae_prod_iff_ae_ae (p := fun q : (S × X) × G => ∀ᵐ p ∂κ q.1.1, (c q.1.2 p,T q.1.2 q.2) ∈ E) hB).2 (ae_of_all _ fun x => ?_)
    have hx : MeasurableSet {r : G × D | (c x.2 r.2,T x.2 r.1) ∈ E} := by
      have m1 : Measurable fun r : G × D => c x.2 r.2 := hc.comp (f := fun r : G × D => (x.2,r.2)) (measurable_const.prodMk measurable_snd)
      have m2 : Measurable fun r : G × D => T x.2 r.1 := hT.comp (f := fun r : G × D => (x.2,r.1)) (measurable_const.prodMk measurable_fst)
      exact (m1.prodMk m2) hE
    have h3 : ∀ᵐ p ∂κ x.1, ∀ᵐ Γ ∂γ, (c x.2 p,T x.2 Γ) ∈ E := by
      refine ae_of_all _ fun p => ?_
      have h2 := h (c x.2 p)
      rw [← hγ x.2] at h2
      have m3 : Measurable (T x.2) := hT.comp (f := fun g : G => (x.2,g)) (measurable_const.prodMk measurable_id)
      exact ae_of_ae_map m3.aemeasurable h2
    exact (Measure.ae_ae_comm (μ := γ) (ν := κ x.1) (p := fun Γ p => (c x.2 p,T x.2 Γ) ∈ E) hx).2 h3
  have hm : Measurable fun q : (S × X) × G => ((q.1.1,q.2),q.1.2) := by fun_prop
  have hk' : Measurable fun y : (S × G) × X => y.1.1 := measurable_fst.fst
  have hS : MeasurableSet {y : (S × G) × X | ∀ᵐ p ∂κ y.1.1, (c y.2 p,T y.2 y.1.2) ∈ E} :=
    P468.measurableSet_kernel_ae (κ.comap _ hk') (R := fun r => (c r.1.2 r.2,T r.1.2 r.1.1.2) ∈ E)
      (((hc.comp (f := fun r : ((S × G) × X) × D => (r.1.2,r.2)) (measurable_fst.snd.prodMk measurable_snd)).prodMk
        (hT.comp (f := fun r : ((S × G) × X) × D => (r.1.2,r.1.1.2)) (measurable_fst.snd.prodMk measurable_fst.fst.snd))) hE)
  exact (ae_map_iff hm.aemeasurable hS).2 h1

theorem pairs_measurable (H : P1761.WallInputs) : MeasurableSet Pairs :=
  pair_set K2 (P := pullm) pullm_measurable (T := mvT) mvT_measurable (R := Comm) (comm_measurable H)

theorem pairs_fixed (H : P1761.WallInputs) (M : P1758.MapInputs) {m : ℂ × ℂ} (h : m.1 ≠ m.2) : ∀ᵐ Γ ∂cle, (m,Γ) ∈ Pairs := by
  filter_upwards [kernel_pull H M h, K2_ae H (comm_ae H M h)] with Γ a b
  exact ⟨a, b.mono fun J hJ => hJ.2⟩

/-- Good pairs, when the two points are different. -/
def Pairs' : Set ((ℂ × ℂ) × ST3.LoopCollection) := {c | c.1.1 ≠ c.1.2 → c ∈ Pairs}

theorem pairs'_measurable (H : P1761.WallInputs) : MeasurableSet Pairs' := by
  have h1 : MeasurableSet {c : (ℂ × ℂ) × ST3.LoopCollection | c.1.1 = c.1.2} := measurableSet_eq_fun measurable_fst.fst measurable_fst.snd
  have e : Pairs' = {c : (ℂ × ℂ) × ST3.LoopCollection | c.1.1 = c.1.2} ∪ Pairs := by
    ext c
    by_cases h : c.1.1 = c.1.2 <;> simp [Pairs', h]
  rw [e]; exact h1.union (pairs_measurable H)

theorem gauge_loops_eq (y : S09.SphereSample) : (gaugeTarget .marks y).2 = ST3.mapCollection (S16.prescribedNormalization y.2) y.1.2 := by
  simp [gaugeTarget]

/-- The new marks and the loops in the chart of the old marks are good pairs. -/
theorem pairs_ae (H : P1761.WallInputs) (M : P1758.MapInputs) : ∀ᵐ y ∂S09.sphereSamplingLaw, ∀ᵐ p ∂two y.1.1,
    (coords y.2 p,(gaugeTarget .marks y).2) ∈ Pairs' := by
  have pQ : IsProbabilityMeasure (ST2.stateAndMarks ST2.Pcrit) := P513.resampling.joint_probability
  simp only [gauge_loops_eq]
  rw [P513.sampling_eq]
  refine spread_ae (ST2.stateAndMarks ST2.Pcrit) cle two (T := fun m : Mk => ST3.mapCollection (S16.prescribedNormalization m))
    P513.measurable_normalizedLoops (fun x => H.cle.2.2.1 _ (P513.prescribed_mobius _)) (c := coords) coords_measurable
    (pairs'_measurable H) fun c => ?_
  by_cases hp : c.1 = c.2
  · exact ae_of_all _ fun Γ h => absurd hp h
  · exact (pairs_fixed H M hp).mono fun Γ h _ => h

end CriticalFK.P1915
#print axioms CriticalFK.P1915.pairs_ae
