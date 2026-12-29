import CriticalFK.P1644Corner
import CriticalFK.P1644Law
import CriticalFK.P1513
import CriticalFK.P965Defs

/-! P1644: almost every sample with almost all marks is ready, every node of its limit is typical, and no neutral mark is a
forbidden time of a node. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1644
open I01 S08 P1153 P1160

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}

/-- A neutral mark avoids a fixed null set. -/
theorem mark_null {S : Set ℝ} (hS : ∀ᵐ a : ℝ, a ∉ S) (lo hi : ℚ) (k : ℕ) (hlt : lo < hi) :
    ∀ᵐ m ∂mosaicMarkLaw, mosaicTime m (.mark lo hi k) ∉ S := by
  have hne : (hi : ℝ) - lo ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hlt.ne')
  have h0 : volume ((fun u : ℝ => ((hi : ℝ) - lo) * u) ⁻¹' ((fun y : ℝ => (lo : ℝ) + y) ⁻¹' S)) = 0 := by
    rw [Real.volume_preimage_mul_left hne, measure_preimage_add, measure_eq_zero_iff_ae_notMem.2 hS, mul_zero]
  have hu : ∀ᵐ u ∂seedLaw, (lo : ℝ) + ((hi : ℝ) - lo) * u ∉ S := ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 h0)
  have hs : ∀ᵐ u ∂seedsLaw, (lo : ℝ) + ((hi : ℝ) - lo) * u (4, [], k) ∉ S :=
    (measurePreserving_eval_infinitePi (fun _ : SeedKey => seedLaw) (4, [], k)).quasiMeasurePreserving.ae hu
  exact Measure.quasiMeasurePreserving_fst.ae hs

/-- The neutral marks are allowed times of all nodes. -/
def Allowed (L : PrimaryLimit) (m : MosaicMarks) : Prop := ∀ (lo hi : ℚ) (k : ℕ), lo < hi → ∀ a v, L.tree a = .inr v →
  mosaicTime m (.mark lo hi k) ∉ Rares (side (path v), life v)

theorem allowed_ae [SFinite p.law] (mt : Measurable fun ω => (p.limit ω).tree)
    (h : ∀ᵐ ω ∂p.law, ∀ A, NodeTyp (val (p.limit ω) A)) : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, Allowed (p.limit z.1) z.2 := by
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have key : ∀ (lo hi : ℚ) (k : ℕ) (a : S12.Address), ∀ᵐ z ∂p.law.prod mosaicMarkLaw, lo < hi →
      mosaicTime z.2 (.mark lo hi k) ∉ Rares (side (val (p.limit z.1) a).2.2.2, (val (p.limit z.1) a).2.1) := by
    intro lo hi k a
    by_cases hh : lo < hi
    · have mv : Measurable fun z : Ω × MosaicMarks => val (p.limit z.1) a := (val_measurable mt a).comp measurable_fst
      have mF : Measurable fun z : Ω × MosaicMarks =>
          (((side (val (p.limit z.1) a).2.2.2, (val (p.limit z.1) a).2.1) : Sides), mosaicTime z.2 (.mark lo hi k)) :=
        ((measurable_side.comp mv.snd.snd.snd).prodMk mv.snd.fst).prodMk
          ((P532.mosaicTime_measurable (.mark lo hi k)).comp measurable_snd)
      have hn : NullMeasurableSet {z : Ω × MosaicMarks | mosaicTime z.2 (.mark lo hi k) ∈
          Rares (side (val (p.limit z.1) a).2.2.2, (val (p.limit z.1) a).2.1)} (p.law.prod mosaicMarkLaw) :=
        (rares_null ((p.law.prod mosaicMarkLaw).map _)).preimage ⟨mF, Measure.AbsolutelyContinuous.rfl⟩
      exact (ae_swap hn (h.mono fun ω hω => mark_null (hω a).2 lo hi k hh)).mono fun z hz _ => hz
    · exact Eventually.of_forall fun z hz => absurd hz hh
  filter_upwards [ae_all_iff.2 fun lo => ae_all_iff.2 fun hi => ae_all_iff.2 fun k => ae_all_iff.2 fun a => key lo hi k a]
    with z hz lo hi k hlt a v hv
  have := hz lo hi k a hlt
  unfold val at this
  rwa [hv] at this

/-- What is used of one sample and one choice of the marks. -/
structure Set3 (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks) : Prop where
  ready : P1513.Ready p ω m
  fine : ∀ a v, (p.limit ω).tree a = .inr v → Fine (side (path v), life v)
  marks : Allowed (p.limit ω) m

theorem set3_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hp : P965.Extraction p)
    (hm : HasMosaicLimits p) : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, Set3 p z.1 z.2 := by
  have key : P964.Ext p ∧ (∀ᵐ ω ∂p.law, ∀ j (q : SeedKey), (p.finite j ω).2.1.2 q ∈ Ioo (0:ℝ) 1) ∧
      ∀ᵐ ω ∂p.law, ∀ A, NodeTyp (val (p.limit ω) A) := by
    have hQ : FanAe NodeTyp := fun Ω Z _ _ T Φ h => fan_typ h
    have hN : ∀ (μ : Measure (ℝ × Part)) [SFinite μ], NullMeasurableSet {e | NodeTyp e} μ := fun μ _ => nodeTyp_null μ
    rcases hp with hp | ⟨n, hp⟩
    · refine ⟨P964.ext_raw h1 h3 ⟨hp, hm⟩, P1513.seeds_ae (fun j => (hp.2.1 j).2.1) fun j => ?_, raw_has hQ hN h1 h3 ⟨hp, hm⟩⟩
      rw [(hp.2.1 j).2.2]
      exact P562.pairLaw_tape_ac _
    · have X := P964.ext_exact h1 h3 hp
      refine ⟨X, P1513.seeds_ae X.finite fun j => ?_, exact_has hQ hN h1 h3 hp⟩
      rw [(hp.2.2.1 j).2]
      exact ((P1164.exact_ac_pair (n j) (X.pos j)).map P562.palmTape_measurable).trans (P562.pairLaw_tape_ac _)
  obtain ⟨X, hs, ht⟩ := key
  have pp := X.prob
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have F : ∀ {Q : Ω → Prop}, (∀ᵐ ω ∂p.law, Q ω) → ∀ᵐ z ∂p.law.prod mosaicMarkLaw, Q z.1 := fun h => Measure.quasiMeasurePreserving_fst.ae h
  filter_upwards [F (P964.base_ae X), F X.conv, F (P964.keyed_ae h1 h3 X), F hs, F ht,
    quiet_ae X.tree (X.conv.mono fun ω h => h.good), allowed_ae X.tree ht] with z a1 a2 a3 a4 a5 a6 a7
  refine ⟨⟨a1, a2, fun A => by have h := (a3 A).seed; first | exact h | exact h.1.ne', a6, a4⟩, fun a v hv => ?_, a7⟩
  have := (a5 a).1
  unfold val at this
  rwa [hv] at this

end CriticalFK.P1644
#print axioms CriticalFK.P1644.set3_ae
