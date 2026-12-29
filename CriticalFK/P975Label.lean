import CriticalFK.P975Layer

/-! The signed layer at a random time is Borel, jointly in the constant,
the marks, the field and the time. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P975
open P463 S44

abbrev Raw := ℝ × ℂ × ℂ × Fld dWin

def marksOf (p : Raw) : ℂ × ℂ := mk (p.2.1, p.2.2.1)

def geoOf (p : Raw) : S05.Geometry :=
  crit (chordField p.1 (marksOf p).1 (marksOf p).2 p.2.2.2)

theorem rand_raw : Rand marksOf geoOf :=
  ⟨measurable_mk.comp (measurable_snd.fst.prodMk measurable_snd.snd.fst),
    fun _ => mk_good _, S44.measurable_crit.comp measurable_chordMk,
    fun _ => S44.steady_crit _, fun _ => S44.half_crit _⟩

theorem Rand_comp {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {X : Ω → ℂ × ℂ} {g : Ω → S05.Geometry} (H : Rand X g) {f : Ω' → Ω}
    (hf : Measurable f) : Rand (fun ω => X (f ω)) (fun ω => g (f ω)) :=
  ⟨H.mX.comp hf, fun _ => H.good _, H.mg.comp hf, fun _ => H.steady _, fun _ => H.half _⟩

/-- The signed layer, jointly in all data and the time. -/
theorem signed_joint : Measurable fun q : Raw × ℝ≥0 =>
    (signedExplorationFamily q.1).revealed q.2 := by
  have hS : MeasurableSet {q : Raw × ℝ≥0 | GoodMarks q.1.2.1 q.1.2.2.1} :=
    measurableSet_good.preimage
      (measurable_fst.snd.fst.prodMk measurable_fst.snd.snd.fst)
  have hm := revealed_at (Rand_comp rand_raw (measurable_fst (β := ℝ≥0)))
    (T := fun q : Raw × ℝ≥0 => q.2) measurable_snd
    (c := fun q : Raw × ℝ≥0 => q.1.1) measurable_fst.fst
  have hi : Measurable fun q : Raw × ℝ≥0 => if GoodMarks q.1.2.1 q.1.2.2.1 then
      revealedLayer q.1.1 (marksOf q.1).1 (marksOf q.1).2 (geoOf q.1) q.2
      else S10.emptyLayer := Measurable.ite hS hm measurable_const
  convert hi using 1
  funext q
  by_cases h : GoodMarks q.1.2.1 q.1.2.2.1
  · have hp : marksOf q.1 = (q.1.2.1, q.1.2.2.1) := ite_eq_left h
    rw [signedExplorationFamily, ite_eq_left h, ite_eq_left h]
    simp only [geoOf, hp, signedRecord]
  · rw [signedExplorationFamily, ite_eq_right h, ite_eq_right h]

end CriticalFK.P975
