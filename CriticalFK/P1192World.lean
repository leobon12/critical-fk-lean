import CriticalFK.P1192Defs
import CriticalFK.P564KeyBorel
import CriticalFK.I01StatementsCoupling

/-! P1192: the labels of the pools and the directions of the entries are Borel. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P1192
open I01 P564

variable {k : ℕ}

theorem labelIn_measurable (y : ST1.Sample (ST4.size k)) (i : ℕ) (o : Option (Cl y)) :
    Measurable fun u : Seeds => labelIn (k := k) (y,u) i o := by
  cases o with
  | none => exact measurable_const
  | some d => exact (measurable_of_countable (rimPlace d)).comp (targetAt_measurable y d i)

theorem poolLabel_seeds (M : ST1.F (ST4.size k)) (t : ST1.Flag (ST4.size k)) (a : S12.Address)
    (i : ℕ) : Measurable fun u : Seeds => poolLabel (tapeAt M t (ST1.cornerMarks _,u)) a i :=
  measurable_varying (B := ℝ) (f := fun (u : Seeds) (o : Option (Cl (corner M))) =>
    labelIn (k := k) (corner M,u) i o) (labelIn_measurable (corner M) i)
    (mosaicCaller_measurable (corner M) t a)

theorem pools_marks (M : ST1.F (ST4.size k)) (t : ST1.Flag (ST4.size k)) (w : Tape M) :
    poolLabel (tapeAt M t w) = poolLabel (tapeAt M t (ST1.cornerMarks _,w.2)) := by
  have hf := mosaicCaller_marks (t := t) w (ST1.cornerMarks _,w.2) rfl
  exact funext fun a => funext fun i => congrArg (labelIn (sampleAt M w) i) (hf a)

theorem pools_measurable : Measurable poolLabel := by
  apply P191.measurable_sigma_out
  intro k
  apply measurable_from_prod_countable_left
  intro t
  let f : ST1.F (ST4.size k) × Seeds → S12.Address → ℕ → ℝ := fun q =>
    poolLabel (tapeAt q.1 t (ST1.cornerMarks _,q.2))
  have hf : Measurable f := measurable_from_prod_countable_right fun M =>
    measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun i => poolLabel_seeds M t a i
  have hc : Measurable fun y : ST1.Sample (ST4.size k) => y.1 :=
    P191.measurable_sigma_out _ fun _ => measurable_const
  convert hf.comp ((hc.comp measurable_fst).prodMk measurable_snd) using 1
  funext x
  exact pools_marks x.1.1 t (x.1.2,x.2)

theorem world_measurable (hcb : ChartCutBorel) (c : FiniteChartCode) (P : ℝ) :
    Measurable fun z : PalmSample × MosaicMarks => world c z.1 P z.2 := by
  refine (pools_measurable.comp measurable_fst).prodMk (measurable_pi_iff.2 fun k => ?_)
  have h : ∀ b i, Measurable fun z : PalmSample × MosaicMarks =>
      ((finiteChartCut c z.1 P z.2).2.1 b i).2.1.2 := fun b i =>
    measurable_snd.comp (measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply i).comp
      ((measurable_pi_apply b).comp (measurable_fst.comp (measurable_snd.comp (hcb c P)))))))
  obtain ⟨b,i⟩ := k
  cases b with
  | none => exact h none i
  | some b =>
    by_cases hb : b < c.blocks
    · simp only [entryCoin, hb, dite_true]; exact h (some ⟨b,hb⟩) i
    · simp only [entryCoin, hb, dite_false]; exact measurable_const

theorem only_measurable (A : Set S12.Address) : Measurable (World.only A) := by
  refine (measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun k => ?_).prodMk measurable_snd
  by_cases h : a ∈ A
  · simp only [h, ite_true]
    exact (measurable_pi_apply k).comp ((measurable_pi_apply a).comp measurable_fst)
  · simp only [h, ite_false]
    exact measurable_const

#print axioms world_measurable
end CriticalFK.P1192
