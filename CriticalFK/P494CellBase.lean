import CriticalFK.P494FiniteBad
import CriticalFK.P494LimitHalf

/-! P494: the common base of one cell: the scale, the word, the outside of the hole and the pair of second disks. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P494
open S48 S03

variable {Ω : Type} [MeasurableSpace Ω]

abbrev CellPt (O : Outside Ω) (k l : ℕ) := ℝ × (RingWord k l × (O.Out × (FDisk × Ω)))

def cellBase (J : Set ℝ) (O : Outside Ω) (Q : Measure (FDisk × Ω)) (k l : ℕ) : Measure (CellPt O k l) :=
  (scaleLaw J).prod ((ringWordLaw k l).prod (O.law.prod Q))

def toFin {O : Outside Ω} {k l : ℕ} (x : CellPt O k l) : FinBase O k l := (x.2.1, (x.2.2.1, x.2.2.2.1))
def toLim {O : Outside Ω} {k l : ℕ} (x : CellPt O k l) : ℝ × (O.Out × Ω) := (x.1, (x.2.2.1, x.2.2.2.2))

theorem measurable_toFin {O : Outside Ω} {k l : ℕ} : Measurable (toFin : CellPt O k l → FinBase O k l) :=
  measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk measurable_snd.snd.snd.fst)
theorem measurable_toLim {O : Outside Ω} {k l : ℕ} : Measurable (toLim : CellPt O k l → ℝ × (O.Out × Ω)) :=
  measurable_fst.prodMk (measurable_snd.snd.fst.prodMk measurable_snd.snd.snd.snd)

variable {O : Outside Ω} [IsProbabilityMeasure O.law] {Q : Measure (FDisk × Ω)} [IsProbabilityMeasure Q] {J : Set ℝ} {k l : ℕ}

theorem cellBase_fin (hQ : Q.map Prod.fst = finiteLaw l) : (cellBase J O Q k l).map toFin = scaleLaw J univ • finBase O k l := by
  have m : Measurable (Prod.map id (Prod.map id Prod.fst) : RingWord k l × (O.Out × (FDisk × Ω)) → FinBase O k l) :=
    measurable_id.prodMap (measurable_id.prodMap measurable_fst)
  have e : (cellBase J O Q k l).map toFin = ((cellBase J O Q k l).map Prod.snd).map (Prod.map id (Prod.map id Prod.fst)) :=
    (Measure.map_map m measurable_snd).symm
  rw [e, cellBase, Measure.map_snd_prod, Measure.map_smul _ m.aemeasurable, ← Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap measurable_fst),
    ← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id, Measure.map_id, hQ]
  rfl

theorem cellBase_lim {τ : Measure Ω} (hQ : Q.map Prod.snd = τ) : (cellBase J O Q k l).map toLim = (scaleLaw J).prod (O.law.prod τ) := by
  have m : Measurable (Prod.map id Prod.snd : O.Out × (FDisk × Ω) → O.Out × Ω) := measurable_id.prodMap measurable_snd
  have e : (toLim : CellPt O k l → ℝ × (O.Out × Ω)) = Prod.map id ((Prod.map id Prod.snd) ∘ Prod.snd) := rfl
  rw [e, cellBase, ← Measure.map_prod_map _ _ measurable_id (m.comp measurable_snd), Measure.map_id, ← Measure.map_map m measurable_snd, Measure.map_snd_prod,
    measure_univ, one_smul, ← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id, hQ]

theorem cellBase_univ : cellBase J O Q k l univ = scaleLaw J univ := by
  rw [cellBase, ← univ_prod_univ, Measure.prod_prod, measure_univ (μ := (ringWordLaw k l).prod (O.law.prod Q)), mul_one]

theorem cellBase_word (A : Set (RingWord k l)) : cellBase J O Q k l {x | x.2.1 ∈ A} ≤ scaleLaw J univ * ringWordLaw k l A := by
  have e : {x : CellPt O k l | x.2.1 ∈ A} = univ ×ˢ (A ×ˢ univ) := by ext x; simp
  rw [e, cellBase, Measure.prod_prod, Measure.prod_prod, measure_univ (μ := O.law.prod Q), mul_one]

theorem cellBase_second (A : Set (FDisk × Ω)) : cellBase J O Q k l {x | x.2.2.2 ∈ A} ≤ scaleLaw J univ * Q A := by
  have e : {x : CellPt O k l | x.2.2.2 ∈ A} = univ ×ˢ (univ ×ˢ (univ ×ˢ A)) := by ext x; simp
  rw [e, cellBase, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ (μ := ringWordLaw k l), measure_univ (μ := O.law), one_mul, one_mul]

/-- Almost everywhere in the scale. -/
theorem scale_mem (hJ : MeasurableSet J) : ∀ᵐ t ∂scaleLaw J, t ∈ J := by
  unfold scaleLaw
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hJ)

theorem cellBase_scale (hJ : MeasurableSet J) : ∀ᵐ x ∂cellBase J O Q k l, x.1 ∈ J :=
  Measure.quasiMeasurePreserving_fst.ae (scale_mem hJ)

theorem cellBase_out {p : O.Out → Prop} (h : ∀ᵐ o ∂O.law, p o) : ∀ᵐ x ∂cellBase J O Q k l, p x.2.2.1 :=
  Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae h))

theorem cellBase_disk (hQ : Q.map Prod.fst = finiteLaw l) {p : S08.Filling → Prop} (h : ∀ᵐ E ∂fillLaw l, p E) :
    ∀ᵐ x ∂cellBase J O Q k l, p x.2.2.2.1.1 := by
  have h1 : ∀ᵐ E ∂finiteLaw l, p E.1 := by rw [← finite_fst l] at h; exact ae_of_ae_map measurable_fst.aemeasurable h
  have h2 : ∀ᵐ q ∂Q, p q.1.1 := by rw [← hQ] at h1; exact ae_of_ae_map measurable_fst.aemeasurable h1
  exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae h2))

end CriticalFK.P494
