import CriticalFK.P1906Near
import CriticalFK.P1906Primary
import CriticalFK.H23Near

/-! P1906: **the pair of disks is drawn after the limit.** The finite maps determine the limit tree; the two disks are drawn from the law `unitFans` given that tree. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1906
open I01 S48 P1637 P534

/-- **The law of the limit tree at exact size.** Every limit of the trees of the exact maps, on any sample space, has the law of the tree of the pair of area one. The choice of the partners does not appear. -/
def TreeLaw : Prop :=
  ∀ (Ω Z Y : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] [MeasurableSpace Y] [StandardBorelSpace Y]
    (T : TreeSpace Ω) (Φ : FanSpace T Z), IsFan Φ → Φ.start = none →
    ∀ (n : ℕ → ℕ) (law : Measure Y) (x : ℕ → Y → PalmSample) (t : Y → S12.PrimaryInput), Tendsto n atTop atTop → IsProbabilityMeasure law →
      (∀ j, Measurable (x j) ∧ law.map (x j) = exactPalmLaw (n j) (unitScale (n j))) → Measurable t →
      (∀ᵐ y ∂law, ∀ A, Tendsto (fun j => finitePrimary (x j y) (unitScale (n j)) (pairAreaUnit (unitScale (n j))) A) atTop (𝓝 (t y A))) →
      AEMeasurable (coreTree Φ) (H23.unitFans Φ) ∧ law.map t = (H23.unitFans Φ).map (coreTree Φ)

section redraw
variable {Y X C : Type} [MeasurableSpace Y] [MeasurableSpace X] [MeasurableSpace C] [StandardBorelSpace X] [StandardBorelSpace C]

/-- A variable with a given law is drawn beside y, when one reading of it has the law of a reading of y. -/
theorem draw_beside (law : Measure Y) [IsProbabilityMeasure law] (m : Measure C) [IsProbabilityMeasure m] {t : Y → X} (ht : Measurable t)
    {f : C → X} (hf : AEMeasurable f m) (h : law.map t = m.map f) :
    ∃ l : Measure (Y × C), IsProbabilityMeasure l ∧ l.map Prod.fst = law ∧ l.map Prod.snd = m ∧ ∀ᵐ s ∂l, t s.1 = f s.2 := by
  have hne : Nonempty C := nonempty_of_isProbabilityMeasure m
  let g := hf.mk f
  have hg : Measurable g := hf.measurable_mk
  let k : Kernel X C := condDistrib id g m
  let l : Measure (Y × C) := law ⊗ₘ k.comap t ht
  have mr : Measurable fun s : Y × C => (t s.1, s.2) := (ht.comp measurable_fst).prodMk measurable_snd
  have mg : Measurable fun c : C => (g c, c) := hg.prodMk measurable_id
  have h1 : l.map (fun s => (t s.1, s.2)) = m.map fun c => (g c, c) := by
    have a1 := P599.map_compProd_pull law (k.comap t ht) k ht.aemeasurable (ae_of_all _ fun _ => rfl)
    have a2 := compProd_map_condDistrib (μ := m) (X := g) (Y := id) hg.aemeasurable measurable_id.aemeasurable
    refine a1.trans ?_
    rw [h, Measure.map_congr hf.ae_eq_mk]
    exact a2
  have hs : l.map Prod.snd = m := by
    have := congrArg (Measure.map Prod.snd) h1
    rw [Measure.map_map measurable_snd mr, Measure.map_map measurable_snd mg] at this
    exact this.trans Measure.map_id
  refine ⟨l, inferInstance, Measure.fst_compProd _ _, hs, ?_⟩
  have hm : MeasurableSet {v : X × C | v.1 = g v.2} := measurableSet_eq_fun measurable_fst (hg.comp measurable_snd)
  have a1 : ∀ᵐ v ∂l.map (fun s => (t s.1, s.2)), v.1 = g v.2 := by
    rw [h1]
    exact (ae_map_iff mg.aemeasurable hm).2 (ae_of_all _ fun _ => rfl)
  have a2 : ∀ᵐ s ∂l, f s.2 = g s.2 := ae_of_ae_map measurable_snd.aemeasurable (by rw [hs]; exact hf.ae_eq_mk)
  filter_upwards [ae_of_ae_map mr.aemeasurable a1, a2] with s b1 b2
  exact b1.trans b2.symm

end redraw

variable {Ω Z Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] [MeasurableSpace Y]
  [StandardBorelSpace Y] {T : TreeSpace Ω} {Φ : FanSpace T Z}

omit [StandardBorelSpace Ω] [StandardBorelSpace Z] [StandardBorelSpace Y] in
/-- The near sequence on a bigger sample space. -/
theorem NearSide.pull {Y' : Type} [MeasurableSpace Y'] {s : Z → List ℕ → ℕ → ℝ} {n : ℕ → ℕ} {law : Measure Y} {v : ℕ → Y → P660.Full}
    {q : Y → Core Z} (h : NearSide Φ s n law v q) {l : Measure Y'} [hl : IsProbabilityMeasure l] {f : Y' → Y} (hf : MeasurePreserving f l law) :
    NearSide Φ s n l (fun j y => v j (f y)) fun y => q (f y) where
  prob := hl
  finite := fun j => ⟨(h.finite j).1.comp hf.measurable, by
    rw [← (h.finite j).2]; exact P599.map_pull hf (h.finite j).1.fst.aemeasurable⟩
  limit := h.limit.comp hf.measurable
  core := by rw [show l.map (fun y => q (f y)) = law.map q from P599.map_pull hf h.limit.aemeasurable]; exact h.core
  near := hf.quasiMeasurePreserving.ae h.near

/-- **The redrawn pair**: beside the near sequence a pair with the exact law and with the same tree. -/
theorem near_redrawn (g1 : TreeLaw) (g3 : H23.Gap3) (hF : I01.FiniteFanRealization) (hM : S48.FanMesh) (h : IsFan Φ) (h0 : Φ.start = none)
    {m' : Z → List ℕ → ℕ → ℝ} (hm0 : ∀ z a i, 0 < m' z a i) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {law : Measure Y}
    {v : ℕ → Y → P660.Full} {p : Y → Core Z} (hnear : NearSide Φ m' n law v p) :
    ∃ l : Measure (Y × Core Z), NearSide Φ m' n l (fun j y => v j y.1) (fun y => p y.1) ∧ l.map Prod.snd = H23.unitFans Φ ∧
      AEMeasurable (coreTree Φ) (H23.unitFans Φ) ∧
      ∀ᵐ s ∂l, coreTree Φ (p s.1) = coreTree Φ s.2 := by
  obtain ⟨e, H, hy, -⟩ := placed_side hM h h0 hm0 hn hnear
  let R : P661.Raw Z Y := ⟨law, fun j => unitScale (n j), fun j y => (v j y).1, p, e, H⟩
  have hp : IsProbabilityMeasure R.law := hnear.prob
  have hp' : IsProbabilityMeasure law := hnear.prob
  have hs : ∀ j, 0 < R.scale j := fun j => unitScale_pos _
  have hsl : Tendsto R.scale atTop atTop := unitScale_tendsto.comp hn
  have hx' : ∀ j, Measurable (R.x j) ∧ R.law.map (R.x j) = exactPalmLaw (n j) (R.scale j) := fun j => ⟨(hnear.finite j).1.fst, (hnear.finite j).2⟩
  have hy' : ∀ᵐ y ∂(R.law), 0 < (R.q y).2.1 ∧ P661.Placed Φ R y := hy.mono fun y a => ⟨a.1, a.2.2.2⟩
  obtain ⟨hN, hc, -, -, htree⟩ := side_tree hF h h0 hs hsl (fun j => (hx' j).1) hnear.limit hnear.core hy'
  have ht := P661.tree_measurable hN
  have hconv : ∀ᵐ y ∂law, ∀ A, Tendsto (fun j => finitePrimary (R.x j y) (unitScale (n j)) (pairAreaUnit (unitScale (n j))) A) atTop (𝓝 (R.tree Φ y A)) := by
    filter_upwards [hc, P661.tree_version hN] with y a1 a2 A
    rw [a2 A]; exact a1 A
  obtain ⟨b1, b2⟩ := g1 Ω Z Y T Φ h h0 n law R.x (R.tree Φ) hn hp' hx' ht hconv
  have hu := (g3 Ω Z T Φ h h0).1.prob
  obtain ⟨l, l1, l2, l3, l4⟩ := draw_beside law (H23.unitFans Φ) ht b1 b2
  have hfst : MeasurePreserving Prod.fst l law := ⟨measurable_fst, l2⟩
  refine ⟨l, hnear.pull hfst, l3, b1, ?_⟩
  filter_upwards [l4, hfst.quasiMeasurePreserving.ae htree] with s c1 c2
  exact c2.symm.trans c1

end CriticalFK.P1906
#print axioms CriticalFK.P1906.near_redrawn
