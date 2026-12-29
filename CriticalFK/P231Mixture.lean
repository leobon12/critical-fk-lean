import CriticalFK.P231Inputs
import CriticalFK.P231NodeGood
import CriticalFK.P131Typical
import IGBlueprint.Lib.N6_4Product

/-! P231: what holds almost surely for the tree over a critical disk of any random length holds for the disks of all slots of the comparison
experiment, and also when the fraction of the root is that of a sampled target. No measurability of the property is needed. -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P231
open S11 S04
open S07 (Node freshTreeUniforms freshMarked)

abbrev TreeSp : Type := (S05.D × Fld dWin) × (Node → ℝ)

instance fresh_prob : IsProbabilityMeasure freshTreeUniforms := P157.tree_prob

/-- The first fraction can be drawn separately. -/
theorem fresh_update : freshTreeUniforms = ((volume.restrict (Ioo (0 : ℝ) 1)).prod freshTreeUniforms).map
    fun p => Function.update p.2 ([] : Node) p.1 := by
  have hu : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have h := IGBlueprint.Lib.N6_4.infinitePi_eq_map_update (fun _ : Node => volume.restrict (Ioo (0 : ℝ) 1))
    (fun _ : Node => volume.restrict (Ioo (0 : ℝ) 1)) ([] : Node) fun _ _ => rfl
  unfold freshTreeUniforms
  convert h using 3
  congr!

theorem measurable_upd : Measurable fun p : ℝ × (Node → ℝ) => Function.update p.2 ([] : Node) p.1 := by
  refine Measurable.of_eval fun a => ?_
  by_cases h : a = []
  · subst h; simp only [Function.update_self]; exact measurable_fst
  · simp only [Function.update_of_ne h]; exact (measurable_pi_apply a).comp measurable_snd

theorem fraction_first {p : (Node → ℝ) → Prop} (h : ∀ᵐ u ∂freshTreeUniforms, p u) :
    ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) 1), ∀ᵐ u ∂freshTreeUniforms, p (Function.update u ([] : Node) r) := by
  have h1 : ∀ᵐ u ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod freshTreeUniforms).map
      fun p => Function.update p.2 ([] : Node) p.1, p u := fresh_update ▸ h
  exact Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_upd.aemeasurable h1)

/-! ## Good inputs -/

/-- For almost all fractions the tree is outside of `S`. -/
def goodTree (S : Set TreeSp) : Set (S05.D × Fld dWin) := {x | freshTreeUniforms {u | (x, u) ∈ S} = 0}

/-- The fraction of a target. -/
def frac (d : S05.MarkedD) : ℝ := lengthTurn d.1.1.2.2 d.1.2 d.2

theorem measurable_frac : Measurable frac := P131.measurable_lengthTurn

/-- The same with a given target. -/
def goodEnd (S : Set TreeSp) : Set (S05.MarkedD × Fld dWin) :=
  {y | freshTreeUniforms {u | ((y.1.1, y.2), Function.update u ([] : Node) (frac y.1)) ∈ S} = 0}

variable {S : Set TreeSp} {c : ℝ}

theorem measurable_goodTree (hS : MeasurableSet S) : MeasurableSet (goodTree S) :=
  measurable_measure_prodMk_left hS (measurableSet_singleton 0)

theorem measurable_goodEnd (hS : MeasurableSet S) : MeasurableSet (goodEnd S) := by
  have h : Measurable fun q : (S05.MarkedD × Fld dWin) × (Node → ℝ) =>
      (((q.1.1.1, q.1.2), Function.update q.2 ([] : Node) (frac q.1.1)) : TreeSp) :=
    (measurable_fst.fst.fst.prodMk measurable_fst.snd).prodMk
      (measurable_upd.comp ((measurable_frac.comp measurable_fst.fst).prodMk measurable_snd))
  exact measurable_measure_prodMk_left (h hS) (measurableSet_singleton 0)

/-- Bad disks. -/
def badRoot (c : ℝ) (S : Set TreeSp) : Set S05.D := {d | gffLaw dWin (fun _ => c) {J | (d, J) ∈ (goodTree S)ᶜ} ≠ 0}

theorem measurable_badRoot (hS : MeasurableSet S) : MeasurableSet (badRoot c S) :=
  (measurable_measure_prodMk_left (measurable_goodTree hS).compl (measurableSet_singleton 0)).compl

/-- Good lengths. -/
def goodLen (c : ℝ) (S : Set TreeSp) : Set ℝ := {l | S05.K 2 l (badRoot c S) = 0}

theorem measurable_goodLen (hS : MeasurableSet S) : MeasurableSet (goodLen c S) := by
  have hK : Measurable (S05.K 2) := P101.measurable_K (Or.inr rfl)
  exact ((Measure.measurable_coe (measurable_badRoot hS)).comp hK) (measurableSet_singleton 0)

theorem ae_goodLen (hL : S04.L4_4_limit) (hS : MeasurableSet S) {ρ : Measure ℝ} (hρ : LengthLaw ρ) (h : treeMix ρ c S = 0) :
    ∀ᵐ l ∂ρ, l ∈ goodLen c S := by
  have := rootLaw_prob hL hρ
  have h1 : ∀ᵐ w ∂treeMix ρ c, w ∉ S := measure_eq_zero_iff_ae_notMem.1 h
  have h2 : ∀ᵐ x ∂rootMix ρ c, x ∈ goodTree S :=
    (Measure.ae_ae_of_ae_prod h1).mono fun x hx => measure_eq_zero_iff_ae_notMem.2 hx
  have h3 : ∀ᵐ d ∂ρ.bind (S05.K 2), d ∉ badRoot c S := by
    refine (Measure.ae_ae_of_ae_prod h2).mono fun d hd hn => hn ?_
    exact measure_eq_zero_iff_ae_notMem.2 (hd.mono fun J hJ hJ' => hJ' hJ)
  have hK : Measurable (S05.K 2) := P101.measurable_K (Or.inr rfl)
  have h4 := measure_eq_zero_iff_ae_notMem.2 h3
  have h5 : Measurable fun l => S05.K 2 l (badRoot c S) := (Measure.measurable_coe (measurable_badRoot hS)).comp hK
  rw [Measure.bind_apply (measurable_badRoot hS) hK.aemeasurable, lintegral_eq_zero_iff h5] at h4
  exact h4

theorem mem_goodEnd {y : S05.MarkedD × Fld dWin}
    (h : ∀ᵐ u ∂freshTreeUniforms, (((y.1.1, y.2), Function.update u ([] : Node) (frac y.1)) : TreeSp) ∉ S) : y ∈ goodEnd S :=
  measure_eq_zero_iff_ae_notMem.2 h

theorem measurable_fracRight (d : S05.D) : Measurable fun y : ℂ => frac (d, y) := measurable_frac.comp measurable_prodMk_left

theorem frac_right (d : S05.D) : (fun y : ℂ => frac (d, y)) = lengthTurn (d.1.2.2 : Measure ℂ) d.2 := rfl

theorem map_frac {d : S05.D} {l : ℝ} (hl : 0 < l) (hD : CircleLength (d.1.2.2 : Measure ℂ) l) (hx : d.2 ∈ boundaryCircle) :
    (lengthProbability (d.1.2.2 : Measure ℂ)).map (fun y : ℂ => frac (d, y)) = volume.restrict (Ioo (0 : ℝ) 1) := by
  rw [frac_right]
  exact P91.map_coord hl hD hx

/-- The fraction of a sampled target is uniform. -/
theorem ae_frac {d : S05.D} {l : ℝ} (hl : 0 < l) (hD : CircleLength (d.1.2.2 : Measure ℂ) l) (hx : d.2 ∈ boundaryCircle)
    {p : ℝ → Prop} (h : ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) 1), p r) :
    ∀ᵐ y ∂lengthProbability (d.1.2.2 : Measure ℂ), p (frac (d, y)) := by
  rw [← map_frac hl hD hx] at h
  exact ae_of_ae_map (measurable_fracRight d).aemeasurable h

/-- Good fractions, from a good tree. -/
theorem ends_good {d : S05.D} {l : ℝ} (hl : 0 < l) (hD : CircleLength (d.1.2.2 : Measure ℂ) l)
    (hx : d.2 ∈ boundaryCircle) {J : Fld dWin} (h : (d, J) ∈ goodTree S) :
    ∀ᵐ y ∂lengthProbability (d.1.2.2 : Measure ℂ), ((d, y), J) ∈ goodEnd S := by
  have h1 : ∀ᵐ u ∂freshTreeUniforms, (((d, J), u) : TreeSp) ∉ S := measure_eq_zero_iff_ae_notMem.1 h
  exact (ae_frac hl hD hx (fraction_first h1)).mono fun y hy => mem_goodEnd (y := ((d, y), J)) hy

/-- **Good lengths have good ends.** -/
theorem ends_null (hL : S04.L4_4_limit) (hS : MeasurableSet S) {l : ℝ} (hl : 0 < l) (hg : l ∈ goodLen c S) (j : ℕ) :
    ∀ᵐ D ∂S04.diskLaw 2 l, ∀ᵐ u ∂gffLaw dWin (fun _ => c), badEnds j (goodEnd S) (D, u) = 0 := by
  have hd := P101.disk_good hL (γ := 2) (Or.inr rfl) hl
  have h1 : ∀ᵐ d ∂S04.sampledRootLaw 2 l, ∀ᵐ J ∂gffLaw dWin (fun _ => c), (d, J) ∈ goodTree S := by
    refine (measure_eq_zero_iff_ae_notMem.1 (show S04.sampledRootLaw 2 l (badRoot c S) = 0 from hg)).mono fun d hn => ?_
    have h2 : gffLaw dWin (fun _ => c) {J | (d, J) ∈ (goodTree S)ᶜ} = 0 := not_not.1 hn
    exact (measure_eq_zero_iff_ae_notMem.1 h2).mono fun J hJ => not_not.1 hJ
  have h6 : ∀ᵐ D ∂diskLaw 2 l, ∀ᵐ x ∂lengthProbability (D.2.2 : Measure ℂ), ∀ᵐ J ∂gffLaw dWin (fun _ => c),
      ((D, x), J) ∈ goodTree S := by
    rw [P91.sampled_eq] at h1
    have hk : Measurable fun p : DiskState => (P91.lenOf id measurable_id p).map (Prod.mk p) := P91.measurable_graph _
    have h7 := Measure.ae_ae_of_ae_bind (m := diskLaw 2 l) hk.aemeasurable h1
    exact h7.mono fun D hD => ae_of_ae_map measurable_prodMk_left.aemeasurable hD
  filter_upwards [h6, hd] with D h8 h9
  have hpos : 0 < (D.2.2 : Measure ℂ) univ := by rw [h9.2.1]; exact ENNReal.ofReal_pos.2 hl
  have hs : seedLaw 0 (D.2.2 : Measure ℂ) = lengthProbability (D.2.2 : Measure ℂ) := by
    unfold seedLaw; exact ite_eq_left ⟨hpos, measure_lt_top _ _⟩
  have hp : IsProbabilityMeasure (lengthProbability (D.2.2 : Measure ℂ)) := P91.lengthProbability_prob hl h9
  have hB : MeasurableSet {q : ℂ × Fld dWin | ((D, q.1), q.2) ∈ goodTree S} :=
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd) (measurable_goodTree hS)
  have h10 := (Measure.ae_ae_comm hB).1 h8
  filter_upwards [h10] with J hJ
  have hC : MeasurableSet {q : ℂ × ℂ | (((D, q.1), q.2), J) ∈ (goodEnd S)ᶜ} :=
    (((measurable_const.prodMk measurable_fst).prodMk measurable_snd).prodMk measurable_const) (measurable_goodEnd hS).compl
  have h11 : ((seedLaw 0 (D.2.2 : Measure ℂ)).prod (seedLaw 0 (D.2.2 : Measure ℂ)))
      {q : ℂ × ℂ | (((D, q.1), q.2), J) ∈ (goodEnd S)ᶜ} = 0 := by
    rw [hs]
    refine (Measure.measure_prod_null hC).2 ?_
    filter_upwards [hJ, P91.lengthProbability_circle h9] with x a1 a2
    exact measure_eq_zero_iff_ae_notMem.2 ((ends_good (d := (D, x)) hl h9 a2 a1).mono fun y hy hn => hn hy)
  rw [← map_ends _ j, Measure.map_apply (measurable_ends j) hC] at h11
  exact h11

end CriticalFK.P231
