import CriticalFK.P1831Assemble
import CriticalFK.P1311Law

/-! P1831. The whole tree is settled as soon as, at large sizes, every continuous test of the finite tree is predicted by one
continuous test of the history (`Predict`). This is a statement about the finite laws only: no extraction, no placement, no
cells, no induction on addresses, and no `MarksNear`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1831
open I01 P704

/-- The finite tree in its own units. -/
def finiteTree (P : ℝ) (z : PalmSample) : S12.PrimaryInput := finitePrimary z P (pairAreaUnit P)

/-- Continuous tests of the finite tree are predicted by the history, for the laws μ j at the scales P j. -/
def Predict (μ : ℕ → Measure PalmSample) (P : ℕ → ℝ) : Prop :=
  ∀ g : S12.PrimaryInput → ℝ, Continuous g → (∀ v, 0 ≤ g v ∧ g v ≤ 1) → ∀ ε : ℝ, 0 < ε → ∃ G : History → ℝ, IsTest G ∧
    ∀ᶠ j in atTop, ((μ j).prod poolLaw) {q | ε < |g (finiteTree (P j) q.1) - G (history (P j) q.1 q.2)|} ≤ ENNReal.ofReal ε

/-- Random size. -/
def FreePredict : Prop := ∀ P : ℕ → ℝ, (∀ j, 0 < P j) → Tendsto P atTop atTop → Predict (fun j => pairLaw (P j)) P

/-- Exact size. -/
def UnitPredict : Prop := ∀ n : ℕ → ℕ, Tendsto n atTop atTop →
  Predict (fun j => exactPalmLaw (n j) (unitScale (n j))) (unitScale ∘ n)

section Use
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

theorem pooled_le (h : ∀ j, Measurable (x.primary.finite j)) [IsProbabilityMeasure x.primary.law] (j : ℕ) (S : Set (PalmSample × Pool)) :
    pooledLaw x {p | (x.primary.finite j p.1,p.2) ∈ S} ≤ ((x.primary.law.map (x.primary.finite j)).prod poolLaw) S := by
  have hf : Measurable (Prod.map (x.primary.finite j) (id : Pool → Pool)) := (h j).prodMap measurable_id
  have e : (x.primary.law.map (x.primary.finite j)).prod poolLaw = (pooledLaw x).map (Prod.map (x.primary.finite j) id) := by
    rw [pooledLaw, ← Measure.map_prod_map _ _ (h j) measurable_id, Measure.map_id]
  rw [e]
  exact Measure.le_map_apply hf.aemeasurable S

/-- A closed set of trees: approximate its indicator by a continuous test, the limit tree by the finite tree, and predict. -/
theorem settled_closed [IsProbabilityMeasure x.primary.law] (hf : ∀ j, Measurable (x.primary.finite j))
    (ht : Measurable fun ω => (x.primary.limit ω).tree)
    (hm : ∀ j, Measurable fun ω => finiteTree (x.primary.scale j) (x.primary.finite j ω))
    (hc : ∀ᵐ ω ∂x.primary.law, Tendsto (fun j => finiteTree (x.primary.scale j) (x.primary.finite j ω)) atTop
      (𝓝 (x.primary.limit ω).tree))
    (hp : Predict (fun j => x.primary.law.map (x.primary.finite j)) x.primary.scale) {F : Set S12.PrimaryInput} (hF : IsClosed F) :
    SettledSet x ((fun ω => (x.primary.limit ω).tree) ⁻¹' F) := by
  have := P1311.borel_input.1
  have := P1311.borel_input.2
  let μ := x.primary.law
  let t := fun ω => (x.primary.limit ω).tree
  let s := fun j ω => finiteTree (x.primary.scale j) (x.primary.finite j ω)
  intro ε hε
  have h3 : 0 < ε / 3 := by positivity
  let a (n : ℕ) (v : S12.PrimaryInput) : ℝ := (hF.apprSeq n v : ℝ)
  have ha (n : ℕ) : Continuous (a n) := NNReal.continuous_coe.comp (hF.apprSeq n).continuous
  have hb (n : ℕ) (v) : 0 ≤ a n v ∧ a n v ≤ 1 := ⟨NNReal.coe_nonneg _, by exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hF n v⟩
  -- the continuous test
  have h1 : TendstoInMeasure μ (fun n ω => a n (t ω)) atTop fun ω => F.indicator (fun _ => (1 : ℝ)) (t ω) := by
    refine tendstoInMeasure_of_tendsto_ae (fun n => ((ha n).measurable.comp ht).aestronglyMeasurable) (Eventually.of_forall fun ω => ?_)
    have h := (tendsto_pi_nhds.1 (HasOuterApproxClosed.tendsto_apprSeq hF)) (t ω)
    have := (NNReal.continuous_coe.tendsto _).comp h
    have e : ((F.indicator (fun _ => (1 : ℝ≥0)) (t ω) : ℝ≥0) : ℝ) = F.indicator (fun _ => (1 : ℝ)) (t ω) := by
      by_cases hω : t ω ∈ F <;> simp [hω]
    rw [← e]
    exact this
  obtain ⟨n, hn⟩ := ((tendstoInMeasure_iff_dist.1 h1 (ε / 3) h3).eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 h3))).exists
  -- the finite tree
  have h2 : TendstoInMeasure μ (fun j ω => a n (s j ω)) atTop fun ω => a n (t ω) :=
    tendstoInMeasure_of_tendsto_ae (fun j => ((ha n).measurable.comp (hm j)).aestronglyMeasurable)
      (hc.mono fun ω h => ((ha n).tendsto _).comp h)
  have h2' := (tendstoInMeasure_iff_dist.1 h2 (ε / 3) h3).eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 h3))
  obtain ⟨G, hG, hj⟩ := hp (a n) (ha n) (hb n) (ε / 3) h3
  refine ⟨fun _ => 0, fun _ => G, measurable_const, by simp, fun _ => hG, ?_⟩
  filter_upwards [h2', hj] with j b c
  have fstle (S : Set Ω) : pooledLaw x (Prod.fst ⁻¹' S) ≤ μ S := by
    have h := Measure.le_map_apply (μ := pooledLaw x) measurable_fst.aemeasurable S
    rwa [show (pooledLaw x).map Prod.fst = μ by rw [pooledLaw, Measure.map_fst_prod]; simp [μ]] at h
  have hs : {p : Ω × Pool | ε < |((fun ω => (x.primary.limit ω).tree) ⁻¹' F).indicator (fun _ => (1 : ℝ)) p.1 - G (historyAt x j p)|} ⊆
      Prod.fst ⁻¹' {ω | ε / 3 ≤ dist (a n (t ω)) (F.indicator (fun _ => (1 : ℝ)) (t ω))} ∪
      (Prod.fst ⁻¹' {ω | ε / 3 ≤ dist (a n (s j ω)) (a n (t ω))} ∪
        {p | (x.primary.finite j p.1,p.2) ∈ {q : PalmSample × Pool |
          ε / 3 < |a n (finiteTree (x.primary.scale j) q.1) - G (history (x.primary.scale j) q.1 q.2)|}}) := by
    intro p hp
    by_contra hcon
    simp only [mem_union, mem_preimage, mem_ofPred_eq, not_or, not_le, not_lt, Real.dist_eq] at hcon hp
    obtain ⟨u1, u2, u3⟩ := hcon
    have e : ((fun ω => (x.primary.limit ω).tree) ⁻¹' F).indicator (fun _ => (1 : ℝ)) p.1 = F.indicator (fun _ => (1 : ℝ)) (t p.1) := rfl
    rw [e] at hp
    have v1 := abs_lt.1 u1; have v2 := abs_lt.1 u2; have v3 := abs_le.1 u3
    have : |F.indicator (fun _ => (1 : ℝ)) (t p.1) - G (historyAt x j p)| ≤ ε :=
      abs_le.2 ⟨by simp only [historyAt, s] at *; linarith, by simp only [historyAt, s] at *; linarith⟩
    linarith
  refine (measure_mono hs).trans ((measure_union_le _ _).trans ((add_le_add ((fstle _).trans hn.le)
    ((measure_union_le _ _).trans (add_le_add ((fstle _).trans b.le) ((pooled_le hf j _).trans c)))).trans (le_of_eq ?_)))
  rw [← ENNReal.ofReal_add h3.le h3.le, ← ENNReal.ofReal_add h3.le (by positivity)]
  congr 1; ring

/-- **The tree is settled**, from the two statements on finite laws. -/
theorem settled_tree (hF : FreePredict) (hU : UnitPredict) (κ : SurfaceKind) (hx : IsSurface κ x) :
    Settled x fun ω => (x.primary.limit ω).tree := by
  have hpr : IsProbabilityMeasure x.primary.law := (P589.surface_core κ x hx).1
  have ht : Measurable fun ω => (x.primary.limit ω).tree := (P589.surface_core κ x hx).2.1.fst
  have key : (∀ j, Measurable (x.primary.finite j)) ∧ (∀ j, Measurable fun ω => finiteTree (x.primary.scale j) (x.primary.finite j ω)) ∧
      (∀ᵐ ω ∂x.primary.law, Tendsto (fun j => finiteTree (x.primary.scale j) (x.primary.finite j ω)) atTop (𝓝 (x.primary.limit ω).tree)) ∧
      Predict (fun j => x.primary.law.map (x.primary.finite j)) x.primary.scale := by
    cases κ with
    | free =>
      have h : IsPrimaryExtraction x.primary := hx.1.1.1
      refine ⟨fun j => (h.2.1 j).2.1, h.2.2.2.2.2.1.1.1, h.2.2.2.2.2.2.2.1.mono fun ω a => tendsto_pi_nhds.2 fun b => (a b).2.2.2, ?_⟩
      have := hF x.primary.scale (fun j => (h.2.1 j).1) h.1
      rwa [show (fun j => pairLaw (x.primary.scale j)) = fun j => x.primary.law.map (x.primary.finite j) from
        funext fun j => (h.2.1 j).2.2.symm] at this
    | unit n =>
      have h : IsUnitPrimaryExtraction n x.primary := hx.1
      refine ⟨fun j => (h.2.2.1 j).1, h.2.2.2.2.2.2.1.1.1, h.2.2.2.2.2.2.2.2.1.mono fun ω a => tendsto_pi_nhds.2 fun b => (a b).2.2.2, ?_⟩
      have := hU n h.1
      rwa [← h.2.1, show (fun j => exactPalmLaw (n j) (unitScale (n j))) = fun j => x.primary.law.map (x.primary.finite j) from
        funext fun j => by rw [(h.2.2.1 j).2, h.2.1]; rfl] at this
  obtain ⟨h1, h2, h3, h4⟩ := key
  have := P1311.borel_input.1
  rw [settled_iff]
  exact @measurable_of_isClosed _ _ _ _ _ (settledSpace x) _ fun F hC =>
    ⟨(ht hC.measurableSet).nullMeasurableSet, settled_closed h1 ht h2 h3 h4 hC⟩

end Use

section Assembly
variable (hf : FieldInputMeasurable) (hP : P8_5_surface) (hL : S16.L8_6) (hW : S10.P6_1) (hE : S03.E3_1a) (hE' : S03.E3_1b)
  (hC : S09.P5_16) (hA : S09.P5_17) (h1 : P704.Gap1) (h2 : P704.Gap2) (h3 : P704.Gap3) (h4 : P704.Gap4) (h5 : Gap5')
  (hF : FreePredict) (hU : UnitPredict) (h8 : P704.Gap8)
include hf hP hL hW hE hE' hC hA h1 h2 h3 h4 h5 hF hU h8

/-- The assembly of P704 without cells: Gap6 and Gap7 are replaced by the two predictions. -/
theorem fieldsDecide_predict : FieldsDecide' := by
  intro κ Ω _ x T hx hsh hT hl g hg _ K _
  obtain ⟨Ω', _, y, X, f⟩ := h8 κ Ω x T hx hsh hT hl
  obtain ⟨κ', hy, hys⟩ := f.surface
  obtain ⟨hn, hr⟩ := h3 hP κ' Ω' y hy hys
  obtain ⟨hc, hD⟩ := h2 hf hL hW κ Ω x hx
  exact decide_of_fresh hf hx hl f hn hr (h5 h4 hE hE' hC hA κ' Ω' y hy hn) (settled_tree hF hU κ' hy)
    (h1 κ' Ω' y hy).1 (h1 κ Ω x hx).2 hc hD g hg K

theorem U8_7c_predict : I01.U8_7c_actual := U8_7c_from' hf (fieldsDecide_predict hf hP hL hW hE hE' hC hA h1 h2 h3 h4 h5 hF hU h8)

theorem U8_7e_predict : I01.U8_7e_actual := U8_7e_from' hf (fieldsDecide_predict hf hP hL hW hE hE' hC hA h1 h2 h3 h4 h5 hF hU h8)

end Assembly

end CriticalFK.P1831
