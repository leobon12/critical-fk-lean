import CriticalFK.P986Fields

/-! Independent remaining pieces of the random-chart covariance argument. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P986
open CriticalFK.P25

/-- Fixed-chart covariance, including the common event for every compatible field.
Conjugate the closed half-plane embedding to the closed disk and use
`Lib.N30_1DiskEmbedding.exists_homeo_extending_disk` (as in `P626.inner_chart_extension`).
Apply `P38.s43_ae_node_conformalCompatible`, `P38.conformal_readout`, and
`P38.s43_nestingReader_heightShift`; finish with `P609.L_raw` and pullback injectivity. -/
def Gap1 : Prop := S43.U6_1a → ∀ (f : SphereMap), Gd f → ∀ c : ℝ,
  ∀ᵐ u ∂P460.zeroLaw, ChartGood f c u

/-- Ambient representatives for a fixed chart, almost surely in the GFF.
Use `Lib.N25_3Fin.exists_zero_field` for the zero extension from the bounded
chart image to `dWin`; identify its pullback law by Gaussian characters and
`Lib.N4_1.greenCov_subdomain_transport`. Add the constant `c` in the ambient disk.
The range event is null measurable by `nullMeasurable_hasRepresentative`.
No measurable choice and no random chart occur here. -/
def Gap2 : Prop := ∀ (f : SphereMap), Gd f → ∀ c : ℝ,
  ∀ᵐ u ∂P460.zeroLaw, ∃ E : Fld dWin, ambientPull f E = shift u c

/-- Joint measurability of the loop comparison for an ambient disk field.
Read variable windows and their layers with `P202.measurable_firstLayer` and
`P38.measurable_ambientState`; use the countable node reader of `P38ReadoutMeas`.
Chart images of compact sets are read on a countable dense set, including the
boundary by continuity. Express occurrence matching by equality of counting
measures, with multiplicities; do not quantify over uncountably many fields. -/
def Gap3 : Prop := S43.U6_1a → ∀ (Ω : Type) (_ : MeasurableSpace Ω)
  (F : Ω → SphereMap), (∀ ω, Gd (F ω)) →
  (∀ z ∈ H, Measurable fun ω => localCoord (F ω) z) → ∀ c : ℝ,
  MeasurableSet {q : Ω × Fld dWin × HField | AmbientGood (F q.1) c q.2.1 q.2.2}

theorem Gap3_of_plan (g1 : Gap1) (g2 : Gap2) (g3 : Gap3) : CriticalFK.P609.Gap3 := by
  intro h Ω mΩ P F hP hF hm c
  have := hP
  have hg := g3 h Ω mΩ F hF hm c
  have hb : MeasurableSet {q : (Ω × HField) × Fld dWin |
      ¬ AmbientGood (F q.1.1) c q.2 q.1.2} :=
    ((measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd)) hg).compl
  have hs : NullMeasurableSet
      {q : Ω × HField | ∀ E : Fld dWin, AmbientGood (F q.1) c E q.2}
      (P.prod P460.zeroLaw) := by
    convert (Pf.S18_N7m.nullMeasurableSet_proj (P.prod P460.zeroLaw) hb).compl using 1
    ext q
    simp only [mem_compl_iff, mem_ofPred_eq, not_exists, not_not]
  have ha : ∀ᵐ q ∂P.prod P460.zeroLaw, ∀ E : Fld dWin,
      AmbientGood (F q.1) c E q.2 := by
    apply ae_prod_of_nullMeasurable hs
    exact ae_of_all _ fun ω => (g1 h (F ω) (hF ω) c).mono fun u hu E => hu.ambient E
  have he : ∀ᵐ q ∂P.prod P460.zeroLaw, ∃ E : Fld dWin,
      ambientPull (F q.1) E = shift q.2 c := by
    apply ae_prod_of_nullMeasurable (nullMeasurable_hasRepresentative P F hF hm c)
    exact ae_of_all _ fun ω => g2 (F ω) (hF ω) c
  filter_upwards [he, ha] with q hq hgood
  intro W K hW hK
  obtain ⟨E, hE⟩ := hq
  have hrepr := representative_unique (hF q.1) hW hK hE
  rw [hrepr] at hK ⊢
  exact hgood E W hW hK

#print axioms Gap3_of_plan
end CriticalFK.P986
