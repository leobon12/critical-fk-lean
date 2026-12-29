import CriticalFK.P569Outputs
import CriticalFK.P569Cutoffs
import CriticalFK.P569Exit
import CriticalFK.P569Limit
import CriticalFK.P570Unique
import CriticalFK.P368Optima
import CriticalFK.I01StatementsOrdinaryShortcuts

/-! P569: one choice of errors and input restrictions, on which every visited shell is tiny and almost every output is a
change with controlled density. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P569
open I01

theorem codes_of_entry {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} {ξ : Ioi (0:ℝ)} {D : ST2.DGMetric} {η₀ : ℝ}
    {r : VisitErrors Ω} {N e : ℕ} (he : e ∈ (visitsWith x ξ D η₀ r).entries N) :
    (entryOf e).1 ∈ (modification x ξ D).2.codes N := by
  change e ∈ Finset.image _ _ at he
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 he
  rw [entryOf_encode]
  exact (Finset.mem_product.1 ha).1

/-- The finite upper factor as a nonnegative real. -/
def factor {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) : ℝ≥0 :=
  ((x.comparison ξ D).C 0).toNNReal

theorem factor_upper {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} {ξ : Ioi (0:ℝ)} {D : ST2.DGMetric}
    (h : (x.comparison ξ D).C 0 < ∞) :
    S17.Upper x.law (x.passage ξ.val 0) (x.metric ξ D) (factor x ξ D) :=
  (P368.U9_optima_of Ω _ _ x.law (x.passage ξ.val 0) (x.metric ξ D)).1 _
    (by rw [← ordinary_upperOptimum]; exact (ENNReal.coe_toNNReal h.ne).symm)

theorem shared (h6 : CriticalFK.I01.L9_6_actual) (hv : CriticalFK.I01.Visits_actual) (ha : CriticalFK.I01.U9_5a_actual) :
    ForGapExtractions (fun Ω _ _ x ξ D => ∀ η₀ : ℝ, 0 < η₀ → ∀ (M : ℝ),
      (∀ a s z, |((modification x ξ D).1.recipe a).placed s z| ≤ M) →
      ∀ (Q : ℝ → Prop), (∀ᶠ k in atTop, Q (level k)) → ∀ Λ₀ : ℝ, 0 < Λ₀ → ∃ r : VisitErrors Ω,
      ((∀ N, 0 ≤ r.1 N ∧ MeasurableSet (r.2 N)) ∧ Antitone r.1 ∧ Tendsto r.1 atTop (𝓝 0) ∧
        Tendsto (fun N => ordinaryProposalLaw x (r.2 N)ᶜ) atTop (𝓝 0)) ∧
      ∀ N, ∀ e ∈ (visitsWith x ξ D η₀ r).entries N,
        ∀ᵐ ω ∂(ordinaryProposalLaw x).restrict ((visitsWith x ξ D η₀ r).event ∩ (visitsWith x ξ D η₀ r).hit N e),
          ∃ θ : ℝ, 0 < θ ∧ r.1 N = Λ₀ * θ ∧ Q θ ∧ ω ∈ visitEvent x ξ D η₀ ∧
            Tiny x ξ D (visitWitness x ξ D η₀) θ (actualShell (entryOf e).1) ω.1.1 ∧
            ∀ᵐ ω' ∂visitTransport x ξ D e ω,
              Change x ξ D (factor x ξ D) M (actualShell (entryOf e).1) ω.1.1 ω'.1.1 ∧
              (ordinaryProposalLaw x).rnDeriv (modification x ξ D).1.reference ω ≤
                2 * (ordinaryProposalLaw x).rnDeriv (modification x ξ D).1.reference ω') := by
  intro ξ D hD Ω _ _ x hu h0 h1 hg η₀ hη₀ M hM Q hQ Λ₀ hΛ
  obtain ⟨hp, hs, he, he', hn, -, -, -, -⟩ := hv ξ D hD Ω x hu h0 h1 hg η₀ hη₀
  obtain ⟨hm, hc⟩ := h6 ξ D hD Ω x hu h0 h1 hg
  have hx := x.property.1
  set μ := ordinaryProposalLaw x.val with hμ
  set v := visitWitness x.val ξ D η₀ with hvdef
  have hC : (visitChoice x.val ξ D η₀).1 < upperReal x.val ξ D := by
    have := he'.trans_le (min_le_right _ _); linarith
  have hgd := (ha ξ D hD Ω x _ hs _ _ he hC).1.2
  have hA : 0 < v.A := hs.2.2.2.2.2.2.2.2.2.1
  obtain ⟨K₂, δ₀, δ₁, hR⟩ := exists_room hs
  set a := (modification x.val ξ D).2.rate with hadef
  have ha0 : 0 < a := hc.2.1
  let ρ : ℕ → ℝ := fun N => Real.exp (-a * N)
  have hρ : Tendsto ρ atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg (by linarith)
  -- the events with fixed level
  let A : ℕ → ℕ → Set (OrdinaryProposalSample Ω) := fun k n =>
    {ω | (Q (level k) ∧ level k < v.A / 4 ∧ 41 * ρ n ≤ δ₀) ∧
      (x.val.metric ξ D ω.1.1 ∈ metricGood K₂ δ₁ (level k) (ρ n) ∧ ω.1.1 ∈ areaGood x.val K₂ (level k) (ρ n))}
  have hdm : Measurable (x.val.metric ξ D) := P519.metric_measurable x.val hx.2.2.2.1 hx.2.2.2.2.1 hD
  have hfm : Measurable x.val.field := P519.field_measurable x.val hx.2.2.2.1 hx.2.2.2.2.1
  have hAm : ∀ k n, MeasurableSet (A k n) := fun k n =>
    (MeasurableSet.const _).inter (((metricGood_closed K₂ δ₁ _ _).measurableSet.preimage (hdm.comp measurable_fst.fst)).inter
      ((areaGood_measurable hfm K₂ _ _).preimage measurable_fst.fst))
  have h9 := P1437.sphere_area_input
  have hlen := P570.sample_ae hx (P546.length_metric h9 hx hD)
  have hae : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, ∀ᶠ n in atTop, ω ∈ A k n := by
    filter_upwards [hlen, P570.sample_ae hx (area_read h9 hx)] with ω a1 a2
    have h41 : Tendsto (fun n => 41 * ρ n) atTop (𝓝 0) := by simpa using hρ.const_mul 41
    filter_upwards [hQ, level_lim.eventually (gt_mem_nhds (show 0 < v.A / 4 by positivity)),
      metricGood_eventually a1 hR.compact hR.pos₁ hρ] with k k1 k2 k3
    filter_upwards [h41.eventually (gt_mem_nhds hR.pos₀), k3, areaGood_eventually a2 hR.compact hρ k] with n n1 n2 n3
    exact ⟨⟨k1, k2, n1.le⟩, n2, n3⟩
  obtain ⟨κ, hκ, hκ', hκA⟩ := diagonal hAm hae
  -- the density
  have hK₃ : MarkFree (Subtype.val '' K₂) := by
    refine ⟨hR.compact.image continuous_subtype_val, ?_, ?_⟩ <;>
    · rintro ⟨z, -, hz⟩
      have h2 : z.1 ∈ ({0, 1} : Set ℂ)ᶜ := chart_eq ▸ z.2
      rw [hz] at h2
      exact h2 (by simp)
  obtain ⟨G, hG, hG', hGd⟩ := hm.2.2.2.2.2.2 _ hK₃ a ha0
  let r : VisitErrors Ω := (fun N => Λ₀ * level (κ N), fun N => A (κ N) N ∩ G N)
  have hlevel : Antitone level := fun m n hmn => by
    unfold level
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  refine ⟨r, ⟨fun N => ⟨by have := level_pos (κ N); positivity, (hAm _ _).inter (hG N)⟩,
    fun m n hmn => mul_le_mul_of_nonneg_left (hlevel (hκ hmn)) hΛ.le, ?_, ?_⟩, ?_⟩
  · simpa using (level_lim.comp hκ').const_mul Λ₀
  · have h2 := hκA.add hG'
    rw [add_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) fun N => ?_
    change μ (A (κ N) N ∩ G N)ᶜ ≤ _
    rw [compl_inter]
    exact measure_union_le _ _
  · intro N e heN
    have hcode := codes_of_entry heN
    obtain ⟨-, -, hr0, hr1⟩ := hc.2.2.1 N _ hcode
    set c := (entryOf e).1
    set b := Fin.ofNat ((modification x.val ξ D).1.count + 1) (entryOf e).2
    have hS := (hm.2.2.2.1 c).1
    have hHm : MeasurableSet ((visitsWith x.val ξ D η₀ r).event ∩ (visitsWith x.val ξ D η₀ r).hit N e) :=
      (measurableCore_measurable _ _).inter ((measurableCore_measurable _ _).inter ((hAm _ _).inter (hG N)))
    have hch := (ae_restrict_iff' hS).1 (change_ae hx hD hm (factor_upper h1) hM c b hr0)
    have hden : ∀ᵐ ω ∂μ, ω ∈ G N ∩ (modification x.val ξ D).1.success x.val c →
        (actualShell c).center ∈ Subtype.val '' K₂ → ∀ᵐ ω' ∂(modification x.val ξ D).1.transport c b ω,
          μ.rnDeriv (modification x.val ξ D).1.reference ω ≤ 2 * μ.rnDeriv (modification x.val ξ D).1.reference ω' := by
      by_cases hcK : (actualShell c).center ∈ Subtype.val '' K₂
      · exact ((ae_restrict_iff' ((hG N).inter hS)).1 (hGd N c hcK hr0 hr1 b)).mono fun ω h h' _ => h h'
      · exact Eventually.of_forall fun ω _ h => absurd h hcK
    filter_upwards [ae_restrict_mem hHm, ae_restrict_of_ae hlen, ae_restrict_of_ae (P570.sample_ae hx hgd),
      ae_restrict_of_ae hch, ae_restrict_of_ae hden] with ω g1 g2 g3 g4 g5
    have hev : ω ∈ visitEvent x.val ξ D η₀ := measurableCore_subset _ _ g1.1
    obtain ⟨⟨⟨hsuc, -⟩, t, ht, hhole⟩, -⟩ : ω ∈ visitHit x.val ξ D η₀ (entryOf e).1 (entryOf e).2 :=
      measurableCore_subset _ _ g1.2.1
    obtain ⟨⟨⟨p1, p2, p3⟩, p4, p5⟩, hωG⟩ : ω ∈ A (κ N) N ∩ G N := g1.2.2
    obtain ⟨hgeo, hgK⟩ := g3 hev.1
    have hL : v.A ≤ (v.length (x.val.metric ξ D ω.1.1)).toReal := by
      have h2 : v.length (x.val.metric ξ D ω.1.1) < ENNReal.ofReal v.A₁ := hev.1.2.1
      exact (ENNReal.ofReal_le_iff_le_toReal (h2.trans ENNReal.ofReal_lt_top).ne).1 hev.1.1.le
    obtain ⟨htiny, hcK⟩ := tiny_of hs hR (level_pos (κ N)) p2 p3 g2 p4 p5 hr0 hr1 hgeo hgK hL ht hhole
    refine ⟨level (κ N), level_pos _, rfl, p1, hev, htiny, ?_⟩
    filter_upwards [g4 hsuc, g5 ⟨hωG, hsuc⟩ hcK] with ω' q1 q2 using ⟨q1, q2⟩

#print axioms shared
end CriticalFK.P569
