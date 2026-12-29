import CriticalFK.P46PatchDomination

/-! Countable localization in the finite dimensional space of sampled configurations. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P46
open P02 S01 ST2

theorem ae_of_open_patches {T Ω : Type} [TopologicalSpace T] [SecondCountableTopology T]
    [MeasurableSpace Ω] (P : Measure Ω) (read : Ω → T) (G : Set T) (E : Ω → Prop)
    (h : ∀ p ∈ G, ∃ N : Set T, IsOpen N ∧ p ∈ N ∧
      ∀ᵐ ω ∂P, read ω ∈ N → E ω) :
    ∀ᵐ ω ∂P, read ω ∈ G → E ω := by
  choose N hN hpN hE using fun p : G => h p p.2
  have hc : G ⊆ ⋃ p : G, N p := fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, hpN ⟨p, hp⟩⟩
  obtain ⟨r, hr, hcover⟩ := (HereditarilyLindelofSpace.isLindelof G).elim_countable_subcover N hN hc
  letI := hr.to_subtype
  have he : ∀ᵐ ω ∂P, ∀ p : r, read ω ∈ N p.1 → E ω :=
    ae_all_iff.mpr fun p => hE p.1
  filter_upwards [he] with ω hω hG
  obtain ⟨p, hp, hpN⟩ := mem_iUnion₂.mp (hcover hG)
  exact hω ⟨p, hp⟩ hpN

theorem good_chart_domination (h6 : S01.P2_6) (h28 : S01.L2_8)
    (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (M : MetricRule)
    (hM : LocalMetricSystem ξ D M) (hcov : FixedConformalCovariance M)
    (q : ℝ → ℝ) (hq : SmoothTranslationDensity q)
    {k : ℕ} (hk : 1 ≤ k) (a b : Fin 3 → Fin k)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (U V : Window) (hU : IsCompact (closure (points U)))
    (hV : IsCompact (closure (points V))) :
    ∀ᵐ xp ∂translatedFiniteLaw q k,
      GoodChartPair a b U V xp.2 → TranslatedDomination M a b U V xp := by
  apply ae_of_open_patches (translatedFiniteLaw q k) Prod.snd
    {p | GoodChartPair a b U V p} (TranslatedDomination M a b U V)
  intro p hp
  obtain ⟨A, B, W, hpA, hsep, hm⟩ := exists_chart_patch a b ha hb U V hU hV hp
  refine ⟨pi univ (fun i => points (A i)), isOpen_set_pi finite_univ (fun i _ => (A i).isOpen),
    (fun i _ => hpA i), ?_⟩
  have hne : (pi univ (fun i => closure (points (A i)))).Nonempty :=
    ⟨p, fun i _ => subset_closure (hpA i)⟩
  filter_upwards [patch_chart_domination h6 h28 ξ D M hM hcov q hq hk a b A B U V W
    hne hsep hm] with xp hxp hp
  exact hxp (fun i => hp i (mem_univ i))

theorem all_disk_domination (h6 : S01.P2_6) (h28 : S01.L2_8)
    (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (M : MetricRule)
    (hM : LocalMetricSystem ξ D M) (hcov : FixedConformalCovariance M)
    (q : ℝ → ℝ) (hq : SmoothTranslationDensity q) (k : ℕ) (hk : 1 ≤ k) :
    ∀ᵐ xp ∂translatedFiniteLaw q k,
      ∀ a b : Fin 3 → Fin k, Function.Injective a → Function.Injective b →
      ∀ r s : P02.RationalDisk,
      GoodChartPair a b (P02.diskWindow r) (P02.diskWindow s) xp.2 →
        TranslatedDomination M a b (P02.diskWindow r) (P02.diskWindow s) xp := by
  apply ae_all_iff.mpr
  intro a
  apply ae_all_iff.mpr
  intro b
  by_cases ha : Function.Injective a
  · by_cases hb : Function.Injective b
    · have hc (r : P02.RationalDisk) : IsCompact (closure (points (P02.diskWindow r))) :=
        (isCompact_closedBall (x := P02.diskCenter r) (r := (r.2.2 : ℝ))).of_isClosed_subset
          isClosed_closure (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
      have H := ae_all_iff.mpr fun r => ae_all_iff.mpr fun s =>
        good_chart_domination h6 h28 ξ D M hM hcov q hq hk a b ha hb
          (P02.diskWindow r) (P02.diskWindow s) (hc r) (hc s)
      filter_upwards [H] with xp hxp _ _
      exact hxp
    · exact ae_of_all _ fun _ _ h => (hb h).elim
  · exact ae_of_all _ fun _ h => (ha h).elim

end CriticalFK.P46
