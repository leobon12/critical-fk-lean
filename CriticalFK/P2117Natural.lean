import CriticalFK.P2117Count
import CriticalFK.P1684Final
import CriticalFK.P1629Relations
import CriticalFK.P551Stabilizes

/-! P2117: **the natural direction, for one surface** (`natural_ae`): at almost every sample, from some size on, every pair of interfaces is `Upright`, and it has a `Double` iff some common label does not stand at the number 0 of
the consumer. From `P1684.spread_of` (many common labels, or all at the number 0) and `P1684.nat_fair` (the natural values are those of finitely many formulas). It holds for sweeps too. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P2117
open I01 P965 P1514 P1683 P1684

theorem way_nat (k k' : ℕ) : decide (way k k' = -1) = nat k k' := by
  unfold way P866.sgn nat
  by_cases h : k = 0 <;> by_cases h' : k' = 0 <;> simp [h, h']

theorem way_nat' (k k' : ℕ) : decide (way k k' = 1) = !nat k k' := by
  unfold way P866.sgn nat
  by_cases h : k = 0 <;> by_cases h' : k' = 0 <;> simp [h, h']

section one
variable {S T : List (ℕ × ℕ)} {σ : ℤ}

theorem common_iff {b : ℕ} : b ∈ P1684.common S T ↔ ∃ d, Common S T d b := by
  rw [mem_common]
  constructor
  · rintro ⟨v,a,h1,h2⟩; exact ⟨a,v,a,b,h1,h2,rfl,rfl⟩
  · rintro ⟨_,v,a,b',h1,h2,rfl,h3⟩
    obtain rfl : b' = b := by exact_mod_cast h3
    exact ⟨v,a,h1,h2⟩

/-- All common labels at the number 0. -/
theorem zero_case (hσ : σ = 1 ∨ σ = -1) (h : ∀ d b, Common S T d b → b = 0) : Upright σ S T ∧ ¬ Double σ S T := by
  have hd : ¬ Double σ S T := by
    rintro ⟨d,b,d',b',h1,h2,h3,h4⟩
    obtain rfl := h _ _ h1
    obtain rfl := h _ _ h2
    refine h4 (Prod.ext ?_ rfl)
    rcases hσ with rfl | rfl <;> dsimp only <;> omega
  refine ⟨⟨?_,fun _ => hd⟩,hd⟩
  rw [values_card, values_card]
  refine (Finset.card_le_card (t := (transportValues S T (decide (σ = 1))).toFinset.image fun z => -z) fun z hz => ?_).trans Finset.card_image_le
  obtain ⟨d,b,h1,rfl⟩ := (mem_along hσ).1 (List.mem_toFinset.1 hz)
  refine Finset.mem_image.2 ⟨b + σ * d,List.mem_toFinset.2 ((mem_against hσ).2 ⟨d,b,h1,rfl⟩),?_⟩
  rw [h _ _ h1]; ring

/-- Many common labels, few natural values. -/
theorem many_case (hσ : σ = 1 ∨ σ = -1) {K : ℕ} (hV : (transportValues S T (decide (σ = -1))).length ≤ K) (hm : K * K < (P1684.common S T).card) :
    Upright σ S T ∧ Double σ S T := by
  choose! f hf using fun b (hb : b ∈ P1684.common S T) => common_iff.1 hb
  have h2 : (P1684.common S T).card ≤ (transportValues S T (decide (σ = -1))).length * (transportValues S T (decide (σ = 1))).length := by
    rw [values_card, values_card, ← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun b : ℕ => ((b : ℤ) - σ * f b,(b : ℤ) + σ * f b)) (fun b hb => ?_) fun b _ b' _ h => ?_
    · exact Finset.mem_product.2 ⟨List.mem_toFinset.2 ((mem_along hσ).2 ⟨_,_,hf b hb,rfl⟩),List.mem_toFinset.2 ((mem_against hσ).2 ⟨_,_,hf b hb,rfl⟩)⟩
    · have k1 := congrArg Prod.fst h
      have k2 := congrArg Prod.snd h
      dsimp only at k1 k2; omega
  have h3 : K < (transportValues S T (decide (σ = 1))).length := by
    by_contra h
    exact absurd (h2.trans (Nat.mul_le_mul hV (not_lt.1 h))) (not_le.2 hm)
  refine ⟨⟨hV.trans h3.le,fun h => absurd (h ▸ hV) (not_le.2 h3)⟩,?_⟩
  by_contra hd
  exact absurd ((against_le hσ hd).trans hV) (not_le.2 h3)
end one

/-- Upright, and `Double` is decided by the consumer numbers. -/
def Natural (σ : ℤ) (S T : List (ℕ × ℕ)) : Prop := Upright σ S T ∧ (Double σ S T ↔ ∃ d b, Common S T d b ∧ b ≠ 0)

/-- **One sample.** -/
theorem natural_of {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} (N : Nice c x P m) {i k i' k' : ℕ} (W : Wide x P c.key.requests m (lots c) i k i' k') :
    Natural (way k k') (chartInterface x P c.key.requests m (i,true,k)) (chartInterface x P c.key.requests m (i',false,k')) := by
  have hσ := way_or k k'
  by_cases h0 : ∀ d b, Common (chartInterface x P c.key.requests m (i,true,k)) (chartInterface x P c.key.requests m (i',false,k')) d b → b = 0
  · obtain ⟨h1,h2⟩ := zero_case hσ h0
    exact ⟨h1,iff_of_false h2 fun ⟨d,b,h3,h4⟩ => h4 (h0 d b h3)⟩
  · push Not at h0
    rcases W with W | W
    · have h1 : (transportValues (chartInterface x P c.key.requests m (i,true,k)) (chartInterface x P c.key.requests m (i',false,k')) (decide (way k k' = -1))).length ≤
          (box1 c.key.schema.first.length c.key.schema.chunks (rowd c)).card := by
        rw [values_card, way_nat]
        refine (Finset.card_le_card (t := vals c x P m) fun y hy => ?_).trans Finset.card_image_le
        obtain ⟨v,a,b,h1,h2,rfl⟩ := P1684.mem_values.1 (List.mem_toFinset.1 hy)
        rw [← iface] at h1 h2
        obtain ⟨f,e,h3,h4,-⟩ := nat_fair N h1 h2
        exact Finset.mem_image.2 ⟨e,h3,h4⟩
      obtain ⟨h2,h3⟩ := many_case hσ h1 (by unfold lots at W; omega)
      exact ⟨h2,iff_of_true h3 h0⟩
    · obtain ⟨d,b,h1,h2⟩ := h0
      obtain ⟨v,a,b',q1,q2,rfl,rfl⟩ := h1
      exact (h2 (by exact_mod_cast W b' (common_iff.2 ⟨a,v,a,b',q1,q2,rfl,rfl⟩))).elim

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}

/-- An admissible chart at a typical point has a code. -/
theorem code_ae (hT : S48.TreeExists) (hF : S48.FanTheorem) (hp : Extraction p) (hm : HasMosaicLimits p) (h : ℕ) :
    ∀ᵐ z ∂p.law.prod mosaicMarkLaw, eventuallyAdmissible p z.1 h z.2 → ∃ c : FiniteChartCode, c.key.requests = h ∧ ∀ᶠ j in atTop, c.Realized (p.finite j z.1) (p.scale j) z.2 := by
  filter_upwards [P964.Gap3_of hT hF Ω p hp hm h, P965.Gap4_of hT hF Ω p hp hm h []] with z h1 h2 ha
  obtain ⟨k,hk⟩ := h1 ha
  rcases h2 with ⟨-,t,ht⟩ | hn
  swap
  · obtain ⟨j,h3,h4⟩ := (Eventually.and ha hn).exists
    exact absurd h3 h4
  obtain ⟨j₀,hj₀⟩ := (hk.and ht).exists
  refine ⟨finiteChartCode (p.finite j₀ z.1) (p.scale j₀) h z.2 [],rfl,?_⟩
  filter_upwards [hk,ht,ha] with j h3 h4 h5
  exact ⟨h5,P551.code_eq_of_parts (h3.trans hj₀.1.symm) (h4.trans hj₀.2.symm)⟩

/-- **The natural direction at almost every sample.** -/
theorem natural_ae (hT : S48.TreeExists) (hF : S48.FanTheorem) (hp : Extraction p) (hm : HasMosaicLimits p) (h : ℕ) :
    ∀ᵐ z ∂p.law.prod mosaicMarkLaw, eventuallyAdmissible p z.1 h z.2 → ∀ i k i' k' : ℕ, ∀ᶠ j in atTop,
      Natural (way k k') (chartInterface (p.finite j z.1) (p.scale j) h z.2 (i,true,k)) (chartInterface (p.finite j z.1) (p.scale j) h z.2 (i',false,k')) := by
  have pr := (P1629.extr_of hp hm).prob
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have mt : Measurable fun ω => (p.limit ω).tree := by
    rcases hp with hp | ⟨n, hp⟩
    · exact hp.2.2.1.2.1
    · exact hp.2.2.2.1.2.1
  have hty := P1514.typical_ae hT hF hp hm
  have hty' : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, P1374.Base p z.1 ∧ ∀ A, P1160.Good (P1160.val (p.limit z.1) A) :=
    Measure.quasiMeasurePreserving_fst.ae hty
  filter_upwards [hty', P1160.quiet_ae mt (hty.mono fun ω h => h.2), P1338.good_ae hT hF hp hm h, code_ae hT hF hp hm h] with z a1 a2 a3 a4 ha i k i' k'
  obtain ⟨c,rfl,hR⟩ := a4 ha
  have H : P1514.Typ p z.1 z.2 c.key.requests := ⟨a1.1, a1.2, a2, ha.mono fun j hj => hj.2.1⟩
  filter_upwards [hR, P1514.sit_ev H, P1683.clean_ev H, P1684.spread_of (a3 ha) (lots c) i k i' k'] with j k1 k2 k3 k4
  exact natural_of (P1684.nice_of k1 k2 k3) k4

end CriticalFK.P2117
#print axioms CriticalFK.P2117.natural_ae
