import CriticalFK.S17StatementsComparison
import CriticalFK.P02ScalingGeometry
import Mathlib.Topology.Order.LiminfLimsup

noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P369
open S17

lemma protected_subsequence {Ω O W} {E : PassageData Ω O W} {ω : Ω}
    {r : ℕ → ℕ} {w : (n : ℕ) → W (r n)} {K : Set O} {x y : O}
    (h : Protected E ω r w K x y) {s : ℕ → ℕ} (hs : StrictMono s) :
    Protected E ω (r ∘ s) (fun n => w (s n)) K x y :=
  ⟨h.1.comp hs, h.2.1, h.2.2.1, h.2.2.2.1, fun n => h.2.2.2.2.1 (s n),
    h.2.2.2.2.2.1.comp hs.tendsto_atTop,
    h.2.2.2.2.2.2.1.comp hs.tendsto_atTop,
    fun V hV hKV => hs.tendsto_atTop.eventually (h.2.2.2.2.2.2.2 V hV hKV)⟩

lemma liminf_subsequence (f : ℕ → ℝ≥0∞) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ Tendsto (f ∘ s) atTop (𝓝 (liminf f atTop)) := by
  obtain ⟨s, hf, hs⟩ := exists_seq_tendsto_liminf (f := atTop) (u := f)
  obtain ⟨t, ht, hst⟩ := strictMono_subseq_of_tendsto_atTop hs
  exact ⟨s ∘ t, hst, hf.comp ht.tendsto_atTop⟩

lemma lowerAt_unbounded {Ω O W} {E : PassageData Ω O W} {ω : Ω}
    {d : P02.Distance O} {c : ℝ≥0} (h : LowerAt E d c ω)
    {r : ℕ → ℕ} {w : (n : ℕ) → W (r n)} {K : Set O} {x y : O}
    (hp : Protected E ω r w K x y) :
    (c : ℝ≥0∞) * d (x, y) ≤ liminf (fun n => E.cost ω (r n) (w n)) atTop := by
  by_cases htop : liminf (fun n => E.cost ω (r n) (w n)) atTop = ∞
  · simp [htop]
  obtain ⟨s, hs, ht⟩ := liminf_subsequence (fun n => E.cost ω (r n) (w n))
  obtain ⟨B, hB, _⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_top_iff_ne_top.mpr htop)
  have he := ht.eventually (gt_mem_nhds hB)
  have hh := h _ _ _ _ _ (protected_subsequence hp hs) B (he.mono fun _ hn => hn.le)
  exact hh.trans_eq ht.liminf_eq

lemma lowerAt_iff_budget {Ω O W} {E : PassageData Ω O W} {ω : Ω}
    {d : P02.Distance O} {c : ℝ≥0} :
    LowerAt E d c ω ↔ ∀ K : Set O, IsCompact K → ∀ x y,
      (c : ℝ≥0∞) * d (x, y) ≤ lowerProtectedBudget E ω K x y := by
  constructor
  · intro h K hK x y
    exact le_iInf fun r => le_iInf fun w => le_iInf fun hp => lowerAt_unbounded h hp
  · intro h r w K x y hp B hB
    exact (h K hp.2.1 x y).trans (iInf_le_of_le r (iInf_le_of_le w (iInf_le _ hp)))

lemma upperAt_iff_budget {Ω O W} {E : PassageData Ω O W} {ω : Ω}
    {d : P02.Distance O} {C : ℝ≥0} :
    UpperAt E d C ω ↔ ∀ γ : C(unitInterval, O), (∃ s t, γ s ≠ γ t) →
      P02.curveLength d γ < ∞ → ∀ p : PortInstruction O, StrictlyFollows p γ →
      upperPortBudget E ω p ≤ (C : ℝ≥0∞) * P02.curveLength d γ := by
  constructor
  · intro h γ hn hf p hp
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε hb
    apply limsup_le_of_le (by isBoundedDefault)
    filter_upwards [h γ hn hf p hp ε hε] with j hj
    obtain ⟨w, hw, hpw, hc⟩ := hj
    exact iInf_le_of_le w (iInf_le_of_le hw (iInf_le_of_le hpw hc))
  · intro h γ hn hf p hp ε hε
    have hb : (C : ℝ≥0∞) * P02.curveLength d γ < ∞ := ENNReal.mul_lt_top
      ENNReal.coe_lt_top hf
    have hε' : (0 : ℝ≥0∞) < ε := by exact_mod_cast hε
    have he := eventually_lt_of_limsup_lt
      ((h γ hn hf p hp).trans_lt (ENNReal.lt_add_right hb.ne hε'.ne'))
    filter_upwards [he] with j hj
    obtain ⟨w, hw⟩ := iInf_lt_iff.mp hj
    obtain ⟨ha, hw⟩ := iInf_lt_iff.mp hw
    obtain ⟨hf, hw⟩ := iInf_lt_iff.mp hw
    exact ⟨w, ha, hf, hw.le⟩

end CriticalFK.P369
