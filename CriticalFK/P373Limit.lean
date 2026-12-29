import CriticalFK.P373Certificate
import CriticalFK.P373Walk
import CriticalFK.P366Lower

/-! P373: compactness of marked portions. The lower comparison holds for all whole-edge
portions at once, and a complete step contains a portion which pays the strict charge. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P373
open CriticalFK.S17

/-- Limits of points which enter every open neighborhood of a closed set lie in it. -/
theorem limit_mem {X : Type*} [MetricSpace X] {K : Set X} (hK : IsClosed K) {p : ℕ → X} {q : X}
    (hp : Tendsto p atTop (𝓝 q)) (h : ∀ V, IsOpen V → K ⊆ V → ∀ᶠ n in atTop, p n ∈ V) :
    q ∈ K := by
  by_contra hq
  obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.1 hK.isOpen_compl q hq
  have h1 := h (Metric.closedBall q (r / 2))ᶜ Metric.isClosed_closedBall.isOpen_compl
    fun z hz hz' => hr' (Metric.closedBall_subset_ball (half_lt_self hr) hz') hz
  obtain ⟨n, hn, hn'⟩ := (h1.and (hp.eventually (Metric.closedBall_mem_nhds q (half_pos hr)))).exists
  exact hn hn'

theorem le_of_eventually_loss {f : ℕ → ℝ} {l d : ℝ} (hf : Tendsto f atTop (𝓝 l))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, f n ≤ d + ε) : l ≤ d :=
  le_of_forall_pos_le_add fun ε hε => le_of_tendsto hf (h ε hε)

variable {Ω : Type} {O : Window} {W : ℕ → Type} {E : PassageData Ω O W} {ω : Ω}
  {D : P02.Distance O} {g : S15.ShellGeometry} {K : Set O}
  {u : ℕ → ℕ} {w : (j : ℕ) → W (u j)} {x y : O} {B : ℝ≥0}

theorem compact_nbhd {O : Window} {K : Set O} (hK : IsCompact K) :
    ∃ C : Set O, IsCompact C ∧ K ⊆ interior C := by
  have : LocallyCompactSpace O := O.2.locallyCompactSpace
  exact exists_compact_superset hK

theorem part_cost_le (hE : OrderedWalkLaws E) (hpu : E.PositiveUnits) {j : ℕ} {v : W j}
    (hv : E.available ω j v) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ E.edges ω j v) :
    E.cost ω j (E.part j v a b) ≤ E.cost ω j v := by
  have h := ((hE.1 ω j v hv).2.2.1 a b hab hb).2.1
  rw [PassageData.cost, PassageData.cost, h]
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (hpu j).le
  exact_mod_cast (Nat.sub_le b a).trans hb

/-- The lower comparison for all whole-edge portions of the walks at once. -/
theorem lower_uniform (hE : OrderedWalkLaws E) (hpu : E.PositiveUnits) {c : ℝ≥0}
    (hlow : LowerAt E D c ω) (hP : Protected E ω u w K x y)
    (hB : ∀ᶠ j in atTop, E.cost ω (u j) (w j) ≤ B) {η : ℝ≥0} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ a b, a ≤ b → b ≤ E.edges ω (u n) (w n) →
      (c : ℝ≥0∞) * D (E.vertex ω (u n) (w n) a, E.vertex ω (u n) (w n) b) ≤
        E.cost ω (u n) (E.part (u n) (w n) a b) + η := by
  by_contra hcon
  obtain ⟨hu, hK, -, -, hav, -, -, hV⟩ := hP
  obtain ⟨C, hC, hKC⟩ := compact_nbhd hK
  obtain ⟨φ, hφ, h⟩ := extraction_of_frequently_atTop ((not_eventually.1 hcon).and_eventually
    (hB.and (hV _ isOpen_interior hKC)))
  simp only [not_forall, not_le] at h
  choose hbad hcost hr using h
  choose a b hab hb hbad using hbad
  have L := fun n => (hE.1 ω _ _ (hav (φ n))).2.2.1 (a n) (b n) (hab n) (hb n)
  have hs : ∀ n, range (E.draw ω (u (φ n)) (E.part (u (φ n)) (w (φ n)) (a n) (b n))) ⊆
    range (E.draw ω (u (φ n)) (w (φ n))) := fun n => (L n).2.2.2.2
  let X : ℕ → O := fun n => E.vertex ω (u (φ n)) (w (φ n)) (a n)
  let Y : ℕ → O := fun n => E.vertex ω (u (φ n)) (w (φ n)) (b n)
  have hX : ∀ n, X n ∈ range (E.draw ω (u (φ n)) (w (φ n))) := fun n => hs n ⟨0, (L n).2.2.1⟩
  have hY : ∀ n, Y n ∈ range (E.draw ω (u (φ n)) (w (φ n))) := fun n => hs n ⟨1, (L n).2.2.2.1⟩
  obtain ⟨⟨x', y'⟩, -, ψ, hψ, hlim⟩ := (hC.prod hC).tendsto_subseq (x := fun n => (X n, Y n))
    fun n => ⟨interior_subset (hr n (hX n)), interior_subset (hr n (hY n))⟩
  have hφψ := hφ.comp hψ
  have hVV : ∀ V, IsOpen V → K ⊆ V → ∀ᶠ n in atTop,
      range (E.draw ω (u (φ (ψ n))) (w (φ (ψ n)))) ⊆ V := fun V h1 h2 =>
    hφψ.tendsto_atTop.eventually (hV V h1 h2)
  have hlx : Tendsto (X ∘ ψ) atTop (𝓝 x') := (continuous_fst.tendsto _).comp hlim
  have hly : Tendsto (Y ∘ ψ) atTop (𝓝 y') := (continuous_snd.tendsto _).comp hlim
  have hx' : x' ∈ K := limit_mem hK.isClosed hlx fun V h1 h2 =>
    (hVV V h1 h2).mono fun n h => h (hX _)
  have hy' : y' ∈ K := limit_mem hK.isClosed hly fun V h1 h2 =>
    (hVV V h1 h2).mono fun n h => h (hY _)
  let v : (n : ℕ) → W (u (φ (ψ n))) := fun n =>
    E.part (u (φ (ψ n))) (w (φ (ψ n))) (a (ψ n)) (b (ψ n))
  have hcv : ∀ n, E.cost ω (u (φ (ψ n))) (v n) ≤ B := fun n =>
    (part_cost_le hE hpu (hav _) (hab _) (hb _)).trans (hcost _)
  have hfin := hlow (fun n => u (φ (ψ n))) v K x' y'
    ⟨hu.comp hφψ, hK, hx', hy', fun n => (L _).1,
      hlx.congr fun n => (L _).2.2.1.symm, hly.congr fun n => (L _).2.2.2.1.symm,
      fun V h1 h2 => (hVV V h1 h2).mono fun n h => (hs _).trans h⟩ B (Eventually.of_forall hcv)
  set Λ := liminf (fun n => E.cost ω (u (φ (ψ n))) (v n)) atTop with hΛ
  have hΛB : Λ ≤ B := liminf_le_of_frequently_le' (Eventually.of_forall hcv).frequently
  have hΛt : Λ ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top hΛB
  have hη' : (η / 2 : ℝ≥0) ≠ 0 := (half_pos hη).ne'
  have hD : Tendsto (fun n => (c : ℝ≥0∞) * D (X (ψ n), Y (ψ n))) atTop
      (𝓝 ((c : ℝ≥0∞) * D (x', y'))) :=
    ENNReal.Tendsto.const_mul ((D.continuous.tendsto _).comp hlim) (Or.inr ENNReal.coe_ne_top)
  have e1 := hD.eventually_lt_const (hfin.trans_lt (ENNReal.lt_add_right hΛt
    (ENNReal.coe_ne_zero.2 hη')))
  obtain ⟨n, hn1, hn2⟩ : ∃ n, (c : ℝ≥0∞) * D (X (ψ n), Y (ψ n)) < Λ + (η / 2 : ℝ≥0) ∧
      Λ ≤ E.cost ω (u (φ (ψ n))) (v n) + (η / 2 : ℝ≥0) := by
    rcases eq_or_ne Λ 0 with h0 | h0
    · obtain ⟨n, hn⟩ := e1.exists
      exact ⟨n, hn, by rw [h0]; exact zero_le⟩
    · have e2 := eventually_lt_of_lt_liminf (hΛ ▸ ENNReal.sub_lt_self hΛt h0
        (ENNReal.coe_ne_zero.2 hη') :
          Λ - (η / 2 : ℝ≥0) < liminf (fun n => E.cost ω (u (φ (ψ n))) (v n)) atTop)
      obtain ⟨n, hn, hn'⟩ := (e1.and e2).exists
      exact ⟨n, hn, tsub_le_iff_right.1 hn'.le⟩
  have h3 := hbad (ψ n)
  have h4 : E.cost ω (u (φ (ψ n))) (v n) + η < E.cost ω (u (φ (ψ n))) (v n) +
      (η / 2 : ℝ≥0) + (η / 2 : ℝ≥0) := h3.trans (hn1.trans_le (add_le_add hn2 le_rfl))
  rw [add_assoc, ← ENNReal.coe_add, add_halves] at h4
  exact lt_irrefl _ h4

end CriticalFK.P373
