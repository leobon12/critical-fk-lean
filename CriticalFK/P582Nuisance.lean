import CriticalFK.P582Domination
import CriticalFK.P417Forced

/-! What remains after the shells: each window keeps the range of its rest, each
chunk and each forced move is charged once, at its first enclosing core. -/
noncomputable section
open MeasureTheory Function
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P582
open S22

theorem prod_unique_le {ι : Type*} (s : Finset ι) (Q : ι → Prop) (g : ι → ℝ≥0∞) {c : ℝ≥0∞}
    (hc : 1 ≤ c) (hu : ∀ i j, Q i → Q j → i = j) (hg : ∀ i, Q i → g i ≤ c) :
    (∏ i ∈ s, if Q i then g i else 1) ≤ c := by
  by_cases h : ∃ i ∈ s, Q i
  · obtain ⟨i, hi, hQ⟩ := h
    rw [Finset.prod_eq_single i (fun j _ hj => ite_eq_right fun h => hj (hu _ _ h hQ))
      (fun h => absurd hi h), ite_eq_left hQ]
    exact hg i hQ
  · push Not at h
    rw [Finset.prod_eq_one fun i hi => ite_eq_right (h i hi)]
    exact hc

/-- The transmitted weight of one coordinate of one chunk. -/
def chunkFactor (θ : ℝ) (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1 + (18 : ℝ) ^ θ * ((2 : ℝ) ^ n) ^ θ)

theorem one_le_chunkFactor (θ : ℝ) (n : ℕ) : 1 ≤ chunkFactor θ n := by
  rw [chunkFactor, ENNReal.one_le_ofReal]
  have : 0 ≤ (18 : ℝ) ^ θ * ((2 : ℝ) ^ n) ^ θ := by positivity
  linarith

variable {n e k w f H : ℕ} {p : IntegrationPlan n e k w f H} {r₀ κ : ℝ}

theorem scale_nine {T s : ℝ} (hT : 9 ≤ T) (hs : 1 ≤ s) (h : s ≤ 9 * T) :
    P421.scale s ≤ 18 * P421.scale T := by
  have h1 : Real.log s ≤ 2 * Real.log T := by
    calc Real.log s ≤ Real.log (T * T) := Real.log_le_log (by linarith) (by nlinarith)
      _ = _ := by rw [Real.log_mul (by linarith) (by linarith)]; ring
  have h2 : 0 ≤ Real.log s := Real.log_nonneg hs
  have hc := P421.scaleConstant_pos
  unfold P421.scale
  calc P421.scaleConstant * s * Real.log s ≤ P421.scaleConstant * (9 * T) * (2 * Real.log T) := by
        gcongr
    _ = _ := by ring

namespace Layout
variable {L : Layout p}

theorem inner_pos (hv : p.Valid r₀ κ) (h0 : 64 ≤ r₀) (i : Fin w) :
    0 < p.scales.P ((p.tests i).level + 1) :=
  P421.scale_pos (T := inn p i) (by linarith [inn_large hv i])

theorem chunk_weight (hv : p.Valid r₀ κ) (h0 : 64 ≤ r₀) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (bin : Fin k × Fin 2 → ℕ) (l : Fin k) :
    (∏ i, if L.ownsChunk i l then
      momentWeight θ (L.amount bin l) (p.scales.P ((p.tests i).level + 1)) else 1) ≤
      ∏ b : Fin 2, chunkFactor θ (bin (l, b)) := by
  refine prod_unique_le _ _ _ (Finset.one_le_prod fun b _ => one_le_chunkFactor _ _)
    (fun i j => owner_chunk_unique l) fun i hi => ?_
  have hP := inner_pos hv h0 i
  have hr := inn_large hv i
  have ha1 := chunkScale_ge (L := L) l
  have ha : F10.chunkScale (L.chunk l).card ≤ 18 * p.scales.P ((p.tests i).level + 1) := by
    have h1 : ((L.chunk l).card : ℝ) ≤ 9 * inn p i := by
      refine le_trans ?_ (L.isWin i).coreLen
      rw [chunk_card]
      exact_mod_cast (by have := hi.1; omega)
    have h2 : (1 : ℝ) ≤ (L.chunk l).card := by
      rw [chunk_card]
      exact_mod_cast (by have := L.chunkLen l; omega)
    exact scale_nine (by linarith) h2 h1
  have h2 (b : Fin 2) : momentWeight θ
      ((2 : ℝ) ^ bin (l, b) * F10.chunkScale (L.chunk l).card)
      (p.scales.P ((p.tests i).level + 1)) ≤ chunkFactor θ (bin (l, b)) := by
    unfold momentWeight chunkFactor
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    have h3 : (2 : ℝ) ^ bin (l, b) * F10.chunkScale (L.chunk l).card /
        p.scales.P ((p.tests i).level + 1) ≤ 18 * 2 ^ bin (l, b) := by
      rw [div_le_iff₀ hP]
      calc _ ≤ (2 : ℝ) ^ bin (l, b) * (18 * p.scales.P ((p.tests i).level + 1)) := by gcongr
        _ = _ := by ring
    have h4 : 0 ≤ (2 : ℝ) ^ bin (l, b) * F10.chunkScale (L.chunk l).card /
        p.scales.P ((p.tests i).level + 1) := by positivity
    gcongr
  rw [Fin.prod_univ_two]
  refine le_trans ?_ (mul_le_mul' (h2 0) (h2 1))
  rw [amount, add_mul]
  exact P420.weight_add hθ.le hθ1 (by positivity) (by positivity) hP

theorem one_le_position (θ : ℝ) (t : Fin f) : 1 ≤ p.positionWeight θ t :=
  le_csSup (Set.Finite.bddAbove ((Set.finite_singleton _).union (Set.finite_range _))) (by simp)

theorem ratio_le_position (θ : ℝ) {i : Fin w} {t : Fin f} (h : L.ownsForced i t) :
    (p.scales.r (p.finest t) / inn p i) ^ θ ≤ p.positionWeight θ t := by
  have hm : (p.forcedTime t : ℤ) ∈ p.core i := ((L.isWin i).core _).mpr (by have := h.1; omega)
  refine le_csSup (Set.Finite.bddAbove ((Set.finite_singleton _).union (Set.finite_range _)))
    (.inr ⟨i, ?_⟩)
  dsimp only
  rw [ite_eq_left hm]

/-- The factor of a forced move, at its first enclosing core. -/
theorem forced_factor (hv : p.Valid r₀ κ) (h0 : 64 ≤ r₀) (hκ : 0 < κ) (hκ1 : κ ≤ 1) {θ : ℝ}
    (hθ : 0 < θ) (t : Fin f) {y : ℝ} (hy : 0 ≤ y) :
    (∏ i, if L.ownsForced i t then
      momentWeight θ y (p.scales.P ((p.tests i).level + 1)) else 1) ≤
      ENNReal.ofReal (2 * κ⁻¹ ^ θ * p.positionWeight θ t *
        (1 + y / p.scales.P (p.finest t)) ^ θ) := by
  have hfin := (hv.2.2.2.2.2.2.2.2.2 t).2.1
  have hrf := (hv.2.1 (p.finest t) (by omega)).1
  have hrf0 := hv.2.1 (p.finest t) (by omega)
  have hPf : 0 < p.scales.P (p.finest t) :=
    P421.scale_pos (T := p.scales.r (p.finest t)) (by linarith)
  have hpw := one_le_position (p := p) θ t
  have hk : 1 ≤ κ⁻¹ ^ θ := Real.one_le_rpow ((one_le_inv₀ hκ).mpr hκ1) hθ.le
  set u := y / p.scales.P (p.finest t) with hu
  have hu0 : 0 ≤ u := by positivity
  have h1u : 1 ≤ (1 + u) ^ θ := Real.one_le_rpow (by linarith) hθ.le
  have hkp : 1 ≤ κ⁻¹ ^ θ * p.positionWeight θ t := one_le_mul_of_one_le_of_one_le hk hpw
  refine prod_unique_le _ _ _ ?_ (fun i j => owner_forced_unique t) fun i hi => ?_
  · rw [ENNReal.one_le_ofReal]
    nlinarith [mul_le_mul hkp h1u zero_le_one (zero_le_one.trans hkp)]
  · unfold momentWeight
    apply ENNReal.ofReal_le_ofReal
    have hr := inn_large hv i
    have hP := inner_pos hv h0 i
    have hlog : 0 < Real.log (inn p i) := Real.log_pos (by linarith)
    have hT : 0 ≤ p.scales.T := by
      have h1 : 0 < inn p i := by linarith
      have h2 : (0 : ℝ) < p.scales.R := by
        exact_mod_cast (show 0 < p.scales.R by have := hv.1; omega)
      exact ((div_pos_iff_of_pos_right (pow_pos h2 _)).mp h1).le
    have hl1 : Real.log (p.scales.r (p.finest t)) ≤ κ⁻¹ * Real.log (inn p i) := by
      have h1 : Real.log (p.scales.r (p.finest t)) ≤ Real.log (p.scales.r 0) :=
        Real.log_le_log (by linarith) (P421.scale_antitone p.scales hv.1 hT (Nat.zero_le _))
      have h2 := (hv.2.1 ((p.tests i).level + 1)
        (by have := (hv.2.2.2.2.2.2.1 i).1; omega)).2
      rw [← div_eq_inv_mul, le_div_iff₀ hκ]
      nlinarith
    have hratio : p.scales.P (p.finest t) / p.scales.P ((p.tests i).level + 1) ≤
        κ⁻¹ * (p.scales.r (p.finest t) / inn p i) := by
      rw [div_le_iff₀ hP]
      have hr' : 0 < inn p i := by linarith
      have hc : (0 : ℝ) < 2 / Real.pi ^ 2 := by positivity
      calc p.scales.P (p.finest t) = 2 / Real.pi ^ 2 * p.scales.r (p.finest t) *
            Real.log (p.scales.r (p.finest t)) := rfl
        _ ≤ 2 / Real.pi ^ 2 * p.scales.r (p.finest t) * (κ⁻¹ * Real.log (inn p i)) :=
          mul_le_mul_of_nonneg_left hl1 (mul_nonneg hc.le (by linarith))
        _ = κ⁻¹ * (p.scales.r (p.finest t) / inn p i) *
            (2 / Real.pi ^ 2 * inn p i * Real.log (inn p i)) := by field_simp
    have hy' : y / p.scales.P ((p.tests i).level + 1) ≤
        u * (κ⁻¹ * (p.scales.r (p.finest t) / inn p i)) := by
      calc _ = u * (p.scales.P (p.finest t) / p.scales.P ((p.tests i).level + 1)) := by
            rw [hu]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hratio hu0
    have hq : 0 ≤ p.scales.r (p.finest t) / inn p i := div_nonneg (by linarith) (by linarith)
    have hpow : (y / p.scales.P ((p.tests i).level + 1)) ^ θ ≤
        u ^ θ * (κ⁻¹ ^ θ * p.positionWeight θ t) := by
      refine (Real.rpow_le_rpow (by positivity) hy' hθ.le).trans ?_
      rw [Real.mul_rpow hu0 (by positivity), Real.mul_rpow (by positivity) hq]
      gcongr
      exact ratio_le_position θ hi
    have h2u : u ^ θ ≤ (1 + u) ^ θ := Real.rpow_le_rpow hu0 (by linarith) hθ.le
    set M := κ⁻¹ ^ θ * p.positionWeight θ t with hM
    have h3 : u ^ θ * M ≤ (1 + u) ^ θ * M := mul_le_mul_of_nonneg_right h2u (by linarith)
    have h4 : 1 ≤ (1 + u) ^ θ * M := one_le_mul_of_one_le_of_one_le h1u hkp
    have h5 : 2 * κ⁻¹ ^ θ * p.positionWeight θ t * (1 + u) ^ θ = 2 * ((1 + u) ^ θ * M) := by
      rw [hM]; ring
    rw [h5]
    linarith

/-- One forced letter: its size and its transmitted weight. -/
def forcedTerm (L : Layout p) (θ : ℝ) (t : Fin f) (x : P419.Word H) : ℝ≥0∞ :=
  (if p.scales.P (p.coarsest t) < |((x (p.forcedTime t)).2 : ℝ)| then 1 else 0) *
    ∏ i, if L.ownsForced i t then momentWeight θ |((x (p.forcedTime t)).2 : ℝ)|
      (p.scales.P ((p.tests i).level + 1)) else 1

theorem forced_integral (hv : p.Valid r₀ κ) (h0 : 64 ≤ r₀) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    {θ C c : ℝ} (hθ : 0 < θ) (hC : 0 < C)
    (hf : ∀ (s : S21.Scales) (i₀ i₁ : ℕ), 2 ≤ s.R → i₁ ≤ i₀ → r₀ ≤ s.r i₀ →
      κ * Real.log (s.r i₁) ≤ Real.log (s.r i₀) → forcedSizeMoment θ (s.P i₀) (s.P i₁) ≤
        ENNReal.ofReal ((s.r i₀)⁻¹ * C * Real.exp (-c * s.g * (i₀ - i₁ : ℕ))))
    (t : Fin f) (x : P419.Word H) :
    (∫⋯∫⁻_{p.forcedTime t}, L.forcedTerm θ t ∂fun _ => stepLaw) x ≤
      ENNReal.ofReal (2 * κ⁻¹ ^ θ * C) * ENNReal.ofReal ((p.scales.r (p.finest t))⁻¹ *
        Real.exp (-c * p.scales.g * (p.finest t - p.coarsest t : ℕ)) *
          p.positionWeight θ t) := by
  obtain ⟨hco, hfi, -⟩ := hv.2.2.2.2.2.2.2.2.2 t
  have hrf := hv.2.1 (p.finest t) (by omega)
  have hpw := one_le_position (p := p) θ t
  have hrf0 : 0 < p.scales.r (p.finest t) := by linarith [hrf.1]
  have hT : 0 ≤ p.scales.T := by
    have h2 : (0 : ℝ) < p.scales.R := by
      exact_mod_cast (show 0 < p.scales.R by have := hv.1; omega)
    exact ((div_pos_iff_of_pos_right (pow_pos h2 _)).mp hrf0).le
  have hrc : p.scales.r (p.finest t) ≤ p.scales.r (p.coarsest t) :=
    P421.scale_antitone p.scales hv.1 hT hco
  have hlog : κ * Real.log (p.scales.r (p.coarsest t)) ≤ Real.log (p.scales.r (p.finest t)) := by
    refine le_trans ?_ hrf.2
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith)
      (P421.scale_antitone p.scales hv.1 hT (Nat.zero_le _))) hκ.le
  have hmom := hf p.scales (p.finest t) (p.coarsest t) (by have := hv.1; omega) hco hrf.1 hlog
  let D : ℝ := 2 * κ⁻¹ ^ θ * p.positionWeight θ t
  have hD : 0 ≤ D := by positivity
  have hPf : 0 < p.scales.P (p.finest t) :=
    P421.scale_pos (T := p.scales.r (p.finest t)) (by linarith [hrf.1])
  let φ : ℤ → ℝ≥0∞ := fun z => ENNReal.ofReal D *
    if p.scales.P (p.coarsest t) < |(z : ℝ)| then
      ENNReal.ofReal ((1 + |(z : ℝ)| / p.scales.P (p.finest t)) ^ θ) else 0
  have hpt (y : P419.Word H) : L.forcedTerm θ t y ≤ φ (y (p.forcedTime t)).2 := by
    unfold forcedTerm
    simp only [φ]
    split_ifs
    · rw [one_mul, ← ENNReal.ofReal_mul hD]
      exact forced_factor hv h0 hκ hκ1 hθ t (abs_nonneg _)
    · simp
  refine (lmarginal_mono (fun y => hpt y) x).trans ?_
  rw [lmarginal_singleton]
  simp only [update_self]
  rw [lintegral_countable', ENNReal.tsum_prod', tsum_fintype, Fin.sum_univ_two]
  have h2 : ∀ a : Fin 2, (∑' z : ℤ, φ z * stepLaw {(a, z)}) = (1 / 2 : ℝ≥0∞) *
      (ENNReal.ofReal D * forcedSizeMoment θ (p.scales.P (p.finest t))
        (p.scales.P (p.coarsest t))) := by
    intro a
    unfold forcedSizeMoment
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    rw [stepLaw_singleton, P419.stepWeight]
    simp only [φ]
    split_ifs <;> ring
  rw [h2, h2, ← add_mul, ENNReal.add_halves, one_mul]
  refine (mul_le_mul' le_rfl hmom).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul hD, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [D]
  ring

/-- All shells being integrated, the rests, chunks and forced moves factor. -/
theorem nuisance (hv : p.Valid r₀ κ) (h0 : 64 ≤ r₀) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    {θ C c K : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hC : 0 < C)
    (hf : ∀ (s : S21.Scales) (i₀ i₁ : ℕ), 2 ≤ s.R → i₁ ≤ i₀ → r₀ ≤ s.r i₀ →
      κ * Real.log (s.r i₁) ≤ Real.log (s.r i₀) → forcedSizeMoment θ (s.P i₀) (s.P i₁) ≤
        ENNReal.ofReal ((s.r i₀)⁻¹ * C * Real.exp (-c * s.g * (i₀ - i₁ : ℕ))))
    (hK : ∀ T : ℝ, r₀ ≤ T → ∀ n : ℕ, (n : ℝ) ≤ 9 * T →
      S21.rawIntegral n (fun v => momentWeight θ (P419.osc v) (P421.scale T)) ≤ ENNReal.ofReal K)
    (bin : Fin k × Fin 2 → ℕ) :
    (∫⁻ x, (∏ t, if p.scales.P (p.coarsest t) < |((x (p.forcedTime t)).2 : ℝ)| then 1 else 0) *
      ∏ i, momentWeight θ (L.direct bin i x) (p.scales.P ((p.tests i).level + 1))
        ∂Measure.pi fun _ => stepLaw) ≤
      (∏ l, chunkFactor θ (bin l)) * (ENNReal.ofReal K ^ w *
        (ENNReal.ofReal (2 * κ⁻¹ ^ θ * C) ^ f * p.forcedPayment θ c)) := by
  have hinj : Injective p.forcedTime := hv.2.2.2.2.2.2.2.2.1
  let P' : Fin w → ℝ := fun i => p.scales.P ((p.tests i).level + 1)
  have hP (i) : 0 < P' i := inner_pos hv h0 i
  let g : Fin w ⊕ Fin f → P419.Word H → ℝ≥0∞ := Sum.elim
    (fun i x => momentWeight θ (P419.osc (word (L.rest i) x)) (P' i))
    (fun t x => L.forcedTerm θ t x)
  let A : Fin w ⊕ Fin f → Finset (Fin H) := Sum.elim L.rest fun t => {p.forcedTime t}
  let cc : Fin w ⊕ Fin f → ℝ≥0∞ := Sum.elim (fun _ => ENNReal.ofReal K) fun t =>
    ENNReal.ofReal (2 * κ⁻¹ ^ θ * C) * ENNReal.ofReal ((p.scales.r (p.finest t))⁻¹ *
      Real.exp (-c * p.scales.g * (p.finest t - p.coarsest t : ℕ)) * p.positionWeight θ t)
  let it : Fin w ⊕ Fin f → Item w k f :=
    Sum.elim (fun i => .inr (.inr (.inl i))) fun t => .inr (.inr (.inr (.inr t)))
  have hit (a) : A a = L.item (it a) := by rcases a with i | t <;> rfl
  have hitinj : Injective it := by
    rintro (i | t) (j | u) h <;> simp_all [it]
  have hpt (x : P419.Word H) : (∏ t, if p.scales.P (p.coarsest t) <
      |((x (p.forcedTime t)).2 : ℝ)| then (1 : ℝ≥0∞) else 0) *
      ∏ i, momentWeight θ (L.direct bin i x) (P' i) ≤
      (∏ l, chunkFactor θ (bin l)) * ∏ a, g a x := by
    have h1 (i) : momentWeight θ (L.direct bin i x) (P' i) ≤
        momentWeight θ (P419.osc (word (L.rest i) x)) (P' i) *
        (∏ l, if L.ownsChunk i l then momentWeight θ (L.amount bin l) (P' i) else 1) *
        ∏ t, if L.ownsForced i t then momentWeight θ |((x (p.forcedTime t)).2 : ℝ)| (P' i)
          else 1 := by
      have e1 : ∀ l ∈ Finset.univ, 0 ≤ if L.ownsChunk i l then L.amount bin l else 0 := by
        intro l _; split_ifs
        · exact amount_nonneg _ _
        · exact le_rfl
      have e2 : ∀ t ∈ Finset.univ, 0 ≤ if L.ownsForced i t
          then |((x (p.forcedTime t)).2 : ℝ)| else 0 := by
        intro t _; split_ifs <;> positivity
      have hz (Q : Prop) (d : ℝ) : momentWeight θ (if Q then d else 0) (P' i) =
          if Q then momentWeight θ d (P' i) else 1 := by
        split_ifs
        · rfl
        · exact P420.weight_zero hθ
      unfold direct
      refine (P420.weight_add hθ.le hθ1 (add_nonneg (P419.osc_nonneg _) (Finset.sum_nonneg e1))
        (Finset.sum_nonneg e2) (hP i)).trans (mul_le_mul' ?_ ?_)
      · refine (P420.weight_add hθ.le hθ1 (P419.osc_nonneg _) (Finset.sum_nonneg e1)
          (hP i)).trans (mul_le_mul' le_rfl ?_)
        refine (P420.weight_sum _ _ hθ hθ1 e1 (hP i)).trans (le_of_eq ?_)
        exact Finset.prod_congr rfl fun l _ => hz _ _
      · refine (P420.weight_sum _ _ hθ hθ1 e2 (hP i)).trans (le_of_eq ?_)
        exact Finset.prod_congr rfl fun t _ => hz _ _
    have h2 : (∏ i, ∏ l, if L.ownsChunk i l then momentWeight θ (L.amount bin l) (P' i) else 1) ≤
        ∏ l, chunkFactor θ (bin l) := by
      rw [Finset.prod_comm, Fintype.prod_prod_type]
      exact Finset.prod_le_prod fun l _ => chunk_weight hv h0 hθ hθ1 bin l
    calc
      _ ≤ (∏ t, if p.scales.P (p.coarsest t) <
          |((x (p.forcedTime t)).2 : ℝ)| then (1 : ℝ≥0∞) else 0) * ∏ i, _ :=
        mul_le_mul' le_rfl (Finset.prod_le_prod fun i _ => h1 i)
      _ = (∏ i, ∏ l, if L.ownsChunk i l then momentWeight θ (L.amount bin l) (P' i) else 1) *
          ∏ a, g a x := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Fintype.prod_sum_type]
        simp only [g, Sum.elim_inl, Sum.elim_inr, forcedTerm]
        rw [Finset.prod_mul_distrib, Finset.prod_comm (s := (Finset.univ : Finset (Fin f)))]
        ring
      _ ≤ _ := mul_le_mul' h2 le_rfl
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul _ .of_discrete]
  refine mul_le_mul' le_rfl ?_
  have hmain := prod_le stepLaw Finset.univ A g cc (fun a _ b _ hab => ?_)
    (fun a _ x => ?_) (fun _ => 1) fun a _ => fun _ _ _ => rfl
  · simp only [one_mul, lintegral_one, measure_univ, mul_one] at hmain
    refine hmain.trans (le_of_eq ?_)
    rw [Fintype.prod_sum_type]
    simp only [cc, Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.prod_mul_distrib,
      Finset.card_univ, Fintype.card_fin]
    rfl
  · have hd : Disjoint (A a) (A b) := by
      rw [hit, hit]; exact item_disjoint hinj (hitinj.ne hab)
    intro x y hxy
    rcases b with j | u
    · simp only [g, Sum.elim_inl]
      have h1 : word (L.rest j) x = word (L.rest j) y := word_free hd x y hxy
      rw [h1]
    · simp only [g, Sum.elim_inr, forcedTerm]
      rw [hxy _ fun h => Finset.disjoint_left.mp hd h (Finset.mem_singleton_self _)]
  · rcases a with i | t
    · simp only [g, A, cc, Sum.elim_inl]
      rw [lmarginal_word (L.rest i) (fun v => momentWeight θ (P419.osc v) (P' i))]
      refine hK (inn p i) (inn_large hv i) _ (le_trans ?_ (L.isWin i).coreLen)
      rw [← card_moves (H := H) (p := L.cl i) (q := L.cr i)
        ((L.isWin i).h3.trans (L.isWin i).h4)]
      exact_mod_cast Finset.card_filter_le _ _
    · exact forced_integral hv h0 hκ hκ1 hθ hC hf t x

end Layout
end CriticalFK.P582
