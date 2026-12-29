import CriticalFK.P582Equality
import CriticalFK.P582Nuisance
import CriticalFK.P417Sums
import CriticalFK.P419Levels
import CriticalFK.I01StatementsActual11

/-! L11.12 for one plan with any offset between the two ends (p.208). -/
noncomputable section
open MeasureTheory Function
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P582
open S22

variable {n e k w f H : ℕ} {p : IntegrationPlan n e k w f H} {r₀ κ : ℝ}

/-- The gain exponent of one tested window. -/
def gain (p : IntegrationPlan n e k w f H) (l θ : ℝ) (i : Fin w) : ℝ :=
  if (p.tests i).singular then θ else l * (p.tests i).bits.card

namespace Layout
variable {L : Layout p}

/-- One shell, with everything else fixed. -/
theorem shell_local (hv : p.Valid r₀ κ) {l θ A a M : ℝ} (i : Fin w)
    (hbit : ∀ (T D : ℝ) (m n : ℕ) (bits : Finset (Fin 2 × Fin 2)), r₀ ≤ T → 0 ≤ D →
      Lengths T bits m n → bits.card ∈ ({1, 2} : Finset ℕ) →
      (S21.rawIntegral m fun u => S21.rawIntegral n fun v =>
        if Surv bits (D + A * P421.scale (T / p.scales.R)) u v
        then momentWeight θ (D + (P419.osc u + P419.osc v)) (P421.scale T) else 0) ≤
      ENNReal.ofReal (M * (p.scales.R : ℝ) ^ (-l * bits.card)) *
        momentWeight θ D (P421.scale (T / p.scales.R)))
    (hsing : ∀ (T D : ℝ) (m n : ℕ), r₀ ≤ T → Lengths T ∅ m n → a * P421.scale T ≤ D →
      (S21.rawIntegral m fun u => S21.rawIntegral n fun v =>
        momentWeight θ (D + (P419.osc u + P419.osc v)) (P421.scale T)) ≤
      ENNReal.ofReal (M * (p.scales.R : ℝ) ^ (-θ)) * momentWeight θ D (P421.scale (T / p.scales.R)))
    (x : P419.Word H) (d : ℝ) (hd : 0 ≤ d) :
    (∫⋯∫⁻_L.right i ∪ L.left i, (fun y => if L.Test A a i d y then
      momentWeight θ (d + L.shell i y) (p.scales.P (p.tests i).level) else 0)
        ∂fun _ => stepLaw) x ≤
      ENNReal.ofReal (M * (p.scales.R : ℝ) ^ (-gain p l θ i)) *
        momentWeight θ d (p.scales.P ((p.tests i).level + 1)) := by
  have hw := L.isWin i
  obtain ⟨hJ, -, -, -, -, hcard⟩ := hv.2.2.2.2.2.2.1 i
  have hT : r₀ ≤ rad p i := (hv.2.1 _ (by omega)).1
  have hdis : Disjoint (L.right i) (L.left i) := Finset.disjoint_left.mpr fun m h1 h2 => by
    simp only [right, left, mem_moves] at h1 h2
    have := hw.h2; omega
  have hrr : p.scales.P ((p.tests i).level + 1) = P421.scale (rad p i / p.scales.R) := by
    rw [P419.scale_eq, P419.r_succ]
  have hR : (L.right i).card = L.wr i - L.cr i := card_moves hw.h4
  have hL : (L.left i).card = L.cl i - L.wl i :=
    card_moves (by have := hw.h2; have := hw.h3; have := hw.h4; omega)
  have hlen : Lengths (rad p i) (p.tests i).bits (L.right i).card (L.left i).card := by
    rw [hR, hL]; exact hw.len
  by_cases hs : (p.tests i).singular = true
  · have hg : gain p l θ i = θ := by simp [gain, hs]
    rw [hg]
    by_cases hD : a * p.scales.P (p.tests i).level ≤ d
    · simp only [Test, hs, ite_true, hD]
      refine le_trans (le_of_eq (lmarginal_two hdis (fun u v => momentWeight θ
        (d + (P419.osc u + P419.osc v)) (p.scales.P (p.tests i).level)) x)) ?_
      rw [hrr]
      refine hsing (rad p i) d _ _ hT ⟨hlen.1, ?_⟩ hD
      exact hlen.2.imp id fun h => ⟨h.1, by simp⟩
    · simp only [Test, hs, ite_true, hD, ite_false]
      simp [lmarginal]
  · have hg : gain p l θ i = l * (p.tests i).bits.card := by simp [gain, hs]
    rw [hg]
    simp only [Test, hs, Bool.false_eq_true, ite_false]
    refine le_trans (le_of_eq (lmarginal_two hdis (fun u v =>
      if Surv (p.tests i).bits (d + A * p.scales.P ((p.tests i).level + 1)) u v then
        momentWeight θ (d + (P419.osc u + P419.osc v)) (p.scales.P (p.tests i).level) else 0) x)) ?_
    rw [hrr, ← neg_mul]
    exact hbit (rad p i) d _ _ _ hT hd hlen (hcard (by simpa using hs))

/-- All tests together with the forced sizes, for fixed bins. -/
theorem tests_integral (hv : p.Valid r₀ κ) (h0 : 64 ≤ r₀) {θ A a : ℝ} (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) (G : Fin w → ℝ≥0∞)
    (hloc : ∀ i x d, 0 ≤ d → (∫⋯∫⁻_L.right i ∪ L.left i, (fun y => if L.Test A a i d y then
      momentWeight θ (d + L.shell i y) (p.scales.P (p.tests i).level) else 0)
        ∂fun _ => stepLaw) x ≤ G i * momentWeight θ d (p.scales.P ((p.tests i).level + 1)))
    (bin : Fin k × Fin 2 → ℕ) (F : P419.Word H → ℝ≥0∞)
    (hF : ∀ i, Free (L.right i ∪ L.left i) F) :
    (∫⁻ x, F x * ∏ i, (if L.Test A a i (L.bound bin i x) x then 1 else 0)
      ∂Measure.pi fun _ => stepLaw) ≤
    (∏ i, G i) * ∫⁻ x, F x * ∏ i, momentWeight θ (L.direct bin i x)
      (p.scales.P ((p.tests i).level + 1)) ∂Measure.pi fun _ => stepLaw := by
  have hinj : Injective p.forcedTime := hv.2.2.2.2.2.2.2.2.1
  have hrad (i : Fin w) : 0 < p.scales.P (p.tests i).level :=
    P421.scale_pos (T := rad p i) (by linarith [inn_large hv i, rad_ge hv h0 i])
  have hinn (i : Fin w) := inner_pos hv h0 i
  have hdisj (i : Fin w) (b : Item w k f) (h1 : b ≠ .inl i) (h2 : b ≠ .inr (.inl i)) :
      Disjoint (L.right i ∪ L.left i) (L.item b) :=
    Finset.disjoint_union_left.mpr ⟨item_disjoint (a := .inl i) hinj h1.symm,
      item_disjoint (a := .inr (.inl i)) hinj h2.symm⟩
  have hfree := forest stepLaw (below := L.below) (e := L.direct bin) (s := L.shell)
    (lvl := fun i => (p.tests i).level) hθ hθ1 (direct_nonneg bin) shell_nonneg
    (fun i j h => below_level hv h0 h) (below_trans' hv h0) (below_forest hv h0)
    (fun i => L.right i ∪ L.left i) (L.Test A a) (fun i => p.scales.P (p.tests i).level)
    (fun i => p.scales.P ((p.tests i).level + 1)) G hrad hinn ?_ ?_ ?_ ?_ hloc Finset.univ F hF
  · refine le_trans (lintegral_mono fun x => mul_le_mul' le_rfl ?_) hfree
    refine le_mul_of_one_le_right' (Finset.one_le_prod fun i _ => ?_)
    exact P420.weight_one_le (add_nonneg (coreSum_nonneg (direct_nonneg bin) shell_nonneg _ _ _)
      (shell_nonneg _ _)) (hrad i)
  · intro i j h
    have h1 := below_scale hv h0 h
    have h2 : 1 < rad p i := by linarith [inn_large hv i, rad_ge hv h0 i]
    have h3 := P421.scaleConstant_pos
    have h4 : 0 ≤ Real.log (rad p i) := Real.log_nonneg h2.le
    have h5 : Real.log (rad p i) ≤ Real.log (inn p j) := Real.log_le_log (by linarith) h1
    change P421.scaleConstant * rad p i * Real.log (rad p i) ≤
      P421.scaleConstant * inn p j * Real.log (inn p j)
    have h6 : 0 ≤ inn p j := by linarith
    gcongr
  · intro i j x y hxy
    have h1 := word_free (hdisj i (.inr (.inr (.inl j))) (by simp) (by simp)) x y hxy
    have h2 (t : Fin f) : x (p.forcedTime t) = y (p.forcedTime t) := hxy _ fun h =>
      Finset.disjoint_left.mp (hdisj i (.inr (.inr (.inr (.inr t)))) (by simp) (by simp)) h
        (Finset.mem_singleton_self _)
    change word (L.rest j) x = word (L.rest j) y at h1
    unfold direct
    rw [h1]
    simp only [h2]
  · intro i j hij x y hxy
    have h1 := word_free (hdisj i (.inl j) (by simpa using hij.symm) (by simp)) x y hxy
    have h2 := word_free (hdisj i (.inr (.inl j)) (by simp) (by simpa using hij.symm)) x y hxy
    change word (L.right j) x = word (L.right j) y at h1
    change word (L.left j) x = word (L.left j) y at h2
    unfold shell
    rw [h1, h2]
  · intro i j hij d x y hxy
    have h1 := word_free (hdisj i (.inl j) (by simpa using hij.symm) (by simp)) x y hxy
    have h2 := word_free (hdisj i (.inr (.inl j)) (by simp) (by simpa using hij.symm)) x y hxy
    change word (L.right j) x = word (L.right j) y at h1
    change word (L.left j) x = word (L.left j) y at h2
    unfold Test
    rw [h1, h2]

/-- The whole plan, before the constants are collected. -/
theorem plan_bound (L : Layout p) (hv : p.Valid r₀ κ) (h0 : 64 ≤ r₀) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    {θ β A a E C c K : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hC : 0 < C) (hE : 1 ≤ E)
    (henv : ∀ n : ℕ, 4 ≤ n → ∀ y k,
      S21.rawIntegral n (fun v => if P420.PairFits y k v then 1 else 0) ≤
        ∏ a : Fin 2, ENNReal.ofReal (E * (F10.chunkScale n)⁻¹ * ((2 : ℝ) ^ k a) ^ (-1 - β)))
    (hf : ∀ (s : S21.Scales) (i₀ i₁ : ℕ), 2 ≤ s.R → i₁ ≤ i₀ → r₀ ≤ s.r i₀ →
      κ * Real.log (s.r i₁) ≤ Real.log (s.r i₀) → forcedSizeMoment θ (s.P i₀) (s.P i₁) ≤
        ENNReal.ofReal ((s.r i₀)⁻¹ * C * Real.exp (-c * s.g * (i₀ - i₁ : ℕ))))
    (hK : ∀ T : ℝ, r₀ ≤ T → ∀ n : ℕ, (n : ℝ) ≤ 9 * T →
      S21.rawIntegral n (fun v => momentWeight θ (P419.osc v) (P421.scale T)) ≤ ENNReal.ofReal K)
    (G : Fin w → ℝ≥0∞)
    (hloc : ∀ i x d, 0 ≤ d → (∫⋯∫⁻_L.right i ∪ L.left i, (fun y => if L.Test A a i d y then
      momentWeight θ (d + L.shell i y) (p.scales.P (p.tests i).level) else 0)
        ∂fun _ => stepLaw) x ≤ G i * momentWeight θ d (p.scales.P ((p.tests i).level + 1)))
    (ρ : ℝ) :
    I01.shiftedMass p ρ A a ≤ ENNReal.ofReal (Real.exp (-p.profit)) *
      (∑' j : ℕ, ENNReal.ofReal (3 * E * ((2 : ℝ) ^ j) ^ (-β)) * chunkFactor θ j) ^ (k * 2) *
      ((∏ i, G i) * (ENNReal.ofReal K ^ w *
        (ENNReal.ofReal (2 * κ⁻¹ ^ θ * C) ^ f * p.forcedPayment θ c))) := by
  have hinj : Injective p.forcedTime := hv.2.2.2.2.2.2.2.2.1
  let F : P419.Word H → ℝ≥0∞ := fun x =>
    ∏ t, if p.scales.P (p.coarsest t) < |((x (p.forcedTime t)).2 : ℝ)| then 1 else 0
  let Φ (bin : Fin k × Fin 2 → ℕ) (x : P419.Word H) : ℝ≥0∞ :=
    F x * ∏ i, if L.Test A a i (L.bound bin i x) x then 1 else 0
  let Rows (bin : Fin k × Fin 2 → ℕ) (x : P419.Word H) : Prop :=
    L.InBins bin x ∧ ∀ i, |((p.matrix.mulVec (L.disp x)) i : ℝ) - L.rowShift ρ i x| ≤
      (p.equalities.row i).width
  let Z := ENNReal.ofReal K ^ w * (ENNReal.ofReal (2 * κ⁻¹ ^ θ * C) ^ f * p.forcedPayment θ c)
  have hchunk (l : Fin k) (b : Item w k f) (h : b ≠ .inr (.inr (.inr (.inl l)))) :
      Disjoint (L.chunk l) (L.item b) :=
    item_disjoint (a := .inr (.inr (.inr (.inl l)))) hinj h.symm
  have hforced (t : Fin f) {S : Finset (Fin H)} (h : Disjoint S {p.forcedTime t}) :
      p.forcedTime t ∉ S := fun h1 => Finset.disjoint_left.mp h h1 (Finset.mem_singleton_self _)
  have hΦ (bin) (l) : Free (L.chunk l) (Φ bin) := by
    intro x y hxy
    have h1 (t : Fin f) : x (p.forcedTime t) = y (p.forcedTime t) :=
      hxy _ (hforced t (hchunk l (.inr (.inr (.inr (.inr t)))) (by simp)))
    have h2 (i : Fin w) : word (L.rest i) x = word (L.rest i) y :=
      word_free (hchunk l (.inr (.inr (.inl i))) (by simp)) x y hxy
    have h3 (i : Fin w) : word (L.right i) x = word (L.right i) y :=
      word_free (hchunk l (.inl i) (by simp)) x y hxy
    have h4 (i : Fin w) : word (L.left i) x = word (L.left i) y :=
      word_free (hchunk l (.inr (.inl i)) (by simp)) x y hxy
    have hd (i : Fin w) : L.direct bin i x = L.direct bin i y := by
      unfold direct; rw [h2]; simp only [h1]
    have hs (i : Fin w) : L.shell i x = L.shell i y := by unfold shell; rw [h3, h4]
    have hb (i : Fin w) : L.bound bin i x = L.bound bin i y := by
      unfold bound coreSum; simp only [hd, hs]
    have hT (i : Fin w) (d : ℝ) : L.Test A a i d x = L.Test A a i d y := by
      unfold Test; rw [h3, h4]
    simp only [Φ, F, h1, hb, hT]
  have hcover (X : Fin H → S08.RawMove) : (I01.shiftedEvent p ρ A a).indicator 1 X ≤
      ∑' bin, Φ bin (shellEncoding X) * if Rows bin (shellEncoding X) then 1 else 0 := by
    by_cases hX : X ∈ I01.shiftedEvent p ρ A a
    swap
    · rw [Set.indicator_of_notMem hX]; exact bot_le
    have hX' := hX
    obtain ⟨h1, h2, h3⟩ := hX
    let bin : Fin k × Fin 2 → ℕ := fun l => P420.rangeBin (F10.chunkScale (L.chunk l.1).card)
      (F10.oscillation (shellCoordinate (word (L.chunk l.1) (shellEncoding X)) l.2 1))
    have hbin : L.InBins bin (shellEncoding X) := fun l b =>
      P420.rangeBin_spec (zero_lt_one.trans_le (chunkScale_ge l)) (P419.oscillation_nonneg _)
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum bin)
    have e1 : Rows bin (shellEncoding X) := ⟨hbin, fun i => by
      have := h1 i
      rwa [row_eq (L := L) hv ρ X i] at this⟩
    have e2 : F (shellEncoding X) = 1 := Finset.prod_eq_one fun t _ => ite_eq_left (h3 t)
    have e3 : (∏ i, if L.Test A a i (L.bound bin i (shellEncoding X)) (shellEncoding X)
        then (1 : ℝ≥0∞) else 0) = 1 :=
      Finset.prod_eq_one fun i _ => ite_eq_left (test_of_passes hv h0 hbin i (h2 i))
    rw [Set.indicator_of_mem hX', ite_eq_left e1]
    simp only [Φ, e2, e3, Pi.one_apply, mul_one]
  have hbound (bin : Fin k × Fin 2 → ℕ) :
      (∫⁻ x, Φ bin x * (if Rows bin x then 1 else 0) ∂Measure.pi fun _ => stepLaw) ≤
      ENNReal.ofReal (Real.exp (-p.profit)) * ((∏ l, ENNReal.ofReal
        (3 * E * ((2 : ℝ) ^ bin l) ^ (-β)) * chunkFactor θ (bin l)) * ((∏ i, G i) * Z)) := by
    refine (chunk_extract hv hE henv ρ bin (Φ bin) (hΦ bin)).trans ?_
    have h1 := tests_integral hv h0 hθ hθ1 G hloc bin F fun i x y hxy => by
      have h1 (t : Fin f) : x (p.forcedTime t) = y (p.forcedTime t) := hxy _ (hforced t
        (Finset.disjoint_union_left.mpr
          ⟨item_disjoint (L := L) (a := .inl i) (b := .inr (.inr (.inr (.inr t)))) hinj (by simp),
          item_disjoint (L := L) (a := .inr (.inl i)) (b := .inr (.inr (.inr (.inr t)))) hinj
            (by simp)⟩))
      simp only [F, h1]
    have h2 := nuisance (L := L) hv h0 hκ hκ1 hθ hθ1 hC hf hK bin
    calc
      _ ≤ ENNReal.ofReal (Real.exp (-p.profit)) * binWeight E β bin *
          ((∏ i, G i) * ((∏ l, chunkFactor θ (bin l)) * Z)) :=
        mul_le_mul' le_rfl (h1.trans (mul_le_mul' le_rfl h2))
      _ = _ := by
        rw [Finset.prod_mul_distrib, binWeight]
        ring
  have hlaw (g : P419.Word H → ℝ≥0∞) :
      (∫⁻ X, g (shellEncoding X) ∂S08.rawWordLaw S03.cStar S03.f S03.gTilde H) =
        ∫⁻ x, g x ∂Measure.pi fun _ => stepLaw := by
    rw [P419.wordLaw_lintegral, rawIntegral_pi]
  calc
    I01.shiftedMass p ρ A a = ∫⁻ X, (I01.shiftedEvent p ρ A a).indicator 1 X
        ∂S08.rawWordLaw S03.cStar S03.f S03.gTilde H :=
      (lintegral_indicator_one .of_discrete).symm
    _ ≤ ∫⁻ X, ∑' bin, Φ bin (shellEncoding X) * (if Rows bin (shellEncoding X) then 1 else 0)
        ∂S08.rawWordLaw S03.cStar S03.f S03.gTilde H := lintegral_mono hcover
    _ = ∑' bin, ∫⁻ x, Φ bin x * (if Rows bin x then 1 else 0)
        ∂Measure.pi fun _ => stepLaw := by
      rw [hlaw fun x => ∑' bin, Φ bin x * (if Rows bin x then 1 else 0)]
      exact lintegral_tsum fun _ => Measurable.of_discrete.aemeasurable
    _ ≤ _ := ENNReal.tsum_le_tsum hbound
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, P420.tsum_pi_prod
        (fun (_ : Fin k × Fin 2) (j : ℕ) =>
          ENNReal.ofReal (3 * E * ((2 : ℝ) ^ j) ^ (-β)) * chunkFactor θ j),
        Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, mul_assoc]

end Layout

theorem bins_finite {θ β E : ℝ} (hθ : 0 < θ) (hβ : θ < β) (hE : 0 ≤ E) :
    ∃ S : ℝ, 1 ≤ S ∧
      (∑' j : ℕ, ENNReal.ofReal (3 * E * ((2 : ℝ) ^ j) ^ (-β)) * chunkFactor θ j) ≤
        ENNReal.ofReal S := by
  have h := (P417.ShellBinSummation_of θ β ((18 : ℝ) ^ θ) hθ hβ (by positivity)).1
  have h2 := h.mul_left (3 * E)
  refine ⟨max 1 (∑' j : ℕ, 3 * E * (((2 : ℝ) ^ j) ^ (-β) * (1 + (18 : ℝ) ^ θ *
    ((2 : ℝ) ^ j) ^ θ))), le_max_left _ _, ?_⟩
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  rw [ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) h2]
  refine tsum_congr fun j => ?_
  rw [chunkFactor, ← ENNReal.ofReal_mul (by positivity), mul_assoc]

theorem le_exp_abs_log {x : ℝ} (hx : 0 < x) : x ≤ Real.exp (|Real.log x| + 1) := by
  calc x = Real.exp (Real.log x) := (Real.exp_log hx).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith [le_abs_self (Real.log x)])

theorem JointLaminarBound_shifted_of : CriticalFK.I01.JointLaminarBound_shifted := by
  intro l θ β A a κ hl hl2 hlθ hθβ hβ1 hA ha hκ hκ1
  have hθ : 0 < θ := by linarith
  have hθ1 : θ < 1 := by linarith
  have hβ : 0 < β := by linarith
  obtain ⟨M₁, hM₁, R₀, hR₀, H1⟩ := bits_bound hl hl2 hlθ hθ1 hA
  obtain ⟨M₂, hM₂, H2⟩ := singular_bound hθ hθ1 ha
  obtain ⟨K, hK, T₃, -, H3⟩ := ordinary_bound hθ hθ1 (show (0 : ℝ) < 9 by norm_num)
  obtain ⟨C, c, hC, hc, T₄, -, H4⟩ := P417.U11_5d_of θ κ hθ hθ1 hκ hκ1
  obtain ⟨E, hE, H5⟩ := P420.pair_bins_envelope β hβ hβ1
  obtain ⟨S, hS, H6⟩ := bins_finite hθ hθβ (zero_le_one.trans hE)
  let M := max M₁ M₂
  have hM : 0 < M := lt_max_of_lt_left hM₁
  let N : ℝ := 2 * κ⁻¹ ^ θ * C
  have hN : 0 < N := by positivity
  let Cs := |Real.log (M * K)| + 1
  let C₀ := 2 * (|Real.log S| + 1) + (|Real.log N| + 1)
  refine ⟨Cs, c, by positivity, hc, R₀, hR₀, fun R hR => ?_⟩
  obtain ⟨T₁, -, H1⟩ := H1 R hR
  obtain ⟨T₂, -, H2⟩ := H2 R (hR₀.trans hR)
  let r₀ := max 64 (max (max T₁ T₂) (max T₃ T₄))
  have h64 : 64 ≤ r₀ := le_max_left _ _
  have ht1 : T₁ ≤ r₀ := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have ht2 : T₂ ≤ r₀ := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have ht3 : T₃ ≤ r₀ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have ht4 : T₄ ≤ r₀ := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C₀, r₀, by positivity, by linarith, fun n e k w f H p ρ hpR hv => ?_⟩
  subst hpR
  obtain ⟨L⟩ := layout_exists hv h64
  have hRpos : (0 : ℝ) < p.scales.R := by
    exact_mod_cast (show 0 < p.scales.R by have := hv.1; omega)
  have hloc := fun i => Layout.shell_local (L := L) (A := A) (a := a) (M := M) (l := l) (θ := θ)
    hv i (fun T D m n bits hT hD hL hb => (H1 T D m n bits (ht1.trans hT) hD hL hb).trans (by
      gcongr; exact le_max_left _ _))
    (fun T D m n hT hL hD => (H2 T D m n (ht2.trans hT) hL hD).trans (by
      gcongr; exact le_max_right _ _))
  have hmain := L.plan_bound hv h64 hκ hκ1 hθ hθ1.le hC hE H5
    (fun s i j h1 h2 h3 h4 => H4 s i j h1 h2 (ht4.trans h3) h4)
    (fun T hT => H3 T (ht3.trans hT)) _ hloc ρ
  refine hmain.trans ?_
  have hG : (∏ i, ENNReal.ofReal (M * (p.scales.R : ℝ) ^ (-gain p l θ i))) *
      ENNReal.ofReal K ^ w ≤ ENNReal.ofReal (Real.exp (-p.shellProfit l θ + Cs * w)) := by
    have h1 : ENNReal.ofReal K ^ w = ∏ _i : Fin w, ENNReal.ofReal K := by simp
    rw [h1, ← Finset.prod_mul_distrib]
    calc
      _ ≤ ∏ i : Fin w, ENNReal.ofReal (Real.exp (-(p.scales.g * gain p l θ i) + Cs)) := by
        refine Finset.prod_le_prod fun i _ => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have h2 : (p.scales.R : ℝ) ^ (-gain p l θ i) =
            Real.exp (-(p.scales.g * gain p l θ i)) := by
          rw [Real.rpow_def_of_pos hRpos, S21.Scales.g]; ring_nf
        rw [Real.exp_add, h2]
        have h3 : M * K ≤ Real.exp Cs := le_exp_abs_log (by positivity)
        have h4 := (Real.exp_pos (-(p.scales.g * gain p l θ i))).le
        nlinarith [mul_le_mul_of_nonneg_left h3 h4]
      _ = _ := by
        rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum,
          Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
        congr 2
        simp [IntegrationPlan.shellProfit, gain, mul_comm]
  have hN' : (∑' j : ℕ, ENNReal.ofReal (3 * E * ((2 : ℝ) ^ j) ^ (-β)) * chunkFactor θ j) ^
      (k * 2) * ENNReal.ofReal N ^ f ≤ ENNReal.ofReal (Real.exp (C₀ * (k + f))) := by
    have hS0 : 0 < S := by linarith
    have h1 := le_exp_abs_log hS0
    have h2 := le_exp_abs_log hN
    calc
      _ ≤ ENNReal.ofReal S ^ (k * 2) * ENNReal.ofReal N ^ f := by gcongr
      _ = ENNReal.ofReal (S ^ (k * 2) * N ^ f) := by
        rw [← ENNReal.ofReal_pow hS0.le, ← ENNReal.ofReal_pow hN.le,
          ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ Real.exp (|Real.log S| + 1) ^ (k * 2) * Real.exp (|Real.log N| + 1) ^ f := by
            gcongr
          _ = Real.exp ((k * 2 : ℕ) * (|Real.log S| + 1) + f * (|Real.log N| + 1)) := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
          _ ≤ _ := by
            apply Real.exp_le_exp.mpr
            have h3 : 0 ≤ (k : ℝ) * (|Real.log N| + 1) := by positivity
            have h4 : 0 ≤ (f : ℝ) * (2 * (|Real.log S| + 1)) := by positivity
            simp only [C₀]
            push_cast
            nlinarith
  calc
    _ = ENNReal.ofReal (Real.exp (-p.profit)) *
        (((∏ i, ENNReal.ofReal (M * (p.scales.R : ℝ) ^ (-gain p l θ i))) *
          ENNReal.ofReal K ^ w) *
        ((∑' j : ℕ, ENNReal.ofReal (3 * E * ((2 : ℝ) ^ j) ^ (-β)) * chunkFactor θ j) ^
          (k * 2) * ENNReal.ofReal N ^ f)) * p.forcedPayment θ c := by
      simp only [N]; ring
    _ ≤ ENNReal.ofReal (Real.exp (-p.profit)) *
        (ENNReal.ofReal (Real.exp (-p.shellProfit l θ + Cs * w)) *
          ENNReal.ofReal (Real.exp (C₀ * (k + f)))) * p.forcedPayment θ c := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add, ← Real.exp_add]
      congr 3
      ring

example : CriticalFK.I01.JointLaminarBound_shifted := JointLaminarBound_shifted_of

#print axioms JointLaminarBound_shifted_of

end CriticalFK.P582
