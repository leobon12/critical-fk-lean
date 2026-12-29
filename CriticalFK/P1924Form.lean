import CriticalFK.P1924Exact
import CriticalFK.P1924Runs

/-! P1924: `keyPart` is `unitWeight` times `gaussRatio` times powers of T and P with syntactic exponents times a product of factors
which converge. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1924
open I01 P1302 P1598 P1921

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- Exponents of T and P: they depend on the code only. -/
def expT (c : FiniteChartCode) : ℤ := (c.key.schema.sweeps : ℤ) - P1300.clockCuts c - (kids c).card
def expP (c : FiniteChartCode) : ℤ := (c.key.schema.chunks : ℤ) + ((rq c).filter isBr).length + c.key.marks.length -
  P1300.ringCuts c - 1 - (kids c).card - (srcs c).card - (tgts c).card

theorem exps_le (G : St c P m x) : expT c ≤ 0 ∧ expP c ≤ 0 := by
  have h1 := sweeps_le G
  have h2 := slices_le G
  have h3 := marks_le G.real
  rw [jumps_eq G] at h1 h2
  have h4 : clockMarks c = P1300.clockCuts c := rfl
  have h5 : ringMarks c = P1300.ringCuts c := rfl
  unfold expT expP
  constructor <;> omega

theorem powers_one {T P R : ℝ} (hT : 0 < T) (hP : 0 < P) (hR : 0 < R) {cc rc sw fi fr S J : ℕ} {eT eP : ℤ}
    (h1 : eT = sw - cc - J) (h2 : eP = fi - 2 * sw - rc - 1 - S - J) :
    T ^ cc * P ^ rc * (T ^ (-(sw:ℤ)) * P ^ (2 * (sw:ℤ) - fi) * R ^ (-(fr:ℤ))) * (T ^ eT * P ^ eP) * (P * P ^ S * (T * P) ^ J * R ^ fr) = 1 := by
  have e1 : T ^ cc * T ^ (-(sw:ℤ)) * T ^ eT * T ^ J = 1 := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hT.ne', ← zpow_add₀ hT.ne', ← zpow_add₀ hT.ne', h1,
      show (cc:ℤ) + -sw + (sw - cc - J) + J = 0 by ring, zpow_zero]
  have e2 : P ^ rc * P ^ (2 * (sw:ℤ) - fi) * P ^ eP * P * P ^ S * P ^ J = 1 := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hP.ne', ← zpow_add₀ hP.ne', ← zpow_add_one₀ hP.ne', ← zpow_add₀ hP.ne',
      ← zpow_add₀ hP.ne', h2, show (rc:ℤ) + (2 * sw - fi) + (fi - 2 * sw - rc - 1 - S - J) + 1 + S + J = 0 by ring, zpow_zero]
  have e3 : R ^ (-(fr:ℤ)) * R ^ fr = 1 := by rw [← zpow_natCast, ← zpow_add₀ hR.ne']; simp
  calc _ = (T ^ cc * T ^ (-(sw:ℤ)) * T ^ eT * T ^ J) * (P ^ rc * P ^ (2 * (sw:ℤ) - fi) * P ^ eP * P * P ^ S * P ^ J) *
        (R ^ (-(fr:ℤ)) * R ^ fr) := by rw [mul_pow]; ring
    _ = 1 := by rw [e1, e2, e3]; norm_num

/-- Weight of n runs with sum s. -/
def runW (h : Prop) (n s : ℕ) : ℝ := ((if h then (n + s).choose s else (n + s - 1).choose s : ℕ) : ℝ) * 2⁻¹ ^ (n + s)

theorem runW_eq (h : Prop) (n s : ℕ) : P1751.runsMass h n s = ENNReal.ofReal (runW h n s) := by
  unfold P1751.runsMass runW
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
  simp

def payR (c : FiniteChartCode) (a : S12.Address) (n : ℕ × ℕ × ℕ) : ℝ :=
  (if (a, 0) ∈ c.key.marks then (n.1 : ℝ)⁻¹ else 1) * (if readsTarget c a then (n.2.2 : ℝ)⁻¹ else 1) * (S03.f n.2.1 / S03.f n.1)

theorem pays_real (a : S12.Address) (n : ℕ × ℕ × ℕ) : (pays c a n).toReal = payR c a n := by
  have h : 0 ≤ S03.f n.2.1 / S03.f n.1 := div_nonneg (f_pos _).le (f_pos _).le
  unfold pays payR
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal h]
  split_ifs <;> simp

def headK (c : FiniteChartCode) : ℝ := if ∃ j, c.chunkRetained j ∧ P1751.IsHead c j.val then 2 else 1

theorem keyBias_nonneg (k : RawChartKey c) : 0 ≤ P1402.keyBias c k := Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem head_real (k : RawChartKey c) : (if ∃ j, c.chunkRetained j ∧ P1751.IsHead c j.val then
    2 * ENNReal.ofReal (P1402.keyBias c k) else 1 : ℝ≥0∞).toReal = headK c * P1402.keyBias c k := by
  unfold headK
  split_ifs with h
  · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (keyBias_nonneg k)]; rfl
  · rw [bias_one h]; simp

/-- Words, runs and fillings of the key. -/
def words (c : FiniteChartCode) (k : RawChartKey c) : ℝ≥0∞ := (∏ b, P1300.blockWords (k.1 b)) * P1300.nuisanceWords k.2

theorem disk_ne_top (d : Option ℕ) (D : S08.Filling) : S13.terminalAtomMass d D ≠ ⊤ := by
  unfold S13.terminalAtomMass
  split_ifs
  · have h := ENNReal.le_tsum (f := fun D => S13.terminalAtomMass (some D.1) D) D
    have h1 : S13.terminalAtomMass (some D.1) D ≤ 1 := by
      rw [← P529.terminal_mass_sum D.1]; exact ENNReal.le_tsum (f := fun E => S13.terminalAtomMass (some D.1) E) D
    unfold S13.terminalAtomMass at h1
    rw [ite_eq_left rfl] at h1
    exact (h1.trans_lt ENNReal.one_lt_top).ne
  · exact ENNReal.zero_ne_top

theorem list_ne_top {α : Type*} (l : List α) {F : α → ℝ≥0∞} (h : ∀ a, F a ≠ ⊤) : (l.map F).prod ≠ ⊤ := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.prod_cons]; exact ENNReal.mul_ne_top (h a) ih

theorem words_ne_top (hc : c.Separable) (hx : c.Realized x P m) : words c (rawChartKey c x P m) ≠ ⊤ := by
  have hw : words c (rawChartKey c x P m) =
      (∏ i ∈ Finset.range c.key.schema.sweeps, sweepVal c x P m i) * (∏ j, chunkVal c x P m j) *
        ∏ i ∈ Finset.range (rq c).length, termVal c x P m i := env_words hc hc.2.2.1.2 hx
  rw [hw]
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.prod_ne_top fun i _ => ?_) (ENNReal.prod_ne_top fun j _ => ?_))
    (ENNReal.prod_ne_top fun q _ => ?_)
  · unfold sweepVal
    split_ifs
    · exact list_ne_top _ fun z => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (disk_ne_top _ _)
    · exact list_ne_top _ fun z => ENNReal.ofReal_ne_top
  · unfold chunkVal
    split_ifs
    · refine list_ne_top _ fun n => ?_
      unfold S13.geometricRunMass S03.geometricMass
      finiteness
    · exact ENNReal.one_ne_top
  · unfold termVal
    split_ifs
    · exact disk_ne_top _ _
    · exact ENNReal.one_ne_top

/-- The runs of a slice: number and sum. -/
def nn (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (i : P1299.Nuis c) : ℕ := (actualChunkRuns x P c.key.requests m i.1.val).length
def ss (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (i : P1299.Nuis c) : ℕ := (actualChunkRuns x P c.key.requests m i.1.val).sum

theorem keyPart_real (G : St c P m x) (hb : 0 < palmBlue x) : (P1751.keyPart c P m x).toReal =
    perimeterDensity P (perim x [] 0) * (headK c * P1402.keyBias c (rawChartKey c x P m)) *
      (∏ i : P1299.Nuis c, runW (P1751.IsHead c i.1.val) (nn c x P m i) (ss c x P m i)) *
      ((∏ a ∈ (callers c).toFinset, payR c a (three c x P m a)) * ∏ b ∈ kids c, S03.cStar⁻¹ ^ 2 * S03.f (perim x b 0)) *
      (words c (rawChartKey c x P m)).toReal := by
  have h1 : (∏ j, if c.chunkRetained j then (1:ℝ≥0∞) else P1751.runsMass (P1751.IsHead c j.val)
      (actualChunkRuns x P c.key.requests m j.val).length (actualChunkRuns x P c.key.requests m j.val).sum) =
      ∏ i : P1299.Nuis c, P1751.runsMass (P1751.IsHead c i.1.val) (nn c x P m i) (ss c x P m i) := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
    exact (Finset.prod_subtype _ (p := fun j => ¬ c.chunkRetained j) (by simp) fun j => P1751.runsMass (P1751.IsHead c j.val)
      (actualChunkRuns x P c.key.requests m j.val).length (actualChunkRuns x P c.key.requests m j.val).sum)
  have h2 : 0 ≤ perimeterDensity P (palmBlue x) := by
    unfold perimeterDensity
    split_ifs with h
    · have := h.1; positivity
    · exact le_rfl
  have hr : ∀ h n s, 0 ≤ runW h n s := fun h n s => by unfold runW; positivity
  have hf : ∀ p, 0 ≤ S03.cStar⁻¹ ^ 2 * S03.f p := fun p => mul_nonneg (by positivity) (f_pos p).le
  unfold P1751.keyPart
  rw [h1, frames_eq G, (blue_root G hb).2]
  change (_ * words c _).toReal = _
  simp only [ENNReal.toReal_mul, ENNReal.toReal_prod, head_real, ENNReal.toReal_ofReal h2, runW_eq, ENNReal.toReal_ofReal (hr _ _ _),
    pays_real, ENNReal.toReal_ofReal (hf _)]

theorem keyPart_ne_top (hc : c.Separable) (G : St c P m x)
    (h : ∀ a ∈ callers c, (three c x P m a).1 ≠ 0 ∧ (three c x P m a).2.2 ≠ 0) : P1751.keyPart c P m x ≠ ∞ := by
  unfold P1751.keyPart
  rw [frames_eq G]
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_) ?_)
    (ENNReal.mul_ne_top ?_ ?_)) (words_ne_top hc G.real)
  · split_ifs
    · exact ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
    · exact ENNReal.one_ne_top
  · refine ENNReal.prod_ne_top fun j _ => ?_
    split_ifs
    · exact ENNReal.one_ne_top
    · rw [runW_eq]; exact ENNReal.ofReal_ne_top
  · refine ENNReal.prod_ne_top fun a ha => ?_
    obtain ⟨h1, h2⟩ := h a (List.mem_toFinset.1 ha)
    unfold pays
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ?_) ENNReal.ofReal_ne_top <;> split_ifs <;> simp [h1, h2]
  · exact ENNReal.prod_ne_top fun b _ => ENNReal.ofReal_ne_top

/-- The convergent factors. -/
def run' (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (i : P1299.Nuis c) : ℝ :=
  runW (P1751.IsHead c i.1.val) (nn c x P m i) (ss c x P m i) * Real.sqrt P /
    bell ((nn c x P m i : ℝ) / P) (((ss c x P m i : ℝ) - nn c x P m i) / Real.sqrt P)
def pay' (c : FiniteChartCode) (P : ℝ) (a : S12.Address) (n : ℕ × ℕ × ℕ) : ℝ :=
  (if (a, 0) ∈ c.key.marks then ((n.1 : ℝ) / P)⁻¹ else 1) * (if readsTarget c a then ((n.2.2 : ℝ) / P)⁻¹ else 1) * (S03.f n.2.1 / S03.f n.1)
def cut' (P : ℝ) (n : ℕ) : ℝ := F05.peelingTime P * P * (S03.cStar⁻¹ ^ 2 * S03.f n)

def rest' (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : ℝ :=
  P * perimeterDensity P (perim x [] 0) * headK c * (∏ i, run' c x P m i) *
    (∏ a ∈ (callers c).toFinset, pay' c P a (three c x P m a)) * ∏ b ∈ kids c, cut' P (perim x b 0)

theorem bell_prod (s z : P1299.Nuis c → ℝ) : ∏ i, bell (s i) (z i) = P1299.std z * P1299.gaussRatio s z := by
  unfold P1299.std P1299.gaussRatio
  rw [← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold bell
  rw [← mul_div_assoc, ← Real.exp_add]
  congr 2; ring

theorem pay_prod (hP : 0 < P) (g : S12.Address → ℕ × ℕ × ℕ) : ∏ a ∈ (callers c).toFinset, pay' c P a (g a) =
    P ^ ((srcs c).card + (tgts c).card) * ∏ a ∈ (callers c).toFinset, payR c a (g a) := by
  have h : ∀ a, pay' c P a (g a) = ((if (a, 0) ∈ c.key.marks then P else 1) * (if readsTarget c a then P else 1)) * payR c a (g a) := by
    intro a
    unfold pay' payR
    split_ifs <;> simp only [div_eq_mul_inv, mul_inv, inv_inv] <;> ring
  rw [Finset.prod_congr rfl fun a _ => h a, Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Finset.prod_filter, ← Finset.prod_filter,
    Finset.prod_const, Finset.prod_const, pow_add]
  rfl

/-- **The exact form.** -/
theorem keyPart_form (hc : c.Separable) (hP : 1 < P) (G : St c P m x) (hb : 0 < palmBlue x) (hn : ∀ i, nn c x P m i ≠ 0) :
    (P1751.keyPart c P m x).toReal = P1751.unitWeight c P (rawChartKey c x P m) *
      P1299.gaussRatio (P1299.chunkScale c (P1299.keyPair c P (rawChartKey c x P m)).1) (P1299.keyPair c P (rawChartKey c x P m)).2 *
      (F05.peelingTime P ^ expT c * P ^ expP c * rest' c x P m) := by
  have hP0 : 0 < P := by linarith
  have hT := P1300.peelingTime_pos hP
  have hR := Real.sqrt_pos.2 hP0
  have hsw : (c.key.schema.sweeps : ℤ) = ∑ b, (P1300.blockSweeps c b : ℤ) + P1300.freeSweeps c := sweeps_split hc G.real
  have hfr : P1300.freeChunks c = Fintype.card (P1299.Nuis c) := by
    unfold P1300.freeChunks
    rw [Fintype.card_subtype]
  have b1 : (∏ i, bell ((nn c x P m i : ℝ) / P) (((ss c x P m i : ℝ) - nn c x P m i) / Real.sqrt P)) =
      P1299.std (P1299.keyPair c P (rawChartKey c x P m)).2 *
        P1299.gaussRatio (P1299.chunkScale c (P1299.keyPair c P (rawChartKey c x P m)).1) (P1299.keyPair c P (rawChartKey c x P m)).2 := by
    rw [← bell_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [← (slice_read G.real i).1, ← (slice_read G.real i).2]; rfl
  have b2 : (∏ i, run' c x P m i) * (∏ i, bell ((nn c x P m i : ℝ) / P) (((ss c x P m i : ℝ) - nn c x P m i) / Real.sqrt P)) =
      Real.sqrt P ^ P1300.freeChunks c * ∏ i : P1299.Nuis c, runW (P1751.IsHead c i.1.val) (nn c x P m i) (ss c x P m i) := by
    rw [← Finset.prod_mul_distrib, hfr, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h1 : (0:ℝ) < nn c x P m i := by exact_mod_cast Nat.pos_of_ne_zero (hn i)
    have h2 : 0 < bell ((nn c x P m i : ℝ) / P) (((ss c x P m i : ℝ) - nn c x P m i) / Real.sqrt P) := by unfold bell; positivity
    unfold run'
    rw [div_mul_cancel₀ _ h2.ne', mul_comm]
  have b3 : ∏ b ∈ kids c, cut' P (perim x b 0) = (F05.peelingTime P * P) ^ (kids c).card * ∏ b ∈ kids c, S03.cStar⁻¹ ^ 2 * S03.f (perim x b 0) := by
    unfold cut'
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  have b4 := pay_prod (c := c) hP0 (three c x P m)
  have b5 : P1751.unitWeight c P (rawChartKey c x P m) = F05.peelingTime P ^ P1300.clockCuts c * P ^ P1300.ringCuts c *
      (F05.peelingTime P ^ (-(c.key.schema.sweeps : ℤ)) * P ^ (2 * (c.key.schema.sweeps : ℤ) - c.firsts) * Real.sqrt P ^ (-(P1300.freeChunks c : ℤ))) *
      (P1402.keyBias c (rawChartKey c x P m) * (words c (rawChartKey c x P m)).toReal * P1299.std (P1299.keyPair c P (rawChartKey c x P m)).2) := by
    unfold P1751.unitWeight P1300.markUnit P1402.weight P1300.keyWeight P1300.keyScale words
    rw [ENNReal.toReal_mul, ENNReal.toReal_prod, ← hsw]; ring
  have hfi := firsts_eq c
  have pw := powers_one hT hP0 hR (cc := P1300.clockCuts c) (rc := P1300.ringCuts c) (sw := c.key.schema.sweeps) (fi := c.firsts)
    (fr := P1300.freeChunks c) (S := (srcs c).card + (tgts c).card) (J := (kids c).card) (eT := expT c) (eP := expP c) (by unfold expT; ring)
    (by unfold expP; rw [hfi]; push_cast; ring)
  rw [keyPart_real G hb, b5, rest', b3, b4]
  set X := ∏ i : P1299.Nuis c, runW (P1751.IsHead c i.1.val) (nn c x P m i) (ss c x P m i)
  set Y := ∏ a ∈ (callers c).toFinset, payR c a (three c x P m a)
  set Z := ∏ b ∈ kids c, S03.cStar⁻¹ ^ 2 * S03.f (perim x b 0)
  set A := ∏ i, run' c x P m i
  set W := (words c (rawChartKey c x P m)).toReal
  set kb := P1402.keyBias c (rawChartKey c x P m)
  set st := P1299.std (P1299.keyPair c P (rawChartKey c x P m)).2
  set gr := P1299.gaussRatio (P1299.chunkScale c (P1299.keyPair c P (rawChartKey c x P m)).1) (P1299.keyPair c P (rawChartKey c x P m)).2
  set pd := perimeterDensity P (perim x [] 0)
  rw [b1] at b2
  symm
  calc _ = (F05.peelingTime P ^ P1300.clockCuts c * P ^ P1300.ringCuts c *
      (F05.peelingTime P ^ (-(c.key.schema.sweeps : ℤ)) * P ^ (2 * (c.key.schema.sweeps : ℤ) - c.firsts) * Real.sqrt P ^ (-(P1300.freeChunks c : ℤ))) *
      (F05.peelingTime P ^ expT c * P ^ expP c) * (P * P ^ ((srcs c).card + (tgts c).card) * (F05.peelingTime P * P) ^ (kids c).card)) *
      (A * (st * gr)) * (kb * W * pd * headK c * Y * Z) := by ring
    _ = (F05.peelingTime P ^ P1300.clockCuts c * P ^ P1300.ringCuts c *
      (F05.peelingTime P ^ (-(c.key.schema.sweeps : ℤ)) * P ^ (2 * (c.key.schema.sweeps : ℤ) - c.firsts) * Real.sqrt P ^ (-(P1300.freeChunks c : ℤ))) *
      (F05.peelingTime P ^ expT c * P ^ expP c) * (P * P ^ ((srcs c).card + (tgts c).card) * (F05.peelingTime P * P) ^ (kids c).card *
        Real.sqrt P ^ P1300.freeChunks c)) * (X * (kb * W * pd * headK c * Y * Z)) := by rw [b2]; ring
    _ = _ := by rw [pw]; ring

#print axioms keyPart_form
#print axioms keyPart_ne_top
end CriticalFK.P1924
