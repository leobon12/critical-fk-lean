import CriticalFK.P1598Term
import CriticalFK.P1598Tele
import CriticalFK.P1598Bound
import CriticalFK.P1598Enter

/-! P1598: the weight of one caller is at most a constant times the weight of its chain. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1598
open I01 P1302

variable {c : FiniteChartCode} {x y : PalmSample} {K P : ℝ} {m : MosaicMarks} {k : RawChartKey c} {s : List (ℕ × ℕ)} {κ : Skeleton}

/-- Properties of the potential in the tube. -/
structure Pot (h : ℕ → ℝ) (C C₃ K P : ℝ) : Prop where
  hC : 0 < C
  h0 : ∀ p, 0 < h p
  hf : ∀ p, S03.f p ≤ C * h p ∧ h p ≤ C * S03.f p
  hstep : ∀ p n, h p ≤ (6/5 : ℝ) ^ n * h (p + n)
  hC₃ : 1 ≤ C₃
  htube : ∀ p q : ℕ, P / K ≤ (p:ℝ) → (p:ℝ) ≤ K * P → P / K ≤ (q:ℝ) → (q:ℝ) ≤ K * P → h q ≤ C₃ * h p

theorem potential_tube (hK : 1 ≤ K) : ∃ (h : ℕ → ℝ) (C C₃ : ℝ), ∀ P : ℝ, 0 < P → Pot h C C₃ K P := by
  obtain ⟨h, C, hC, h0, hf, hs⟩ := potential
  obtain ⟨B, hB, hr⟩ := f_ratio
  have hK0 : 0 < K := by linarith
  refine ⟨h, C, max 1 (C * (B * (K^2) ^ 2) * C), fun P hP => ⟨hC, h0, hf, hs, le_max_left _ _, fun p q h1 h2 h3 h4 => ?_⟩⟩
  have hM : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have h5 : (p:ℝ) + 1 ≤ K ^ 2 * ((q:ℝ) + 1) := by
    have : K * P = K ^ 2 * (P / K) := by field_simp
    nlinarith
  have h6 := hr (K ^ 2) q p hM h5
  have h7 := (f_pos p).le
  calc h q ≤ C * S03.f q := (hf q).2
    _ ≤ C * (B * (K^2)^2 * S03.f p) := by gcongr
    _ ≤ C * (B * (K^2)^2 * (C * h p)) := by gcongr; exact (hf p).1
    _ = (C * (B * (K^2) ^ 2) * C) * h p := by ring
    _ ≤ _ := by gcongr; exacts [(h0 p).le, le_max_right _ _]

/-- Weight of the step t of a at perimeter q. -/
def stW (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (h : ℕ → ℝ) (S : Set PalmSample) (a : S12.Address)
    (t q : ℕ) (z : Item) : ℝ≥0∞ :=
  if ∃ i, InSweep c x P m a t i then (Lam c S a t).indicator mk z else
    if AtJump c x P m a t then (Lam c S a t).indicator (fun z => mark z * deco (t ∈ entered c x a) z) z else
      if t ∈ entered c x a then (if Fit q z then mark z * pt z.2 * ENNReal.ofReal (h (nx q z) / h q) else 0) else
        {z : Item | Bare z}.indicator bareWeight z

def rawW (c : FiniteChartCode) (x : PalmSample) (a : S12.Address) (t : ℕ) : ℝ≥0∞ :=
  mark (stepAt c x a t) * if t ∈ entered c x a then 1 else atom (stepAt c x a t)

theorem step_value (hx : x ∈ Cls c K P m k s κ) (hy : y ∈ Cls c K P m k s κ) {a : S12.Address} (ha : a ∈ callers c) {t : ℕ}
    (ht : t < stopStep c y P m a) (h : ℕ → ℝ) :
    rawW c y a t * ENNReal.ofReal (Good.grow c y P m h a t) =
      stW c x P m h (Cls c K P m k s κ) a t (perim y a t) (stepAt c y a t) := by
  have G := hy.1
  have hin : stepAt c y a t ∈ Lam c (Cls c K P m k s κ) a t := ⟨y, hy, rfl⟩
  have h1 : (∃ i, InSweep c x P m a t i) ↔ ∃ i, InSweep c y P m a t i := exists_congr fun i => cls_sweep hx hy a t i
  have h2 := cls_jump hx hy a t
  have h3 := cls_entered hx hy a
  have hpt : t ∈ entered c y a → (stepAt c y a t).2 = ⟨0, S03.pointDisk⟩ := by
    intro he
    obtain ⟨e, h4⟩ := G.entered_get he
    rw [stepAt_eq h4]; simp [codeItem, he]
  unfold stW rawW Good.grow
  simp only [h1, h2, h3]
  by_cases hs : ∃ i, InSweep c y P m a t i
  · have hne : t ∉ entered c y a := by obtain ⟨i, hi⟩ := hs; exact (G.sweep_item hi ha).1
    simp only [hs, true_or, ite_true, hne, ite_false, ENNReal.ofReal_one, mul_one, indicator_of_mem hin]
    rfl
  by_cases hj : AtJump c y P m a t
  · simp only [hs, hj, or_true, ite_true, ite_false, ENNReal.ofReal_one, mul_one, indicator_of_mem hin]
    unfold deco
    by_cases he : t ∈ entered c y a
    · simp [he, pt, hpt he]
    · simp [he]
  by_cases he : t ∈ entered c y a
  · obtain ⟨e, h4⟩ := G.entered_get he
    have hfit : Fit (perim y a t) (stepAt c y a t) := by
      rw [stepAt_eq h4]; exact (trace_step h4 _).1
    simp only [hs, hj, he, hfit, or_false, ite_true, ite_false, pt, hpt he]
  · have hb := G.forgotten ha ht (fun i hi => hs ⟨i, hi⟩) hj he
    simp only [hs, hj, he, or_false, ite_false]
    rw [indicator_of_mem (show stepAt c y a t ∈ {z : Item | Bare z} from hb)]
    rfl

theorem perim_succ (G : Good c K P m y) {a : S12.Address} {t : ℕ} (ht : t < stopStep c y P m a) :
    perim y a (t+1) = nx (perim y a t) (stepAt c y a t) := by
  have h := List.getElem?_eq_getElem (ht.trans_le (G.stop_le a))
  rw [stepAt_eq h]
  exact (trace_step h _).2.1

abbrev LL (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (i : Fin (cn c)) : ℕ := stopStep c x P m (ad c i)
abbrev WW (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (h : ℕ → ℝ) (S : Set PalmSample) (i : Fin (cn c)) :=
  stW c x P m h S (ad c i)
abbrev GG (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (i : Fin (cn c)) := lastW c x P m (ad c i)

/-- Weight of the coordinates of y. -/
theorem coord_value (hx : x ∈ Cls c K P m k s κ) (hy : y ∈ Cls c K P m k s κ) (h : ℕ → ℝ) (i : Fin (cn c)) :
    coordWeight (LL c x P m) (WW c x P m h (Cls c K P m k s κ)) (GG c x P m) i (perim y (ad c i) 0) (coordOf c y P m (ad c i)) =
      (∏ t ∈ Finset.range (stopStep c y P m (ad c i)), rawW c y (ad c i) t * ENNReal.ofReal (Good.grow c y P m h (ad c i) t)) *
        diskMass (restOf c y P m (ad c i)) := by
  have ha := ad_mem i
  have hL : (coordOf c y P m (ad c i)).1.length = stopStep c y P m (ad c i) := by simp [coordOf]
  unfold coordWeight
  rw [ite_eq_left (by rw [hL]; exact (cls_stop hx hy ha).symm)]
  have h1 := chain_eval nx (WW c x P m h (Cls c K P m k s κ) i)
    (fun s' => if (coordOf c y P m (ad c i)).2.1 = s' then GG c x P m i (coordOf c y P m (ad c i)).2 else 0)
    (perim y (ad c i)) item₀ (coordOf c y P m (ad c i)).1 0 (fun t ht => by
      rw [hL] at ht
      simp only [Nat.zero_add]
      rw [coord_getD ht]; exact perim_succ hy.1 ht)
  rw [h1, hL]
  simp only [Nat.zero_add]
  rw [ite_eq_left (show (coordOf c y P m (ad c i)).2.1 = _ from rest_perim hy.1 ha)]
  congr 1
  · refine Finset.prod_congr rfl fun t ht => ?_
    rw [Finset.mem_range] at ht
    rw [coord_getD ht]
    exact (step_value hx hy ha ht h).symm
  · exact last_value hx hy _

theorem range_prod (n : ℕ) (f : ℕ → ℝ≥0∞) : ((List.range n).map f).prod = ∏ t ∈ Finset.range n, f t := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.prod_range_succ, Finset.prod_range_succ, ih]

/-- Factors of the source and of the target. -/
def srcW (o : CallerCode) : ℝ≥0∞ := if o.source.isSome then (o.size : ℝ≥0∞)⁻¹ else 1
def tgtW (o : CallerCode) : ℝ≥0∞ := (o.target.map fun q => (q.1 : ℝ≥0∞)⁻¹).getD 1

theorem code_mass (G : Good c K P m y) {a : S12.Address} {d} (hd : mosaicCaller y a = some d) (p q : Bool) :
    callerMass (codeOf y.2.1 d (stopStep c y P m a) (entered c y a) p q) =
      srcW (codeOf y.2.1 d (stopStep c y P m a) (entered c y a) p q) * tgtW (codeOf y.2.1 d (stopStep c y P m a) (entered c y a) p q) *
        ENNReal.ofReal (S03.f (restOf c y P m a).1 / S03.f (perim y a 0)) *
        (∏ t ∈ Finset.range (stopStep c y P m a), rawW c y a t) * diskMass (restOf c y P m a) := by
  have h1 : (codeOf y.2.1 d (stopStep c y P m a) (entered c y a) p q).steps = (List.range (stopStep c y P m a)).map (stepAt c y a) := by
    refine List.ext_getElem? fun l => ?_
    rw [code_steps hd]
    split_ifs with hl
    · have h2 := List.getElem?_eq_getElem (hl.trans_le (G.stop_le a))
      rw [List.getElem?_map, List.getElem?_range hl, Option.map_some, stepAt_eq h2, h2]; rfl
    · rw [List.getElem?_eq_none]; simp; omega
  have h2 : (codeOf y.2.1 d (stopStep c y P m a) (entered c y a) p q).rest = restOf c y P m a := by
    unfold restOf; rw [hd]; rfl
  unfold callerMass
  unfold srcW tgtW
  rw [code_size hd, h1, h2]
  congr 2
  rw [← range_prod]
  congr 1
  refine List.ext_getElem? fun l => ?_
  by_cases hl : l < stopStep c y P m a
  · simp only [List.getElem?_map, List.getElem?_zipIdx, List.getElem?_range hl, Option.map_some, Nat.zero_add]
    rfl
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

theorem grow_nonneg {h : ℕ → ℝ} (h0 : ∀ p, 0 < h p) (a : S12.Address) (t : ℕ) : 0 ≤ Good.grow c y P m h a t := by
  unfold Good.grow
  have := h0
  split_ifs
  · exact zero_le_one
  · exact div_nonneg (h0 _).le (h0 _).le
  · positivity

/-- **One caller.** -/
theorem caller_bound {h : ℕ → ℝ} {C C₃ : ℝ} (H : Pot h C C₃ K P) (hx : x ∈ Cls c K P m k s κ) (hy : y ∈ Cls c K P m k s κ)
    (i : Fin (cn c)) {d} (hd : mosaicCaller y (ad c i) = some d) (p q : Bool) :
    callerMass (codeOf y.2.1 d (stopStep c y P m (ad c i)) (entered c y (ad c i)) p q) ≤
      srcW (codeOf y.2.1 d (stopStep c y P m (ad c i)) (entered c y (ad c i)) p q) *
      tgtW (codeOf y.2.1 d (stopStep c y P m (ad c i)) (entered c y (ad c i)) p q) *
      (ENNReal.ofReal (C ^ 2 * C₃ ^ (rq c).length) *
        coordWeight (LL c x P m) (WW c x P m h (Cls c K P m k s κ)) (GG c x P m) i (perim y (ad c i) 0) (coordOf c y P m (ad c i))) := by
  rw [code_mass hy.1 hd, coord_value hx hy h i, Finset.prod_mul_distrib, ← ENNReal.ofReal_prod_of_nonneg fun t _ => grow_nonneg H.h0 _ _]
  have h1 := potential_growth H.hC₃ H.h0 H.hstep H.htube hy.1 (ad_mem i)
  rw [← rest_perim hy.1 (ad_mem i)] at h1
  set r := (restOf c y P m (ad c i)).1
  set z := perim y (ad c i) 0
  set Gr := ∏ t ∈ Finset.range (stopStep c y P m (ad c i)), Good.grow c y P m h (ad c i) t
  have hGr : 0 ≤ Gr := Finset.prod_nonneg fun t _ => grow_nonneg H.h0 _ _
  have hC := H.hC
  have hC₃ : 0 ≤ C₃ := zero_le_one.trans H.hC₃
  have h2 : S03.f r / S03.f z ≤ C ^ 2 * C₃ ^ (rq c).length * Gr := by
    rw [div_le_iff₀ (f_pos z)]
    calc S03.f r ≤ C * h r := (H.hf r).1
      _ ≤ C * (C₃ ^ (rq c).length * Gr * h z) := by gcongr
      _ ≤ C * (C₃ ^ (rq c).length * Gr * (C * S03.f z)) := by gcongr; exact (H.hf z).2
      _ = _ := by ring
  have h3 := ENNReal.ofReal_le_ofReal h2
  rw [ENNReal.ofReal_mul (by positivity)] at h3
  calc _ ≤ srcW _ * tgtW _ * (ENNReal.ofReal (C ^ 2 * C₃ ^ (rq c).length) * ENNReal.ofReal Gr) *
        (∏ t ∈ Finset.range (stopStep c y P m (ad c i)), rawW c y (ad c i) t) * diskMass (restOf c y P m (ad c i)) := by gcongr
    _ = _ := by ring

end CriticalFK.P1598
