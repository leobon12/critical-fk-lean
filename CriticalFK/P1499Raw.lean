import CriticalFK.P578Windows
import CriticalFK.P393
import CriticalFK.P509Words
import CriticalFK.P162

/-! P1499: finite marked words of a fixed length carry the law of the raw walk; from this the
exact end point in a small box, small fluctuations and total mass one. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Classical BigOperators ENNReal Topology
namespace CriticalFK.P1499
open CriticalFK.I01 CriticalFK.P578

abbrev W : ℤ → ℝ := P33.rawWeight

def raw (x : Move) : S08.RawMove := S08.forgetStep x.1

theorem logTail : P33.LogTail W := P393.logTail_of P73.E3_3_of

theorem raw_map : S20.markedContentLaw.map raw = P33.moveLaw W := by
  refine Measure.ext_of_singleton fun a => ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton a)]
  have h1 : P33.moveLaw W {a} = P509.mv a := P161.rawMove_singleton a
  rw [h1, ← P509.marks_sum, S20.markedContentLaw, Measure.sum_apply _ .of_discrete]
  refine tsum_congr fun s => ?_
  have := P397.disk_probability s.child
  rw [Measure.smul_apply, Measure.map_apply (measurable_of_countable _) .of_discrete, smul_eq_mul]
  split_ifs with h
  · have : (fun D : S03.Disk s.child => (s, (⟨s.child, D⟩ : S20.DiskPayload))) ⁻¹'
        (raw ⁻¹' {a}) = univ := by
      ext D; simpa [raw] using h
    rw [this, measure_univ, mul_one]; rfl
  · have : (fun D : S03.Disk s.child => (s, (⟨s.child, D⟩ : S20.DiskPayload))) ⁻¹'
        (raw ⁻¹' {a}) = ∅ := by
      ext D; simpa [raw] using h
    rw [this, measure_empty, mul_zero]

/-- Marked words of the length `n` in terms of the raw walk. -/
theorem transfer (n : ℕ) (S : List Move → Prop) (T : Set (Fin n → S08.RawMove))
    (h : ∀ w : Fin n → Move, S (List.ofFn w) ↔ (fun i => raw (w i)) ∈ T) :
    massOf (fun w => w.length = n ∧ S w) = P33.wordLaw W n T := by
  have := P397.markedContent_probability
  have hm : Measurable raw := measurable_of_countable _
  have h1 := Measure.pi_map_pi (μ := fun _ : Fin n => S20.markedContentLaw)
    (f := fun _ => raw) fun _ => hm.aemeasurable
  rw [raw_map] at h1
  change _ = Measure.pi (fun _ : Fin n => P33.moveLaw W) T
  rw [← h1, Measure.map_apply (measurable_of_countable _) .of_discrete,
    ← Measure.tsum_indicator_apply_singleton _ _ .of_discrete]
  unfold massOf
  have hinj : Function.Injective (List.ofFn : (Fin n → Move) → List Move) := List.ofFn_injective
  rw [← hinj.tsum_eq]
  · refine tsum_congr fun w => ?_
    have h2 : (Measure.pi fun _ : Fin n => S20.markedContentLaw) {w} = wordMass (List.ofFn w) := by
      rw [Measure.pi_singleton, wordMass, List.map_ofFn, List.prod_ofFn]; rfl
    rw [indicator_apply, h2]
    simp only [List.length_ofFn, true_and, mem_preimage]
    by_cases hS : S (List.ofFn w)
    · rw [ite_eq_left hS, ite_eq_left ((h w).1 hS)]
    · rw [ite_eq_right hS, ite_eq_right (fun hh => hS ((h w).2 hh))]
  · intro L hL
    by_contra hc
    refine hL (ite_eq_right fun hh => hc ?_)
    obtain ⟨rfl,-⟩ := hh
    exact ⟨L.get,List.ofFn_get L⟩

theorem total (n : ℕ) : massOf (fun w => w.length = n) = 1 := by
  have h := transfer n (fun _ => True) univ (by simp)
  simp only [and_true] at h
  rw [h]
  have : IsProbabilityMeasure (P33.moveLaw W) := P161.rawMove_probability P73.E3_3_of
  unfold P33.wordLaw
  exact measure_univ

theorem height (n : ℕ) (w : Fin n → Move) (j : ℕ) (a : Fin 2) :
    wsum ((List.ofFn w).take j) a = S20.integerHeight (fun i => raw (w i)) j a := by
  unfold wsum S20.integerHeight
  rw [List.map_take, List.map_ofFn, List.sum_take_ofFn, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : (i : ℕ) < j <;> fin_cases a <;> simp [hi, raw]

/-- Exact end point and box, for marked words. -/
theorem stay_eq (n : ℕ) (z : Fin 2 → ℤ) (K : ℝ) :
    massOf (fun w => w.length = n ∧ ((∀ a, wsum w a = z a) ∧ Stays w K)) =
      P33.wordLaw W n (P393.stay n K (z 0,z 1)) := by
  refine transfer n _ _ fun w => ?_
  have h1 : ∀ a, wsum (List.ofFn w) a = S20.integerHeight (fun i => raw (w i)) n a := fun a => by
    rw [← height, List.take_of_length_le (by simp)]
  simp only [P393.stay, mem_ofPred_eq, ← P33.integerHeight_iff, h1, Stays, List.length_ofFn,
    height, P393.vector_eq_height, norm_prod_le_iff, Real.norm_eq_abs, Fin.forall_fin_two]

/-- The summand of `massOf`. -/
def wt (S : List Move → Prop) (w : List Move) : ℝ≥0∞ := if S w then wordMass w else 0
theorem massOf_wt (S : List Move → Prop) : massOf S = ∑' w, wt S w := rfl
theorem wt_pos {S : List Move → Prop} {w : List Move} (h : S w) : wt S w = wordMass w :=
  ite_eq_left h
theorem wt_neg {S : List Move → Prop} {w : List Move} (h : ¬ S w) : wt S w = 0 := ite_eq_right h

theorem massOf_mono {S T : List Move → Prop} (h : ∀ w, S w → T w) : massOf S ≤ massOf T := by
  refine ENNReal.tsum_le_tsum fun w => ?_
  by_cases hS : S w
  · rw [ite_eq_left hS, ite_eq_left (h w hS)]
  · rw [ite_eq_right hS]; exact zero_le

/-- Exact end in a small box, in the clock of the experiment. -/
theorem local_ge {κ b B : ℝ} (hκ : 0 < κ) (hb : 0 < b) : ∃ η c r₀ : ℝ, 0 < η ∧ 0 < c ∧
    ∀ r ≥ r₀, ∀ n : ℕ, b * r ≤ n → (n : ℝ) ≤ B * r → ∀ z : Fin 2 → ℤ,
      (∀ a, |(z a : ℝ)| ≤ η * unitPerimeter r) →
      ENNReal.ofReal (c / unitPerimeter r ^ 2) ≤ massOf (fun w => w.length = n ∧
        ((∀ a, wsum w a = z a) ∧ Stays w (κ * unitPerimeter r))) := by
  obtain ⟨η,c,P₀,hη,-,hc,H⟩ := P393.stay_mass_ge logTail hκ (half_pos hb) (A := 2 * |B|)
  refine ⟨η,c,max (Real.exp 8) P₀,hη,hc,fun r hr n h1 h2 z hz => ?_⟩
  have r1 := (le_max_left _ _).trans hr
  have r2 := (le_max_right _ _).trans hr
  have hr0 : 0 < r := (Real.exp_pos 8).trans_le r1
  have hr4 : Real.exp 4 ≤ r := (Real.exp_le_exp.2 (by norm_num)).trans r1
  have hP1 : 1 < unitPerimeter r := (P33.clock_inverse hr4).1
  obtain ⟨u1,u2⟩ := P393.clock_upper r1
  change r ≤ unitPerimeter r at u1
  change r / 2 ≤ F05.peelingTime (unitPerimeter r) at u2
  rw [stay_eq]
  refine H _ (r2.trans u1) hP1 n ⟨P33.duration_clock hr4 h1, ?_⟩ _
    (norm_prod_le_iff.2 ⟨hz 0,hz 1⟩)
  unfold P33.duration
  rw [div_le_iff₀ (P33.peelingTime_pos hP1)]
  have := mul_le_mul_of_nonneg_left u2 (abs_nonneg B)
  have := mul_le_mul_of_nonneg_right (le_abs_self B) hr0.le
  linarith

/-- Shorter words: forget the end of a longer word. -/
theorem shorter {n N : ℕ} (h : n ≤ N) (ρ : ℝ) :
    massOf (fun w => w.length = N ∧ Stays w ρ) ≤ massOf (fun w => w.length = n ∧ Stays w ρ) := by
  have hinj : Function.Injective (fun w : List Move => (w.take n, w.drop n)) := fun u v huv => by
    simp only [Prod.mk.injEq] at huv
    rw [← List.take_append_drop n u, ← List.take_append_drop n v, huv.1, huv.2]
  let F : List Move → ℝ≥0∞ := wt fun u => u.length = n ∧ Stays u ρ
  let G : List Move → ℝ≥0∞ := wt fun v => v.length = N - n
  have h1 : ∀ w : List Move, wt (fun w => w.length = N ∧ Stays w ρ) w ≤
      F (w.take n) * G (w.drop n) := by
    intro w
    by_cases hw : w.length = N ∧ Stays w ρ
    · have hl : (w.take n).length = n := by rw [List.length_take]; omega
      have hs : Stays (w.take n) ρ := fun j hj a => by
        rw [hl] at hj
        rw [List.take_take, min_eq_left hj]
        exact hw.2 j (by omega) a
      have hd : (w.drop n).length = N - n := by rw [List.length_drop, hw.1]
      have e1 : F (w.take n) = wordMass (w.take n) := wt_pos ⟨hl,hs⟩
      have e2 : G (w.drop n) = wordMass (w.drop n) := wt_pos hd
      rw [wt_pos hw, e1, e2, ← wordMass_append, List.take_append_drop]
    · rw [wt_neg hw]; exact zero_le
  have h2 : ∑' v, G v = 1 := total (N - n)
  calc _ ≤ ∑' w : List Move, F (w.take n) * G (w.drop n) := ENNReal.tsum_le_tsum h1
    _ ≤ ∑' p : List Move × List Move, F p.1 * G p.2 :=
        ENNReal.tsum_comp_le_tsum_of_injective hinj fun p : List Move × List Move => F p.1 * G p.2
    _ = ∑' u, F u := by
        rw [ENNReal.tsum_prod']
        simp_rw [ENNReal.tsum_mul_left, h2, mul_one]

/-- Small fluctuations of all words with at most `Λ r` steps. -/
theorem small_ge {δ Λ : ℝ} (hδ : 0 < δ) (hΛ : 0 < Λ) : ∃ c r₀ : ℝ, 0 < c ∧ ∀ r ≥ r₀,
    ∀ n : ℕ, (n : ℝ) ≤ Λ * r →
      ENNReal.ofReal c ≤ massOf (fun w => w.length = n ∧ Stays w (δ * unitPerimeter r)) := by
  obtain ⟨η,c,r₀,hη,hc,H⟩ := local_ge (B := Λ + 1) hδ hΛ
  refine ⟨η ^ 2 * c,max (Real.exp 8) r₀,by positivity,fun r hr n hn => ?_⟩
  have r1 := (le_max_left _ _).trans hr
  have hr1 : 1 ≤ r := (Real.one_le_exp (by norm_num)).trans r1
  have hP : 0 < unitPerimeter r := by
    have h : r ≤ unitPerimeter r := (P393.clock_upper r1).1
    linarith
  set P := unitPerimeter r with hPdef
  set N := ⌈Λ * r⌉₊ with hN
  have hN1 : Λ * r ≤ N := Nat.le_ceil _
  have hN2 : (N : ℝ) ≤ (Λ + 1) * r := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ Λ * r)
    rw [add_mul, one_mul]; linarith
  refine le_trans ?_ (shorter (n := n) (N := N) (by exact_mod_cast hn.trans hN1) _)
  have hR : 0 ≤ η * P := by positivity
  have each : ∀ y ∈ P393.box (η * P), ENNReal.ofReal (c / P ^ 2) ≤
      massOf (fun w => w.length = N ∧ ((∀ a, wsum w a = ![y.1,y.2] a) ∧ Stays w (δ * P))) := by
    intro y hy
    have h := norm_prod_le_iff.1 (P393.norm_box hR hy)
    exact H r ((le_max_right _ _).trans hr) N hN1 hN2 _
      (Fin.forall_fin_two.2 ⟨h.1,h.2⟩)
  calc ENNReal.ofReal (η ^ 2 * c) ≤ ∑ y ∈ P393.box (η * P), ENNReal.ofReal (c / P ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc η ^ 2 * c = (η * P) ^ 2 * (c / P ^ 2) := by field_simp
          _ ≤ _ := by gcongr; exact P393.card_box hR
    _ ≤ _ := Finset.sum_le_sum each
    _ ≤ _ := by
        unfold massOf
        rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        refine ENNReal.tsum_le_tsum fun w => ?_
        by_cases hw : w.length = N ∧ Stays w (δ * P)
        · rw [ite_eq_left hw]
          refine (Finset.sum_le_sum (g := fun y : S12.IntegerEndpoint =>
            if y = (wsum w 0,wsum w 1) then wordMass w else 0) fun y _ => ?_).trans ?_
          · by_cases hy : y = (wsum w 0,wsum w 1)
            · rw [ite_eq_left hy]; split_ifs
              · exact le_rfl
              · exact zero_le
            · rw [ite_eq_right hy, ite_eq_right]
              rintro ⟨-,h,-⟩
              exact hy (Prod.ext (h 0).symm (h 1).symm)
          · rw [Finset.sum_ite_eq']; split_ifs
            · exact le_rfl
            · exact zero_le
        · rw [ite_eq_right hw]
          exact (Finset.sum_eq_zero fun y _ => ite_eq_right fun h => hw ⟨h.1,h.2.2⟩).le

end CriticalFK.P1499
