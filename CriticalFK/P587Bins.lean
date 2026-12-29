import CriticalFK.P587Code
import CriticalFK.P402Factorial
import CriticalFK.P402
import CriticalFK.P403Discard
import CriticalFK.P412Entropy
import CriticalFK.P412Bridge
import CriticalFK.P419Raw
import CriticalFK.P419Words
import CriticalFK.I01TopActual11Code

/-! Too large bins of one tag table under the raw law, (11.6) p.200. -/
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P587
open CriticalFK.I01 CriticalFK.S21

theorem erasureSize_congr {X Y : ℤ → Fin 2 → ℤ} {a b : ℤ} (P : ℝ)
    (h : ∀ k, a ≤ k → k < b → ∀ c, X (k+1) c - X k c = Y (k+1) c - Y k c) :
    erasureSize X a b P = erasureSize Y a b P := by
  have hm : ∀ k, a ≤ k → k < b → moveSize X k = moveSize Y k := by
    intro k h1 h2
    unfold moveSize
    simp only [← Int.cast_sub, h k h1 h2]
  have hp : ∀ t, t ≤ b → ∀ c, erasedPosition X a t P c = erasedPosition Y a t P c := by
    intro t ht c
    unfold erasedPosition
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    rw [hm k hk.1 (by omega), h k hk.1 (by omega)]
  unfold erasureSize erasedRange
  congr 2
  refine Finset.sup_congr rfl fun uv huv => ?_
  obtain ⟨h1,h2⟩ := Finset.mem_product.1 huv
  rw [Finset.mem_Icc] at h1 h2
  refine Finset.sup_congr rfl fun c _ => ?_
  rw [hp _ h1.2, hp _ h2.2]

theorem erasureBin_empty (X : ℤ → Fin 2 → ℤ) {a b : ℤ} (P : ℝ) (h : b < a) :
    erasureBin (erasureSize X a b P) = 0 := by
  have : erasedRange X a b P = 0 := by
    unfold erasedRange
    rw [Finset.Icc_eq_empty (by omega)]
    simp [Finset.product_eq_sprod]
  simp [erasureBin, erasureSize, this]

/-- The path of the encoded raw word. -/
def rawPath {H : ℕ} (x : Fin H → S08.RawMove) : ℤ → Fin 2 → ℤ := wordPath (S22.shellEncoding x)

theorem rawPath_succ {H : ℕ} (x : Fin H → S08.RawMove) (k : ℤ) (h0 : 0 ≤ k) (hk : k < H)
    (c : Fin 2) : rawPath x (k+1) c - rawPath x k c =
      if (x ⟨k.toNat,by omega⟩).1 = (if c = 0 then .left else .right)
      then (x ⟨k.toNat,by omega⟩).2 else 0 := by
  unfold rawPath wordPath F10.partialSum
  rw [show (k+1).toNat = k.toNat+1 by omega, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single (⟨k.toNat,by omega⟩ : Fin H)]
  · simp only [Nat.lt_succ_self, ite_true, lt_irrefl, ite_false, sub_zero, S22.shellEncoding]
    have hs : ∀ s : F14.Side, s = .left ∨ s = .right := by intro s; cases s <;> simp
    rcases hs (x ⟨k.toNat,by omega⟩).1 with h | h <;> fin_cases c <;> simp [h]
  · intro i _ hi
    have : i.val ≠ k.toNat := fun h => hi (Fin.ext h)
    by_cases h1 : i.val < k.toNat
    · simp [h1, Nat.lt_succ_of_lt h1]
    · have h2 : ¬ i.val < k.toNat+1 := by omega
      simp [h1, h2]
  · simp

variable {d : ℕ} {f : AddressFrame d}

theorem codeBins_label (w : TagTable d f.scales.J) (c : f.Code w) (z : FiniteBalancedSample) :
    f.codeBins w c (labelPath z) = f.codeBins w c (rawPath (prefixWord z f.horizon)) := by
  unfold AddressFrame.codeBins
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [erasureSize_congr]
  intro k h1 h2 a
  have h3 : 0 ≤ k := (le_max_left _ _).trans h1
  have h4 : k < f.horizon := lt_of_lt_of_le h2 (min_le_left _ _)
  rw [path_succ z k h3, rawPath_succ _ k h3 h4]
  rfl

/-- The grid boxes of the links; a box outside the time line is replaced by the first one. -/
def binIndex (w : TagTable d f.scales.J) (c : f.Code w) (e : Fin w.links) : ℤ :=
  if firstTerminalState c (f.codeLayout w c) f.scales f.shift e ≤
      lastTerminalState c (f.codeLayout w c) f.scales f.shift f.horizon e then
    terminalIndex c (f.codeLayout w c) f.scales f.shift e
  else gridBox (f.scales.r (w.link e).1) f.shift 0

def binLayout (w : TagTable d f.scales.J) (c : f.Code w) : ErasureLayout w.links where
  first e := max 0 ⌈f.shift + binIndex w c e * f.scales.r (w.link e).1⌉
  last e := min (f.horizon : ℤ) (⌈f.shift + (binIndex w c e + 1) * f.scales.r (w.link e).1⌉ - 1)
  depth e := (w.link e).1

theorem binLayout_compatible (h : Regime f) (w : TagTable d f.scales.J) (c : f.Code w) :
    (binLayout w c).gridCompatible f.scales f.shift f.horizon := by
  intro e
  refine ⟨Nat.lt_succ_iff.1 (w.link e).1.isLt, le_max_left _ _, ?_, min_le_left _ _,
    binIndex w c e, rfl, rfl⟩
  by_cases hc : firstTerminalState c (f.codeLayout w c) f.scales f.shift e ≤
      lastTerminalState c (f.codeLayout w c) f.scales f.shift f.horizon e
  · simp only [binLayout, binIndex, if_pos hc]; exact hc
  · simp only [binLayout, binIndex, if_neg hc]
    have h1 := P404.box_bounds (U := f.shift) (t := 0)
      (P404.r_pos h.T_pos h.R_two (w.link e).1) rfl
    have h2 : ⌈f.shift + (gridBox (f.scales.r (w.link e).1) f.shift 0 : ℝ) *
        f.scales.r (w.link e).1⌉ ≤ 0 := Int.ceil_le.2 (by simpa using h1.1)
    have h3 : 0 < ⌈f.shift + ((gridBox (f.scales.r (w.link e).1) f.shift 0 : ℝ) + 1) *
        f.scales.r (w.link e).1⌉ := Int.ceil_pos.2 (by linarith [h1.2])
    rw [max_eq_left h2]
    exact le_min (Int.natCast_nonneg _) (by omega)

theorem codeBins_le (w : TagTable d f.scales.J) (c : f.Code w) (x : Fin f.horizon → S08.RawMove) :
    f.codeBins w c (rawPath x) ≤ (binLayout w c).totalBins f.scales (S22.shellEncoding x) := by
  unfold AddressFrame.codeBins ErasureLayout.totalBins
  refine Finset.sum_le_sum fun e _ => ?_
  by_cases hc : firstTerminalState c (f.codeLayout w c) f.scales f.shift e ≤
      lastTerminalState c (f.codeLayout w c) f.scales f.shift f.horizon e
  · refine le_of_eq ?_
    simp only [binLayout, binIndex, if_pos hc]; rfl
  · rw [erasureBin_empty _ _ (not_le.1 hc)]; exact Nat.zero_le _

/-- At most `d` links have the same probe. -/
theorem links_at (w : TagTable d f.scales.J) (j : ℕ) :
    (Finset.univ.filter fun e : Fin w.links => (w.link e).1.val = j).card ≤ d := by
  have h : (Finset.univ.filter fun e : Fin w.links => (w.link e).1.val = j).card ≤
      (Finset.univ : Finset (Fin d)).card := by
    refine Finset.card_le_card_of_injOn (fun e => (w.link e).2) (fun _ _ => Finset.mem_univ _) ?_
    intro a ha b hb hab
    have h1 := (Finset.mem_filter.1 ha).2
    have h2 := (Finset.mem_filter.1 hb).2
    have : w.link a = w.link b := Prod.ext (Fin.ext (h1.trans h2.symm)) hab
    exact w.linkSet.equivFin.symm.injective (Subtype.ext this)
  simpa using h

theorem depth_count (w : TagTable d f.scales.J) (j : ℕ) :
    (Finset.univ.filter fun e : Fin (d+w.links) => w.depth e = j).card ≤ 2*d := by
  have h : (Finset.univ.filter fun e : Fin (d+w.links) => w.depth e = j) ⊆
      (Finset.univ.image (Fin.castAdd w.links)) ∪
        (Finset.univ.filter fun e : Fin w.links => (w.link e).1.val = j).image (Fin.natAdd d) := by
    intro e
    refine Fin.addCases (fun a _ => ?_) (fun a ha => ?_) e
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · refine Finset.mem_union_right _ (Finset.mem_image_of_mem _ ?_)
      simpa using ha
  refine (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans ?_)
  have h1 : (Finset.univ.image (Fin.castAdd w.links : Fin d → _)).card ≤ d :=
    Finset.card_image_le.trans (by simp)
  have h2 := (Finset.card_image_le (s := Finset.univ.filter fun e : Fin w.links =>
    (w.link e).1.val = j) (f := Fin.natAdd d)).trans (links_at w j)
  omega

/-- Without forced coordinates the residual integral is the whole one. -/
theorem forced_empty {n : ℕ} (F : (Fin n → Fin 2 × ℤ) → ℝ≥0∞) :
    forcedIntegral ∅ (fun _ => (0,0)) F = rawIntegral n F := by
  rw [P402.ForcedFactorization_of n ∅ F]
  have : IsEmpty {i : Fin n // i ∈ (∅ : Finset (Fin n))} := ⟨fun i => absurd i.2 (Finset.notMem_empty _)⟩
  rw [tsum_eq_single default fun b hb => absurd (Subsingleton.elim b default) hb]
  simp

theorem raw_event {n : ℕ} (E : Set (Fin n → Fin 2 × ℤ)) :
    S08.rawWordLaw S03.cStar S03.f S03.gTilde n {x | S22.shellEncoding x ∈ E} =
      rawIntegral n (fun v => if v ∈ E then 1 else 0) := by
  rw [← P419.wordLaw_lintegral, ← lintegral_indicator_one (MeasurableSet.of_discrete)]
  refine lintegral_congr fun x => ?_
  by_cases hx : S22.shellEncoding x ∈ E <;> simp [Set.indicator, hx]

/-- The entropy of the codes with a given count is at most linear in `N+V`. -/
theorem code_entropy : ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (f : AddressFrame d) (w : TagTable d f.scales.J),
    0 < d → Regime f → ((d+w.links : ℕ) : ℝ) ≤ f.scales.N → ∀ S : ℕ,
    (codeCount f.scales.R f.scales.J (d+w.links) 1 (2*f.scales.R+2) w.depth S : ℝ) ≤
      Real.exp ((1+C+2*(C*(2*d))+Real.log (2*f.scales.R+2)) * (f.scales.N + f.scales.g*S)) := by
  obtain ⟨C,hC,H⟩ := P412.L11_2_of.1
  refine ⟨C,hC,fun d f w hd h hN S => ?_⟩
  have h1 := H f.scales.R f.scales.J (d+w.links) 1 (2*f.scales.R+2) (2*d) h.R_two one_pos
    (by omega) (by omega) w.depth (depth_le w) (depth_count w) S
  refine h1.trans (Real.exp_le_exp.2 ?_)
  unfold entropyRemainder
  set n : ℝ := ((d+w.links : ℕ) : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast (by omega : 0 < d+w.links)
  have hlog : Real.log (1+(S:ℝ)/n) ≤ S/n := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1+(S:ℝ)/n by positivity)
    linarith
  have hg := h.log_ratio
  have hgdef : Real.log f.scales.R = f.scales.g := rfl
  have hS0 : (0:ℝ) ≤ S := Nat.cast_nonneg _
  have hSg : (S:ℝ) ≤ f.scales.g*S := by nlinarith
  have hD : (0:ℝ) ≤ C*(2*d) := by positivity
  have hlB : 0 ≤ Real.log (2*f.scales.R+2) := Real.log_nonneg (by
    have : (0:ℝ) ≤ f.scales.R := Nat.cast_nonneg _
    linarith)
  have e1 : C*((2*d : ℕ):ℝ)*n*Real.log (1+(S:ℝ)/n) ≤ C*(2*d)*S := by
    push_cast
    calc C*(2*(d:ℝ))*n*Real.log (1+(S:ℝ)/n) ≤ C*(2*d)*n*(S/n) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by field_simp
  have e2 : n*(Real.log ((1:ℕ):ℝ) + Real.log ((2*f.scales.R+2 : ℕ):ℝ) + C*((2*d : ℕ):ℝ)) ≤
      f.scales.N*(Real.log (2*f.scales.R+2) + C*(2*d)) := by
    push_cast
    rw [Real.log_one, zero_add]
    exact mul_le_mul_of_nonneg_right hN (by linarith)
  rw [hgdef]
  set V := f.scales.g*S
  have hN0 : 0 ≤ f.scales.N := hn0.le.trans hN
  have hV0 : 0 ≤ V := hS0.trans hSg
  have e3 : C*S ≤ C*V := mul_le_mul_of_nonneg_left hSg hC.le
  have e4 : C*(2*d)*S ≤ C*(2*d)*V := mul_le_mul_of_nonneg_left hSg hD
  have e5 := mul_nonneg hC.le hN0
  have e6 := mul_nonneg hD hN0
  have e7 := mul_nonneg hD hV0
  have e8 := mul_nonneg hlB hV0
  refine (add_le_add (add_le_add le_rfl e3) (add_le_add (e1.trans e4) e2)).trans ?_
  nlinarith

/-- (11.6) for one tag table under the raw law, summed over all kept codes. -/
theorem table_overflow {d R : ℕ} (hd : 0 < d) (hR : 2 ≤ R) (M ε A₁ : ℝ) (hM : 1 ≤ M)
    (hε : 0 < ε) (hA : 1 ≤ A₁) : ∃ δ t₀ : ℝ, 0 < δ ∧ 1 < t₀ ∧
    ∀ (f : AddressFrame d) (w : TagTable d f.scales.J), Regime f → f.scales.R = R →
      f.tolerance = ε → 1 ≤ f.scales.N → (w.links : ℝ) ≤ δ*f.scales.N →
      ((d+w.links : ℕ) : ℝ) ≤ f.scales.N → t₀ ≤ f.scales.r (f.scales.J+1) →
      Real.log f.scales.T ≤ M*Real.log (f.scales.r (f.scales.J+1)) →
      ∑ c ∈ Finset.univ.filter (f.Keep w),
        S08.rawWordLaw S03.cStar S03.f S03.gTilde f.horizon
          {x | f.budget w c < f.codeBins w c (rawPath x)} ≤
        ENNReal.ofReal (2*Real.exp (-A₁*f.scales.N)) := by
  obtain ⟨C,hC,hent⟩ := code_entropy
  set B := 1+C+2*(C*(2*d))+Real.log (2*R+2) with hB
  have hB0 : 0 ≤ B := by
    have : 0 ≤ Real.log (2*(R:ℝ)+2) := Real.log_nonneg (by
      have : (0:ℝ) ≤ R := Nat.cast_nonneg _
      linarith)
    positivity
  obtain ⟨δ,t₀,hδ,ht₀,H⟩ := P403.ErasureDiscard_of P402.ErasureMoment_of d R M ε A₁ B hd hR hM hε
    (by linarith) hB0
  refine ⟨δ,t₀,hδ,ht₀,fun f w h hfR hfε hN1 hm hn hr hlog => ?_⟩
  have hg := h.log_ratio
  set g : f.Code w → ℝ≥0∞ := fun c => S08.rawWordLaw S03.cStar S03.f S03.gTilde f.horizon
          {x | f.budget w c < f.codeBins w c (rawPath x)} with hgdef
  have hone : ∀ S : ℕ, ∑ c ∈ (Finset.univ.filter fun c : f.Code w => c.Valid w.depth).filter
      (fun c => c.total w.depth = S), g c ≤
        ENNReal.ofReal (Real.exp (-A₁*(f.scales.N+f.scales.g*S))) := by
    intro S
    set K := (Finset.univ.filter fun c : f.Code w => c.Valid w.depth).filter
      (fun c => c.total w.depth = S) with hK
    have hV0 : (0:ℝ) ≤ f.scales.g*S := by positivity
    have hcount : (K.card : ℝ) ≤ Real.exp (B*(f.scales.N+f.scales.g*S)) := by
      have h1 := hent d f w hd h hn S
      rw [hfR] at h1
      have h2 : K.card = codeCount f.scales.R f.scales.J (d+w.links) 1 (2*f.scales.R+2) w.depth S := by
        unfold codeCount
        rw [hK, Finset.filter_filter]
      rw [h2]
      convert h1 using 4 <;> rw [hfR]
    have hbound := H w.links f.horizon K.card (f.scales.N+f.scales.g*S) f.scales f.shift
      (fun a => binLayout w (K.equivFin.symm a).1) (fun _ => ∅) (fun _ _ => (0,0)) (fun _ => 1)
      (by linarith) (hm.trans (by nlinarith)) hfR hr hlog
      (fun a => ⟨binLayout_compatible h w _, by simp, fun j => links_at w j⟩)
      (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hcount)
    refine le_trans ?_ hbound
    rw [← Finset.sum_coe_sort K g, ← K.equivFin.symm.sum_comp]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [one_mul, forced_empty]
    set c := (K.equivFin.symm a).1
    refine le_trans ?_ ((raw_event {v | ε*(f.scales.N+f.scales.g*S) <
      ((binLayout w c).totalBins f.scales v : ℝ)}).le.trans (P419.rawIntegral_mono fun v => by
        by_cases hv : ε*(f.scales.N+f.scales.g*S) < ((binLayout w c).totalBins f.scales v : ℝ) <;>
          simp [hv]))
    have hcS : c.total w.depth = S := (Finset.mem_filter.1 (K.equivFin.symm a).2).2
    refine measure_mono fun x hx => ?_
    have h1 : f.budget w c < f.codeBins w c (rawPath x) := hx
    have h2 : f.tolerance*(f.scales.N+f.scales.g*S) < (f.codeBins w c (rawPath x) : ℝ) := by
      rw [← hcS]; exact Nat.lt_of_floor_lt h1
    rw [hfε] at h2
    exact lt_of_lt_of_le h2 (by exact_mod_cast codeBins_le w c x)
  calc ∑ c ∈ Finset.univ.filter (f.Keep w), g c
      ≤ ∑ c ∈ Finset.univ.filter fun c : f.Code w => c.Valid w.depth, g c :=
        Finset.sum_le_sum_of_subset fun c hc => Finset.mem_filter.2
          ⟨Finset.mem_univ _, (Finset.mem_filter.1 hc).2.1⟩
    _ = ∑' S : ℕ, ∑ c ∈ (Finset.univ.filter fun c : f.Code w => c.Valid w.depth).filter
          (fun c => c.total w.depth = S), g c := (TopActual11Code.fiber_sum _ _ _).symm
    _ ≤ ∑' S : ℕ, ENNReal.ofReal (Real.exp (-A₁*f.scales.N)) * (2:ℝ≥0∞)⁻¹^S := by
        refine ENNReal.tsum_le_tsum fun S => (hone S).trans ?_
        have h2 : (2:ℝ≥0∞)⁻¹^S = ENNReal.ofReal ((1/2:ℝ)^S) := by
          rw [ENNReal.ofReal_pow (by norm_num)]
          congr 1
          rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp
        rw [h2, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [show -A₁*(f.scales.N+f.scales.g*S) = -A₁*f.scales.N + S*(-(A₁*f.scales.g)) by ring,
          Real.exp_add, Real.exp_nat_mul]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le ?_ _)
          (Real.exp_pos _).le
        rw [Real.exp_neg, one_div]
        refine inv_anti₀ two_pos ?_
        have : (1:ℝ) ≤ A₁*f.scales.g := by nlinarith
        linarith [Real.add_one_le_exp (A₁*f.scales.g)]
    _ = _ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
          mul_comm 2 (Real.exp _), ENNReal.ofReal_mul (Real.exp_pos _).le]
        simp

end CriticalFK.P587
