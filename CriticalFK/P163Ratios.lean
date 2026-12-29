import CriticalFK.S08StatementsCauchy
import Mathlib.Topology.Sequences

/-! The bounded likelihood clause: regular variation is read directly from
the negative tail in L5.10e. Full perimeter counts retain both extra slots. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163
open S08

def tailRatio (p : ℕ) : ℝ :=
  S03.cStar⁻¹ ^ 2 * S03.f p /
    (Real.log ((p : ℝ) + 2) / (Real.pi ^ 2 * ((p : ℝ) + 2) ^ 2))

lemma tailRatio_limit (h : S08.L5_10e) : Tendsto tailRatio atTop (𝓝 1) := by
  have ht := (h.2.2.1 false).comp (tendsto_add_atTop_nat 2)
  convert ht using 1
  funext p
  simp only [Bool.false_eq_true, ↓reduceIte, Function.comp_apply]
  have hi : -((p + 2 : ℕ) : ℤ) ≤ -2 := by omega
  have hn : (- -((p + 2 : ℕ) : ℤ) - 2).toNat = p := by omega
  rw [sideWeight, ite_eq_left hi, hn]
  simp only [tailRatio, Nat.cast_add, Nat.cast_ofNat]

lemma scaled_nat_atTop {P : ℕ → ℝ} {a : ℕ → ℕ} {x : ℝ}
    (hP : Tendsto P atTop atTop) (hP0 : ∀ n, 0 < P n)
    (ha : Tendsto (fun n => (a n : ℝ) / P n) atTop (𝓝 x)) (hx : 0 < x) :
    Tendsto a atTop atTop := by
  have h := ha.pos_mul_atTop hx hP
  have h' : Tendsto (fun n => (a n : ℝ)) atTop atTop := by
    convert h using 1
    funext n
    exact (div_mul_cancel₀ _ (hP0 n).ne').symm
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [h'.eventually_ge_atTop (k : ℝ)] with n hn
  exact_mod_cast hn

lemma scaled_add_two {P : ℕ → ℝ} {a : ℕ → ℕ} {x : ℝ}
    (hP : Tendsto P atTop atTop)
    (ha : Tendsto (fun n => (a n : ℝ) / P n) atTop (𝓝 x)) :
    Tendsto (fun n => ((a n : ℝ) + 2) / P n) atTop (𝓝 x) := by
  have ht := ha.add ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2)).div_atTop hP)
  simpa only [add_div, add_zero] using ht

lemma log_ratio {a b : ℕ → ℝ} {x : ℝ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (hbtop : Tendsto b atTop atTop)
    (h : Tendsto (fun n => a n / b n) atTop (𝓝 x)) (hx : 0 < x) :
    Tendsto (fun n => Real.log (a n) / Real.log (b n)) atTop (𝓝 1) := by
  have hl := h.log hx.ne'
  have hz := hl.div_atTop (Real.tendsto_log_atTop.comp hbtop)
  have ht := hz.add_const 1
  simp only [zero_add] at ht
  apply ht.congr'
  filter_upwards [hbtop.eventually_gt_atTop 1] with n hn
  rw [Real.log_div (ha n).ne' (hb n).ne']
  have hlog : Real.log (b n) ≠ 0 := (Real.log_pos hn).ne'
  simp only [Function.comp_apply]
  field_simp
  ring

lemma likelihood_limit (h : S08.L5_10e) {P : ℕ → ℝ} {a b : ℕ → ℕ} {x y : ℝ}
    (hP : Tendsto P atTop atTop) (hP0 : ∀ n, 0 < P n)
    (ha : Tendsto (fun n => (a n : ℝ) / P n) atTop (𝓝 x)) (hx : 0 < x)
    (hb : Tendsto (fun n => (b n : ℝ) / P n) atTop (𝓝 y)) (hy : 0 < y) :
    Tendsto (fun n => S03.f (a n) / S03.f (b n)) atTop (𝓝 ((y / x) ^ 2)) := by
  have hatop := scaled_nat_atTop hP hP0 ha hx
  have hbtop := scaled_nat_atTop hP hP0 hb hy
  have hta := (tailRatio_limit h).comp hatop
  have htb := (tailRatio_limit h).comp hbtop
  have ha2 := scaled_add_two hP ha
  have hb2 := scaled_add_two hP hb
  have hab : Tendsto (fun n => ((a n : ℝ) + 2) / ((b n : ℝ) + 2)) atTop (𝓝 (x / y)) := by
    convert ha2.div hb2 hy.ne' using 1
    funext n
    simp only [Pi.div_apply]
    field_simp [(hP0 n).ne']
  have hba : Tendsto (fun n => ((b n : ℝ) + 2) / ((a n : ℝ) + 2)) atTop (𝓝 (y / x)) := by
    convert hb2.div ha2 hx.ne' using 1
    funext n
    simp only [Pi.div_apply]
    field_simp [(hP0 n).ne']
  have hb2top : Tendsto (fun n => (b n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith : ∀ n, (b n : ℝ) ≤ (b n : ℝ) + 2)
      (tendsto_natCast_atTop_atTop.comp hbtop)
  have hl := log_ratio (a := fun n => (a n : ℝ) + 2) (b := fun n => (b n : ℝ) + 2)
    (fun _ => by positivity) (fun _ => by positivity) hb2top hab (div_pos hx hy)
  have ht := ((hta.div htb one_ne_zero).mul hl).mul (hba.pow 2)
  simp only [div_one, one_mul] at ht
  apply ht.congr'
  filter_upwards [htb.eventually (lt_mem_nhds one_pos)] with n hn
  have hc : S03.cStar ≠ 0 := by
    change Real.sqrt 8 ≠ 0
    positivity
  have hf : S03.f (b n) ≠ 0 := by
    intro hf
    simp [tailRatio, hf] at hn
  have hap : (a n : ℝ) + 2 ≠ 0 := by positivity
  have hbp : (b n : ℝ) + 2 ≠ 0 := by positivity
  have hal : Real.log ((a n : ℝ) + 2) ≠ 0 :=
    (Real.log_pos (by have := Nat.cast_nonneg (a n) (α := ℝ); linarith)).ne'
  have hbl : Real.log ((b n : ℝ) + 2) ≠ 0 :=
    (Real.log_pos (by have := Nat.cast_nonneg (b n) (α := ℝ); linarith)).ne'
  simp only [Pi.div_apply, Function.comp_apply, tailRatio]
  field_simp

lemma perimeter_limit {P : ℕ → ℝ} {b : ℕ → SideLengths} {x : ℝ}
    (hP : Tendsto P atTop atTop)
    (h : Tendsto (fun n => (b n).left / P n + (b n).right / P n) atTop (𝓝 x)) :
    Tendsto (fun n => ((b n).perimeter : ℝ) / P n) atTop (𝓝 x) := by
  have ht := h.add ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2)).div_atTop hP)
  simpa only [SideLengths.perimeter, Nat.cast_add, Nat.cast_ofNat, add_div, add_zero] using ht

lemma likelihood_uniform (h : S08.L5_10e) {P : ℕ → ℝ} {b : ℕ → SideLengths} {z : ℝ × ℝ}
    (hs : ConvergingStarts P b z) {δ M ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ e : SideLengths,
      (e.left : ℝ) / P n ∈ Icc δ M → (e.right : ℝ) / P n ∈ Icc δ M →
      |S03.f e.perimeter / S03.f (b n).perimeter -
        ((z.1 + z.2) / ((e.left : ℝ) / P n + (e.right : ℝ) / P n)) ^ 2| < ε := by
  by_contra hbad
  rw [eventually_atTop] at hbad
  push Not at hbad
  choose ns hn es hel her he using hbad
  have hns : Tendsto ns atTop atTop := tendsto_atTop_mono hn tendsto_id
  have hP := hs.2.1.comp hns
  have hP0 : ∀ n, 0 < P (ns n) := fun n => lt_trans zero_lt_one (hs.1 _)
  let s : ℕ → ℝ := fun n => (es n).left / P (ns n) + (es n).right / P (ns n)
  have hsrange : ∀ n, s n ∈ Icc (2 * δ) (2 * M) := fun n =>
    ⟨by dsimp [s]; linarith [(hel n).1, (her n).1],
     by dsimp [s]; linarith [(hel n).2, (her n).2]⟩
  obtain ⟨x, hx, ι, hι, hlim⟩ := isCompact_Icc.tendsto_subseq hsrange
  have hx0 : 0 < x := (by positivity : 0 < 2 * δ).trans_le hx.1
  have hPa := hP.comp hι.tendsto_atTop
  have hstart := perimeter_limit hs.2.1 (hs.2.2.2.2.1.add hs.2.2.2.2.2)
  have hend := perimeter_limit hPa hlim
  have hrat := likelihood_limit h hPa (fun n => hP0 (ι n)) hend hx0
    (hstart.comp (hns.comp hι.tendsto_atTop)) (add_pos hs.2.2.1 hs.2.2.2.1)
  have htar : Tendsto (fun n => ((z.1 + z.2) / s (ι n)) ^ 2) atTop
      (𝓝 (((z.1 + z.2) / x) ^ 2)) :=
    (tendsto_const_nhds.div hlim hx0.ne').pow 2
  have herr := (hrat.sub htar).abs
  simp only [sub_self, abs_zero] at herr
  have hlt := herr.eventually (gt_mem_nhds hε)
  obtain ⟨n, hn⟩ := hlt.exists
  exact not_lt_of_ge (he (ι n)) hn

/-- Exactly clause one of L5.10f; its only input is clause three of L5.10e. -/
theorem bounded_likelihoods_of (h1 : S08.L5_10e) :
    ∀ P b z, ConvergingStarts P b z → ∀ δ M : ℝ, 0 < δ → δ < M →
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ e : SideLengths, (e.left : ℝ) / P n ∈ Icc δ M →
        (e.right : ℝ) / P n ∈ Icc δ M →
        S03.f e.perimeter / S03.f (b n).perimeter ≤ C ∧
        |S03.f e.perimeter / S03.f (b n).perimeter -
          ((z.1 + z.2) / ((e.left : ℝ) / P n + (e.right : ℝ) / P n)) ^ 2| < ε := by
  intro P b z hs δ M hδ _
  refine ⟨((z.1 + z.2) / (2 * δ)) ^ 2 + 2, by positivity, fun ε hε => ?_⟩
  filter_upwards [likelihood_uniform h1 hs hδ hε,
    likelihood_uniform h1 hs (M := M) hδ zero_lt_one] with n hsmall hunit
  intro e hel her
  refine ⟨?_, hsmall e hel her⟩
  have hlo : 2 * δ ≤ (e.left : ℝ) / P n + (e.right : ℝ) / P n := by
    linarith [hel.1, her.1]
  have hsum : 0 < z.1 + z.2 := add_pos hs.2.2.1 hs.2.2.2.1
  have hden : 0 < (e.left : ℝ) / P n + (e.right : ℝ) / P n := by linarith
  have hquot := (div_pos hsum hden).le
  have hbound : ((z.1 + z.2) / ((e.left : ℝ) / P n + (e.right : ℝ) / P n)) ^ 2 ≤
      ((z.1 + z.2) / (2 * δ)) ^ 2 := by
    gcongr
  have herr := (abs_lt.mp (hunit e hel her)).2
  linarith

#print axioms bounded_likelihoods_of

end CriticalFK.P163
