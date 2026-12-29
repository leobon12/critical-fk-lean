import CriticalFK.P400Sorted
import CriticalFK.P400Thinning
import CriticalFK.S21DefsSchedule
import CriticalFK.P402Levels
import CriticalFK.P421Clock

noncomputable section
open scoped BigOperators ENNReal Classical
namespace CriticalFK.P400
open S21

lemma packed_records {lambda : ℝ} (hl : 0 < lambda) (hl' : lambda < 1 / 2)
    (d R : ℕ) (hR : 2 ≤ R) :
    ∃ B W M A : ℝ, 0 < B ∧ 1 ≤ W ∧ 4 ≤ M ∧ 0 < A ∧
    ∀ (s : Scales) (m : ℕ) (x w : Fin m → ℝ) (requests : ℕ → Finset (Fin m)),
      s.R = R → (R : ℝ) ≤ s.r (s.J + 1) → m ≤ 2 * d →
      Function.Injective x → (∀ i, W ≤ w i ∧ M * w i < x i) →
      (∀ j ≤ s.J, ∀ i ∈ requests j, w i ≤ s.P (j + 1) ∧ A * s.P j < x i) →
      (∀ j ≤ s.J, ∀ i ∈ requests j, ∀ k ∈ requests j, i ≠ k →
        A * s.P j < |x i - x k|) →
      F10.recordsMass x w ≤ ENNReal.ofReal (Real.exp
        (B - lambda * s.g * ∑ j ∈ Finset.range (s.J + 1), ((requests j).card : ℝ))) := by
  obtain ⟨B₀, W, hB₀, hW, Hb⟩ := records_budget hl hl'
  have pack (m : Fin (2 * d + 1)) := P409.U11_3_DepthPacking_of m.val R hR
  choose M A D hM hA hD HP using pack
  let MM := 4 + ∑ i, M i
  let AA := 1 + ∑ i, A i
  let DD := ∑ i, D i
  have hm (i) : M i ≤ MM := by
    have := Finset.single_le_sum (s := Finset.univ) (f := M)
      (fun j _ => (by linarith [hM j] : 0 ≤ M j)) (Finset.mem_univ i)
    dsimp only [MM]
    linarith
  have ha (i) : A i ≤ AA := by
    have := Finset.single_le_sum (s := Finset.univ) (f := A)
      (fun j _ => (hA j).le) (Finset.mem_univ i)
    dsimp only [AA]
    linarith
  have hd (i) : D i ≤ DD :=
    Finset.single_le_sum (fun j _ => (hD j).le) (Finset.mem_univ i)
  have hdd : 0 ≤ DD := Finset.sum_nonneg fun i _ => (hD i).le
  have hcoef : 0 < B₀ + lambda * DD := by positivity
  refine ⟨1 + (B₀ + lambda * DD) * (2 * d), W, MM, AA, by positivity, hW,
    by dsimp [MM]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => by linarith [hM i]),
    by dsimp [AA]; have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => (hA i).le); linarith, ?_⟩
  intro s m x w requests hsR hr hmd hx hw hreq hsep
  let i : Fin (2 * d + 1) := ⟨m, by omega⟩
  have hwpos (j) : 0 < w j := by linarith [hW, (hw j).1]
  have hP (j) (hj : j ≤ s.J + 1) : 0 < s.P j :=
    P409.P_pos s (by omega) (by simpa [hsR] using hr) j hj
  obtain ⟨hg, hgs, -, hbudget⟩ := HP i s x w requests hsR hr
    (fun j => ⟨hwpos j, (mul_le_mul_of_nonneg_right (hm i) (hwpos j).le).trans_lt (hw j).2⟩)
    hx (fun j hj k hk => ⟨(hreq j hj k hk).1,
      (mul_le_mul_of_nonneg_right (ha i) (hP j (by omega)).le).trans_lt (hreq j hj k hk).2⟩)
    (fun j hj k hk l hl hkl =>
      (mul_le_mul_of_nonneg_right (ha i) (hP j (by omega)).le).trans_lt (hsep j hj k hk l hl hkl))
  refine (Hb m x w _ hx (fun i => (hw i).1) hg hgs).trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hcount : (m : ℝ) ≤ 2 * d := by exact_mod_cast hmd
  have hc := mul_le_mul_of_nonneg_left hcount hcoef.le
  have hdc := mul_le_mul_of_nonneg_right (hd i) (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  dsimp only [i] at hbudget hdc
  nlinarith

lemma probe_threshold (C W : ℝ) (hC : 0 < C) :
    ∃ t : ℝ, 1 < t ∧ ∀ (s : Scales), 2 ≤ s.R → t ≤ s.r (s.J + 1) →
      ∀ j ≤ s.J, W ≤ C * s.P j := by
  refine ⟨max P421.clockThreshold (max 2 (W / C)), ?_, ?_⟩
  · have := le_max_left (2 : ℝ) (W / C)
    have := le_max_right P421.clockThreshold (max 2 (W / C))
    linarith
  intro s hR ht j hj
  have ht0 : 0 < max P421.clockThreshold (max 2 (W / C)) := by
    have := P421.clockThreshold_two
    have := le_max_left P421.clockThreshold (max 2 (W / C))
    linarith
  have hr := P402.r_lower s hR ht0 ht (show j ≤ s.J + 1 by omega)
  have hclock : P421.clockThreshold ≤ s.r j := (le_max_left _ _).trans hr
  have hW : W / C ≤ s.r j := (le_max_right 2 _).trans ((le_max_right _ _).trans hr)
  have hscale := P421.scale_above_time hclock
  have he : P421.scale (s.r j) = s.P j := rfl
  rw [he] at hscale
  exact (div_le_iff₀ hC).mp (hW.trans hscale) |>.trans_eq (mul_comm _ _)

lemma raw_obstructions {lambda C c L : ℝ} {d R : ℕ}
    (B W M A : ℝ) (hB : 0 < B) (hW : 1 ≤ W)
    (H : ∀ (s : Scales) (m : ℕ) (x w : Fin m → ℝ) (requests : ℕ → Finset (Fin m)),
      s.R = R → (R : ℝ) ≤ s.r (s.J + 1) → m ≤ 2 * d →
      Function.Injective x → (∀ i, W ≤ w i ∧ M * w i < x i) →
      (∀ j ≤ s.J, ∀ i ∈ requests j, w i ≤ s.P (j + 1) ∧ A * s.P j < x i) →
      (∀ j ≤ s.J, ∀ i ∈ requests j, ∀ k ∈ requests j, i ≠ k →
        A * s.P j < |x i - x k|) →
      F10.recordsMass x w ≤ ENNReal.ofReal (Real.exp
        (B - lambda * s.g * ∑ j ∈ Finset.range (s.J + 1), ((requests j).card : ℝ))))
    (s : Scales) (q : PathRequests) (n p Ko Ki : ℕ)
    (hsR : s.R = R) (hr : (R : ℝ) ≤ s.r (s.J + 1))
    (hp : q.Placed s d p Ko Ki C c L M A)
    (hwidth : ∀ a i, W ≤ q.width s C a i) :
    rawIntegral n (fun z => if q.Tests s C c z then 1 else 0) ≤
      ENNReal.ofReal (Real.exp (2 * B - lambda * s.g * Ko)) := by
  have hrecords (a) := H s (q.count a) (q.depth a) (q.width s C a) (q.charged a)
    hsR hr (hp.2.2.2.2.2.1 a).1 (hp.2.2.2.2.2.1 a).2.1
    (fun i => ⟨hwidth a i, ((hp.2.2.2.2.2.1 a).2.2 i).2.1⟩)
    (fun j hj i hi => ⟨(hp.2.2.2.2.2.2.1 a j hj i hi).1,
      (hp.2.2.2.2.2.2.1 a j hj i hi).2.1⟩)
    (fun j hj i hi k hk hik => (hp.2.2.2.2.2.2.1 a j hj i hi).2.2 k hk hik)
  calc
    _ ≤ rawIntegral n (fun z => if ∀ a i,
        F10.recordIn (fun k => if (z k).1 = a then (z k).2 else 0)
          (q.depth a i) (q.width s C a i) then 1 else 0) := by
      apply ENNReal.tsum_le_tsum
      intro z
      apply mul_le_mul_of_nonneg_left _ zero_le
      dsimp only
      split_ifs with h h' h'
      · exact le_rfl
      · exact False.elim (h' h.1)
      all_goals exact zero_le
    _ ≤ ∏ a, F10.recordsMass (q.depth a) (q.width s C a) := raw_records n _ _ _
    _ ≤ ∏ a : Fin 2, ENNReal.ofReal (Real.exp (B - lambda * s.g *
        ∑ j ∈ Finset.range (s.J + 1), ((q.charged a j).card : ℝ))) :=
      Finset.prod_le_prod fun a _ => hrecords a
    _ = _ := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum]
      have he : (Ko : ℝ) = ∑ a : Fin 2, ∑ j ∈ Finset.range (s.J + 1), ((q.charged a j).card : ℝ) := by
        rw [← hp.2.2.2.1]
        simp [PathRequests.obstructions]
      rw [he, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        Finset.mul_sum]
      norm_num

end CriticalFK.P400
