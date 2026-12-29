import CriticalFK.P1925Defs
import CriticalFK.P1598Sum
import Mathlib.Analysis.Normed.Group.Tannery

/-! P1925: the mass of late words is continuous in the law of the letters (dominated convergence; the bound is geometric, since beyond
the letter number M one letter of positive probability is missing). -/
noncomputable section
open Set Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1925

/-- Words which miss the letter z from the place M on, but for the last letter. -/
theorem late_summable {A : Type} [Fintype A] {P : A → ℝ} (hP : ∀ a, 0 ≤ P a) (z : A) (M : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hr : ∑ a, (if a = z then 0 else P a) ≤ r) :
    Summable fun l : List A => if ∀ i, M ≤ i → i + 1 < l.length → l[i]? ≠ some z then (l.map P).prod else 0 := by
  rw [← (List.equivSigmaTuple (α := A)).symm.summable_iff]
  set K := max 1 ((∑ a, P a) / r) with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKr : ∑ a, P a ≤ r * K := by
    have := le_max_right 1 ((∑ a, P a) / r)
    rw [div_le_iff₀ hr0] at this
    linarith
  let f : (n : ℕ) → Fin n → A → ℝ := fun n i a => if M ≤ i.val ∧ i.val + 1 < n ∧ a = z then 0 else P a
  have hf0 : ∀ n i a, 0 ≤ f n i a := fun n i a => by simp only [f]; split_ifs; exacts [le_rfl, hP a]
  have e : ∀ (n : ℕ) (v : Fin n → A), (if ∀ i, M ≤ i → i + 1 < (List.ofFn v).length → (List.ofFn v)[i]? ≠ some z then
      ((List.ofFn v).map P).prod else 0) = ∏ i, f n i (v i) := by
    intro n v
    split_ifs with h
    · rw [List.map_ofFn, List.prod_ofFn]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [f, Function.comp_apply]
      rw [ite_eq_right]
      rintro ⟨h1, h2, h3⟩
      exact h i.val h1 (by simpa using h2) (by simp [h3])
    · push Not at h
      obtain ⟨i, h1, h2, h3⟩ := h
      have hi : i < n := by simp at h2; omega
      refine (Finset.prod_eq_zero (Finset.mem_univ ⟨i, hi⟩) ?_).symm
      simp only [f]
      rw [ite_eq_left]
      refine ⟨h1, by simpa using h2, ?_⟩
      simpa [hi] using h3
  have hs : ∀ n, ∑ v : Fin n → A, ∏ i, f n i (v i) ≤ r ^ n * K ^ (M + 1) := by
    intro n
    rw [← Fintype.prod_sum]
    calc ∏ i : Fin n, ∑ a, f n i a ≤ ∏ i : Fin n, r * (if i.val ∈ insert (n - 1) (Finset.range M) then K else 1) := by
          refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun a _ => hf0 _ _ _) fun i _ => ?_
          by_cases h : i.val ∈ insert (n - 1) (Finset.range M)
          · rw [ite_eq_left h]
            refine le_trans (Finset.sum_le_sum fun a _ => ?_) hKr
            simp only [f]; split_ifs; exacts [hP a, le_rfl]
          · rw [ite_eq_right h, mul_one]
            simp only [Finset.mem_insert, Finset.mem_range, not_or, not_lt] at h
            refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) hr
            have h1 : i.val + 1 < n := by have := i.2; omega
            simp only [f, h.2, h1, true_and]
      _ = r ^ n * ∏ i : Fin n, (if i.val ∈ insert (n - 1) (Finset.range M) then K else 1) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ r ^ n * K ^ (M + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Fin.prod_univ_eq_prod_range (fun i => if i ∈ insert (n - 1) (Finset.range M) then K else 1) n, Finset.prod_ite_mem,
            Finset.prod_const]
          refine pow_le_pow_right₀ hK1 ((Finset.card_le_card Finset.inter_subset_right).trans ((Finset.card_insert_le _ _).trans ?_))
          rw [Finset.card_range]
  rw [summable_sigma_of_nonneg]
  · refine ⟨fun n => Summable.of_finite, ?_⟩
    refine Summable.of_nonneg_of_le (fun n => tsum_nonneg fun v => ?_) (fun n => ?_)
      ((summable_geometric_of_lt_one hr0.le hr1).mul_right (K ^ (M + 1)))
    · change 0 ≤ (if ∀ i, M ≤ i → i + 1 < (List.ofFn v).length → (List.ofFn v)[i]? ≠ some z then ((List.ofFn v).map P).prod else 0)
      rw [e]; exact Finset.prod_nonneg fun i _ => hf0 _ _ _
    · refine le_trans (le_of_eq ?_) (hs n)
      rw [tsum_fintype]
      exact Finset.sum_congr rfl fun v _ => e n v
  · rintro ⟨n, v⟩
    change 0 ≤ (if ∀ i, M ≤ i → i + 1 < (List.ofFn v).length → (List.ofFn v)[i]? ≠ some z then ((List.ofFn v).map P).prod else 0)
    rw [e]; exact Finset.prod_nonneg fun i _ => hf0 _ _ _

/-- Products of summable functions on a finite product. -/
theorem summable_pi {ι A : Type} [Fintype ι] {g : ι → A → ℝ} (h0 : ∀ b a, 0 ≤ g b a) (h : ∀ b, Summable (g b)) :
    Summable fun w : ι → A => ∏ b, g b (w b) := by
  have h1 : ∑' w : ι → A, ∏ b, ENNReal.ofReal (g b (w b)) ≠ ⊤ := by
    rw [P1598.tsum_pi fun b a => ENNReal.ofReal (g b a)]
    exact ENNReal.prod_ne_top fun b _ => (h b).tsum_ofReal_ne_top
  refine (ENNReal.summable_toReal h1).congr fun w => ?_
  rw [ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun b _ => ENNReal.toReal_ofReal (h0 _ _)

theorem list_prod_le {A : Type} {p P : A → ℝ} (h0 : ∀ a, 0 ≤ p a) (h : ∀ a, p a ≤ P a) (l : List A) :
    0 ≤ (l.map p).prod ∧ (l.map p).prod ≤ (l.map P).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact ⟨mul_nonneg (h0 a) ih.1, mul_le_mul (h a) ih.2 ih.1 ((h0 a).trans (h a))⟩

theorem wordSums : WordSums := by
  intro ι _ q M Z p₀ hp₀ hZ ε hε
  let A := Option (Fin q)
  -- the smallest probability of a letter which is waited for
  obtain ⟨μ, hμ, hμ1, hμZ⟩ : ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧ ∀ b, ∀ z ∈ Z b, μ ≤ p₀ b (some z) := by
    have : ∃ μ : ℝ, 0 < μ ∧ ∀ q : (b : ι) × {z // z ∈ Z b}, μ ≤ p₀ q.1 (some q.2.1) := by
      rcases isEmpty_or_nonempty ((b : ι) × {z // z ∈ Z b}) with h | h
      · exact ⟨1, one_pos, fun q => (h.false q).elim⟩
      · obtain ⟨q₁, hq⟩ := Finite.exists_min fun q : (b : ι) × {z // z ∈ Z b} => p₀ q.1 (some q.2.1)
        exact ⟨_, hZ _ _ q₁.2.2, hq⟩
    obtain ⟨μ, h1, h2⟩ := this
    exact ⟨min μ (1/2), by positivity, (min_le_right _ _).trans_lt (by norm_num), fun b z hz => (min_le_left _ _).trans (h2 ⟨b, z, hz⟩)⟩
  have hcard : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  let η : ℝ := μ / (2 * Fintype.card A)
  have hη : 0 < η := by positivity
  have hηc : Fintype.card A * η = μ / 2 := by simp only [η]; field_simp
  let P : ι → A → ℝ := fun b a => p₀ b a + η
  have hP : ∀ b a, 0 ≤ P b a := fun b a => add_nonneg ((hp₀ b).1 a) hη.le
  let one : ι → List A → Prop := fun b l => l.length ≤ M ∨ ∃ z ∈ Z b, ∀ i, M ≤ i → i + 1 < l.length → l[i]? ≠ some (some z)
  let g : ι → List A → ℝ := fun b l => if one b l then (l.map (P b)).prod else 0
  have hprod : ∀ b (l : List A), 0 ≤ (l.map (P b)).prod := fun b l => (list_prod_le (hP b) (fun _ => le_rfl) l).1
  have hg0 : ∀ b l, 0 ≤ g b l := fun b l => by simp only [g]; split_ifs; exacts [hprod b l, le_rfl]
  have hgs : ∀ b, Summable (g b) := by
    intro b
    have s1 : Summable fun l : List A => if l.length ≤ M then (l.map (P b)).prod else 0 := by
      refine summable_of_hasFiniteSupport ((List.finite_length_le A M).subset fun l hl => ?_)
      by_contra h
      exact hl (ite_eq_right h)
    have s2 : ∀ z ∈ Z b, Summable fun l : List A => if ∀ i, M ≤ i → i + 1 < l.length → l[i]? ≠ some (some z) then (l.map (P b)).prod else 0 := by
      intro z hz
      refine late_summable (hP b) (some z) M (r := 1 - μ / 2) (by linarith) (by linarith) ?_
      have e : ∑ a, (if a = some z then 0 else P b a) = ∑ a, P b a - P b (some z) := by
        rw [eq_sub_iff_add_eq, ← Finset.sum_erase_add _ _ (Finset.mem_univ (some z)), ← Finset.sum_erase_add _ _ (Finset.mem_univ (some z))]
        simp only [ite_true, add_zero]
        congr 1
        exact Finset.sum_congr rfl fun a ha => ite_eq_right (Finset.ne_of_mem_erase ha)
      refine le_trans (le_of_eq ((Finset.sum_congr rfl fun a _ => by split_ifs <;> rfl).trans e)) ?_
      rw [Finset.sum_add_distrib, (hp₀ b).2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hηc]
      have := hμZ b z hz
      simp only [P]
      linarith
    refine Summable.of_nonneg_of_le (hg0 b) (fun l => ?_) (s1.add (summable_sum s2))
    have a0 : 0 ≤ ∑ z ∈ Z b, (if ∀ i, M ≤ i → i + 1 < l.length → l[i]? ≠ some (some z) then (l.map (P b)).prod else 0) :=
      Finset.sum_nonneg fun z _ => by split_ifs; exacts [hprod b l, le_rfl]
    simp only [g]
    split_ifs with h h1 h1
    · linarith
    · obtain ⟨z, hz, h2⟩ := h.resolve_left h1
      rw [zero_add]
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun z _ => ?_) hz)
      · rw [ite_eq_left h2]
      · split_ifs; exacts [hprod b l, le_rfl]
    · exact add_nonneg (hprod b l) a0
    · linarith
  let G : (ι → List A) → ℝ := fun w => ∏ b, g b (w b)
  have hG : Summable G := summable_pi hg0 hgs
  let D : Set (ι → List A) := {w | Late M Z w}
  -- the bound
  have hb : ∀ p, IsLaw p → (∀ b a, p b a ≤ P b a) → ∀ w ∈ D, 0 ≤ wordMass p w ∧ wordMass p w ≤ G w := by
    intro p hp hle w hw
    refine ⟨Finset.prod_nonneg fun b _ => (list_prod_le (hp b).1 (hle b) _).1, Finset.prod_le_prod₀ (fun b _ => (list_prod_le (hp b).1 (hle b) _).1) fun b _ => ?_⟩
    simp only [g]
    rw [ite_eq_left (show one b (w b) from hw b)]
    exact (list_prod_le (hp b).1 (hle b) _).2
  have hP0 : ∀ b a, p₀ b a ≤ P b a := fun b a => by simp only [P]; linarith
  have hGD : Summable fun w : D => G w := hG.subtype D
  let 𝓕 : Filter (ι → A → ℝ) := 𝓝 p₀ ⊓ 𝓟 {p | IsLaw p}
  have hev : ∀ᶠ p in 𝓕, IsLaw p ∧ ∀ b a, p b a ≤ P b a := by
    refine (eventually_inf_principal.2 (.of_forall fun p hp => hp)).and (Filter.Eventually.filter_mono inf_le_left ?_)
    refine eventually_all.2 fun b => eventually_all.2 fun a => ?_
    have : Tendsto (fun p : ι → A → ℝ => p b a) (𝓝 p₀) (𝓝 (p₀ b a)) := ((continuous_apply a).comp (continuous_apply b)).tendsto p₀
    exact (this.eventually (gt_mem_nhds (show p₀ b a < P b a by simp only [P]; linarith))).mono fun p hp => hp.le
  have hT : Tendsto (fun p => ∑' w : D, |wordMass p w.1 - wordMass p₀ w.1|) 𝓕 (𝓝 (∑' w : D, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun w : D => 2 * G w) (hGD.mul_left 2) (fun w => ?_) ?_
    · have hc : Continuous fun p : ι → A → ℝ => |wordMass p w.1 - wordMass p₀ w.1| := by
        have : Continuous fun p : ι → A → ℝ => wordMass p w.1 := by
          unfold wordMass
          refine continuous_finsetProd _ fun b _ => ?_
          exact continuous_list_prod _ fun a _ => (continuous_apply a).comp (continuous_apply b)
        exact (this.sub continuous_const).abs
      have := hc.tendsto p₀
      rw [sub_self, abs_zero] at this
      exact this.mono_left inf_le_left
    · filter_upwards [hev] with p hp w
      have h1 := hb p hp.1 hp.2 w.1 w.2
      have h2 := hb p₀ hp₀ hP0 w.1 w.2
      rw [Real.norm_eq_abs, abs_abs, abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  rw [tsum_zero] at hT
  have hfin := (hT.eventually (gt_mem_nhds hε)).and hev
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 (eventually_inf_principal.1 hfin)
  refine ⟨δ / 2, by positivity, fun p hp hpd L hL => ?_⟩
  obtain ⟨h1, -, h2⟩ := hδ' (y := p) (by
    refine lt_of_le_of_lt ((dist_pi_le_iff (by positivity)).2 fun b => (dist_pi_le_iff (by positivity)).2 fun a => ?_) (half_lt_self hδ)
    rw [Real.dist_eq]; exact hpd b a) hp
  have hLD : L ⊆ D := fun w hw => hL w hw
  have sD : ∀ p, IsLaw p → (∀ b a, p b a ≤ P b a) → Summable (fun w : D => wordMass p w) := fun p hp hle =>
    Summable.of_nonneg_of_le (fun w => (hb p hp hle w.1 w.2).1) (fun w => (hb p hp hle w.1 w.2).2) hGD
  have sL : ∀ {f : (ι → List A) → ℝ}, Summable (fun w : D => f w) → Summable (fun w : L => f w) := fun {f} hf =>
    hf.comp_injective (Set.inclusion_injective hLD)
  refine ⟨sL (sD p hp h2), ?_⟩
  have s0 : Summable fun w : D => |wordMass p w.1 - wordMass p₀ w.1| := ((sD p hp h2).sub (sD p₀ hp₀ hP0)).abs
  rw [← (sL (sD p hp h2)).tsum_sub (sL (sD p₀ hp₀ hP0))]
  have s1 : Summable fun w : L => |wordMass p w.1 - wordMass p₀ w.1| := sL (f := fun w => |wordMass p w - wordMass p₀ w|) s0
  calc _ ≤ ∑' w : L, |wordMass p w.1 - wordMass p₀ w.1| := by
        have := norm_tsum_le_tsum_norm (f := fun w : L => wordMass p w.1 - wordMass p₀ w.1) s1
        simpa only [Real.norm_eq_abs] using this
    _ ≤ ∑' w : D, |wordMass p w.1 - wordMass p₀ w.1| :=
        Summable.tsum_le_tsum_of_inj (Set.inclusion hLD) (Set.inclusion_injective hLD) (fun _ _ => abs_nonneg _) (fun _ => le_rfl) s1 s0
    _ ≤ ε := h1.le

end CriticalFK.P1925
#print axioms CriticalFK.P1925.wordSums
