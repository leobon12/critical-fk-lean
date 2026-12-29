import CriticalFK.P129Wl
import CriticalFK.P129Mod

/-! P129: for an interior metric `D` on an open set and a continuous positive finite weight `w`, the
weighted intrinsic distance is an interior metric, and its length is the weighted length. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace CriticalFK.P129
open CriticalFK.S06 CriticalFK.P120

variable {D : ℂ → ℂ → ℝ≥0∞} {U K : Set ℂ} {w : ℂ → ℝ≥0∞}

/-- Paths from a compact set cost at least a multiple of the distance, or a fixed amount. -/
theorem weighted_lower (hD : InteriorMetric U D) (hU : IsOpen U) (hw : ContinuousOn w U)
    (hK : IsCompact K) (hKU : K ⊆ U) {c : ℝ≥0∞} (hc : ∀ x ∈ K, c < w x) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ U, ∀ q : InteriorPath U, q.1 0 = x → q.1 1 = y →
      c * min (D x y) (ENNReal.ofReal δ) ≤ weightedLength D w q.1 := by
  have hO : IsOpen (U ∩ w ⁻¹' Ioi c) := hw.isOpen_inter_preimage hU isOpen_Ioi
  obtain ⟨ρ, hρ, hsub⟩ := hK.exists_cthickening_subset_open hO fun x hx => ⟨hKU hx, hc x hx⟩
  obtain ⟨δ, hδ, hsm⟩ := uniform_small hD hK hKU hρ
  refine ⟨δ, hδ, fun x hx y hy q q0 q1 => ?_⟩
  have hin : ∀ z, dist x z ≤ ρ → c ≤ w z := fun z hz =>
    (hsub (Metric.mem_cthickening_of_dist_le z x ρ K hx (by rwa [dist_comm]))).2.le
  by_cases hex : ∃ s ∈ Icc (0 : ℝ) 1, ρ ≤ dist x (q.1 s)
  · obtain ⟨s, hs, hsd, hle⟩ := first_exit hρ q0 hex
    refine le_trans ?_ (le_weightedLength_piece D w q.1 hs)
    refine mul_le_mul' (le_iInf₂ fun u hu => hin _ (hle u hu)) ((min_le_right _ _).trans ?_)
    refine le_trans ?_ (dist_le_length D q.1 hs.1)
    rw [q0]
    by_contra hcon
    exact absurd (hsm x hx _ (q.2 s hs) (not_le.mp hcon)) (by rw [hsd]; exact lt_irrefl _)
  · push Not at hex
    refine le_trans ?_ (le_weightedLength_piece D w q.1 (b := 1) ⟨zero_le_one, le_rfl⟩)
    refine mul_le_mul' (le_iInf₂ fun u hu => hin _ (hex u hu).le) ((min_le_left _ _).trans ?_)
    have := dist_le_length D q.1 zero_le_one
    rwa [q0, q1] at this

/-- Subpath of an interior path. -/
def sub (p : InteriorPath U) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : InteriorPath U :=
  ⟨⟨piece p.1 a b, by unfold piece; fun_prop⟩, fun r hr => p.2 _
    ⟨by nlinarith [hr.1], by nlinarith [hr.2, hr.1]⟩⟩

theorem weightedLength_sub_le (p : InteriorPath U) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) : weightedLength D w (sub p ha hab.le hb).1 ≤ wl D w p.1 a b := by
  rw [weightedLength_eq_wl]
  have := wl_affine_le (D := D) (w := w) (p := p.1) (sub_pos.mpr hab) a 0 1
  have e : (fun t => p.1 ((b - a) * t + a)) = ⇑(sub p ha hab.le hb).1 := by
    funext t
    show _ = p.1 (a + t * (b - a))
    congr 1; ring
  rw [e] at this
  simpa using this

theorem const_weighted (hdiag : ∀ x ∈ U, D x x = 0) {x : ℂ} (hx : x ∈ U) :
    weightedDistance U D w x x = 0 := by
  refine le_antisymm ?_ bot_le
  let p : InteriorPath U := ⟨ContinuousMap.const ℝ x, fun _ _ => hx⟩
  refine (iInf_le_of_le p (iInf_le_of_le rfl (iInf_le_of_le rfl le_rfl))).trans (le_of_eq ?_)
  simp [weightedLength, length, p, hdiag x hx]

theorem weightedDistance_le_wl (hdiag : ∀ x ∈ U, D x x = 0) (p : InteriorPath U) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    weightedDistance U D w (p.1 a) (p.1 b) ≤ wl D w p.1 a b := by
  rcases hab.eq_or_lt with rfl | h
  · rw [const_weighted hdiag (p.2 a ⟨ha, hb⟩)]; exact bot_le
  · refine le_trans (iInf_le_of_le (sub p ha h.le hb) (iInf_le_of_le ?_ (iInf_le_of_le ?_ le_rfl)))
      (weightedLength_sub_le p ha h hb)
    · show p.1 (a + 0 * (b - a)) = _; simp
    · show p.1 (a + 1 * (b - a)) = _; simp

theorem length_weighted_le (hdiag : ∀ x ∈ U, D x x = 0) (p : InteriorPath U) :
    length (weightedDistance U D w) p.1 0 1 ≤ weightedLength D w p.1 := by
  rw [weightedLength_eq_wl]
  refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun hn => ?_
  refine le_trans (Finset.sum_le_sum fun i hi => ?_) (sum_wl_le n t ht h0.ge hn.le)
  have hi := Finset.mem_range.mp hi
  exact weightedDistance_le_wl hdiag p (h0 ▸ ht (Nat.zero_le i)) (ht (Nat.le_succ i)) (hn ▸ ht hi)

/-- The distance between two points of a path is at most the sum over an equal partition. -/
theorem dist_le_sum (hdiag : ∀ x ∈ U, D x x = 0)
    (htri : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, D x z ≤ D x y + D y z) (t : ℕ → ℂ) (n : ℕ)
    (h : ∀ i ≤ n, t i ∈ U) : D (t 0) (t n) ≤ ∑ i ∈ Finset.range n, D (t i) (t (i + 1)) := by
  induction n with
  | zero => simp [hdiag _ (h 0 le_rfl)]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (htri _ (h 0 (Nat.zero_le _)) _ (h n (Nat.le_succ n)) _ (h _ le_rfl)).trans
      (add_le_add_left (ih fun i hi => h i (hi.trans (Nat.le_succ n))) _)

theorem le_length_weighted (hD : InteriorMetric U D) (hU : IsOpen U) (hw : ContinuousOn w U)
    (p : InteriorPath U) :
    weightedLength D w p.1 ≤ length (weightedDistance U D w) p.1 0 1 := by
  refine iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h0 => iSup_le fun hn => ?_
  refine le_trans (Finset.sum_le_sum fun i hi => ?_) (sum_length_le _ p.1 n t ht h0.ge hn.le)
  have hi := Finset.mem_range.mp hi
  have ha : 0 ≤ t i := h0 ▸ ht (Nat.zero_le i)
  have hb : t (i + 1) ≤ 1 := hn ▸ ht hi
  set a := t i
  set b := t (i + 1)
  refine ENNReal.mul_le_of_forall_lt fun c hc L hL => ?_
  have hsubI : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb
  have hK : IsCompact (p.1 '' Icc a b) := isCompact_Icc.image p.1.continuous
  have hKU : p.1 '' Icc a b ⊆ U := by rintro _ ⟨u, hu, rfl⟩; exact p.2 u (hsubI hu)
  have hcK : ∀ x ∈ p.1 '' Icc a b, c < w x := by
    rintro _ ⟨u, hu, rfl⟩; exact hc.trans_le (iInf₂_le u hu)
  obtain ⟨δ, hδ, hlow⟩ := weighted_lower hD hU hw hK hKU hcK
  obtain ⟨r, hr, hcl⟩ := uniform_close hD hK hKU (ENNReal.ofReal_pos.mpr hδ)
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (p.1.continuous.continuousOn (s := Icc a b))) r hr
  have hE : ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, dist s s' < η →
      c * D (p.1 s) (p.1 s') ≤ weightedDistance U D w (p.1 s) (p.1 s') := by
    intro s hs s' hs' hss
    have h1 := hcl _ (mem_image_of_mem _ hs) _ (mem_image_of_mem _ hs') (huc s hs s' hs' hss)
    refine le_iInf fun q => le_iInf fun q0 => le_iInf fun q1 => ?_
    have := hlow _ (mem_image_of_mem _ hs) _ (p.2 _ (hsubI hs')) q q0 q1
    rwa [min_eq_left h1.le] at this
  have hpair : ∀ s s', a ≤ s → s ≤ s' → s' ≤ b →
      c * D (p.1 s) (p.1 s') ≤ length (weightedDistance U D w) p.1 s s' := by
    intro s s' h1 h2 h3
    obtain ⟨N, hN⟩ := exists_nat_gt ((s' - s) / η)
    have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg (by linarith) hη.le) hN
    let v : ℕ → ℝ := fun j => s + j * ((s' - s) / N)
    have hstep : 0 ≤ (s' - s) / N := div_nonneg (by linarith) hN0.le
    have hvm : Monotone v := fun j k hjk => by
      have : (j : ℝ) ≤ k := by exact_mod_cast hjk
      simp only [v]; nlinarith
    have hv0 : v 0 = s := by simp [v]
    have hvN : v N = s' := by simp only [v]; field_simp; ring
    have hvI : ∀ j ≤ N, v j ∈ Icc a b := fun j hj =>
      ⟨h1.trans (hv0 ▸ hvm (Nat.zero_le j)), (hvN ▸ hvm hj : v j ≤ s').trans h3⟩
    have hd := dist_le_sum hD.1 hD.2.2.2.1 (fun j => p.1 (v j)) N
      fun j hj => p.2 _ (hsubI (hvI j hj))
    simp only [hv0, hvN] at hd
    refine (mul_le_mul_right hd c).trans ?_
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun j hj => ?_)
      (sum_le_length (weightedDistance U D w) p.1 N v hvm hv0.ge hvN.le)
    have hj := Finset.mem_range.mp hj
    refine hE _ (hvI j hj.le) _ (hvI (j + 1) hj) ?_
    rw [Real.dist_eq]
    have : v j - v (j + 1) = -((s' - s) / N) := by simp only [v]; push_cast; ring
    rw [this, abs_neg, abs_of_nonneg hstep, div_lt_iff₀ hN0]
    rwa [div_lt_iff₀ hη, mul_comm] at hN
  simp only [length, lt_iSup_iff] at hL
  obtain ⟨m, u, hu, u0, um, hLu⟩ := hL
  refine (mul_le_mul_right hLu.le c).trans ?_
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun j hj => ?_)
    (sum_length_le (weightedDistance U D w) p.1 m u hu u0.ge um.le)
  have hj := Finset.mem_range.mp hj
  exact hpair _ _ (u0 ▸ hu (Nat.zero_le j)) (hu (Nat.le_succ j)) (um ▸ hu hj)

/-- **Length in the weighted distance is the weighted length.** -/
theorem length_weighted (hD : InteriorMetric U D) (hU : IsOpen U) (hw : ContinuousOn w U)
    (p : InteriorPath U) :
    length (weightedDistance U D w) p.1 0 1 = weightedLength D w p.1 :=
  le_antisymm (length_weighted_le hD.1 p) (le_length_weighted hD hU hw p)

end CriticalFK.P129
