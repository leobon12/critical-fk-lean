import CriticalFK.P201Hit

/-! P201: **the boundary arcs of the nodes which keep one boundary ray shrink uniformly.** -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (shore)
open scoped ENNReal Classical
namespace CriticalFK.P201
open CriticalFK.P25 CriticalFK.P25.Tr

/-- The coordinate of a boundary point. -/
def th (z : Sph) : ℝ := (cayley z).re

/-- The boundary point with a given coordinate. -/
def gp (s : ℝ) : ℝ := -√(2 / (1 - s) - 1)

theorem gp_spec {s : ℝ} (h1 : -1 < s) (h2 : s < 1) : gp s < 0 ∧ th (realPt (gp s)) = s := by
  have h3 : 0 < 1 - s := by linarith
  have h4 : 0 < 2 / (1 - s) - 1 := by rw [sub_pos, one_lt_div h3]; linarith
  refine ⟨neg_lt_zero.2 (Real.sqrt_pos.2 h4), ?_⟩
  unfold th gp
  rw [cay_re, neg_sq, Real.sq_sqrt h4.le, sub_add_cancel]
  field_simp; ring

/-- Points with close coordinates have close images. -/
theorem unif {G : Sph → ℂ} (hG : ContinuousOn G (shore .left)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η, 0 < η ∧ ∀ a ∈ shore .left, ∀ b ∈ shore .left, |th a - th b| < η → dist (G a) (G b) < δ := by
  have hcS : IsCompact (shore .left) := isClosed_closure.isCompact
  have hsc : shore .left ⊆ closure half := N5_3Fin.shore_subset
  have hth : ContinuousOn th (shore .left) :=
    Complex.continuous_re.comp_continuousOn (MoT.S26TR7.continuousOn_cayley.mono hsc)
  have hP := hcS.prod hcS
  have h1 : ContinuousOn (fun x : Sph × Sph => dist (G x.1) (G x.2)) (shore .left ×ˢ shore .left) := by
    have a1 : ContinuousOn (fun x : Sph × Sph => G x.1) (shore .left ×ˢ shore .left) :=
      hG.comp continuousOn_fst fun x hx => hx.1
    have a2 : ContinuousOn (fun x : Sph × Sph => G x.2) (shore .left ×ˢ shore .left) :=
      hG.comp continuousOn_snd fun x hx => hx.2
    exact continuous_dist.comp_continuousOn (a1.prodMk a2)
  have h2 : ContinuousOn (fun x : Sph × Sph => |th x.1 - th x.2|) (shore .left ×ˢ shore .left) :=
    ((hth.comp continuousOn_fst fun x hx => hx.1).sub (hth.comp continuousOn_snd fun x hx => hx.2)).abs
  set K := (shore .left ×ˢ shore .left) ∩ (fun x : Sph × Sph => dist (G x.1) (G x.2)) ⁻¹' Ici δ with hK
  have hKc : IsCompact K := h1.preimage_isClosed_of_isClosed hP.isClosed isClosed_Ici |>.isCompact
  by_cases hne : K.Nonempty
  · obtain ⟨x, hx, hm⟩ := hKc.exists_isMinOn hne (h2.mono inter_subset_left)
    refine ⟨|th x.1 - th x.2|, abs_pos.2 fun e => ?_, fun a ha b hb h => ?_⟩
    · have : x.1 = x.2 := cay_inj_left hx.1.1 hx.1.2 (sub_eq_zero.1 e)
      have h3 : δ ≤ dist (G x.1) (G x.2) := hx.2
      rw [this, dist_self] at h3; linarith
    · by_contra hcon
      exact absurd (hm (show (a, b) ∈ K from ⟨⟨ha, hb⟩, not_lt.1 hcon⟩)) (not_le.2 h)
  · refine ⟨1, one_pos, fun a ha b hb _ => ?_⟩
    by_contra hcon
    exact hne ⟨(a, b), ⟨ha, hb⟩, not_lt.1 hcon⟩

/-- The points of the grid. -/
def gr (N k : ℕ) : ℝ := gp (-1 + 2 * (k : ℝ) / N)

theorem gr_spec {N k : ℕ} (h0 : 0 < k) (h1 : k < N) : gr N k < 0 ∧ th (realPt (gr N k)) = -1 + 2 * (k : ℝ) / N := by
  have hN : (0 : ℝ) < N := by exact_mod_cast h0.trans h1
  have hk : (0 : ℝ) < k := by exact_mod_cast h0
  have hkN : (k : ℝ) < N := by exact_mod_cast h1
  have e : 2 * (k : ℝ) / N < 2 := by rw [div_lt_iff₀ hN]; linarith
  have e' : 0 < 2 * (k : ℝ) / N := by positivity
  exact gp_spec (by linarith) (by linarith)

variable {T : Tr} {B : ℝ} {σ : Side} {l r : ℝ}

theorem Pure.In_tail (hP : Pure T σ l r) {p q : ℝ} (hpq : p < q) {ω : Om} {κ : Nd} : ∀ {ι : Nd}, PL σ (ι ++ κ) →
    ω ∈ In T σ p q (ι ++ κ) → ω ∈ In T σ p q κ
  | [], _, h => h
  | i :: ι, hp, h => by
    obtain ⟨-, hex, x, y, hxy, hy, ex, ey, -⟩ := hP.In_cons hp hpq h
    exact hP.In_tail hpq hp.tail.2 ⟨hex, x, y, hxy.trans hy, hy, ex, ey⟩

/-- **The arcs shrink uniformly.** -/
theorem Pure.arcs (hP : Pure T σ l r) (h : T.Ok B) (hl : -2 < l) (hr : -2 < r) (hσ : σ.select l r < avoid 4) :
    ∀ᵐ ω ∂T.P, ∀ G : Sph → ℂ, ContinuousOn G (shore .left) → ∀ δ : ℝ, 0 < δ → ∃ n₀, ∀ ι : Nd, n₀ ≤ ι.length →
      PL σ ι → ω ∈ T.ex ι → ∀ a b : ℝ, a < 0 → b < 0 →
        dist (G (clf T σ ι ω (realPt a))) (G (clf T σ ι ω (realPt b))) < δ := by
  have h1 : ∀ᵐ ω ∂T.P, ∀ N k : ℕ, 0 < k → k + 1 < N → ∃ n, ∀ ι : Nd, ι.length = n → PL σ ι →
      ω ∉ In T σ (gr N (k + 1)) (gr N k) ι := by
    refine ae_all_iff.2 fun N => ae_all_iff.2 fun k => ?_
    by_cases hk : 0 < k ∧ k + 1 < N
    swap
    · exact ae_of_all _ fun ω h1 h2 => absurd ⟨h1, h2⟩ hk
    obtain ⟨g1, g2⟩ := gr_spec hk.1 (by omega : k < N)
    obtain ⟨g3, g4⟩ := gr_spec (Nat.succ_pos k) hk.2
    have hlt : gr N (k + 1) < gr N k := by
      rw [← cay_lt g1.le g3.le]
      show th _ < th _
      rw [g2, g4]
      have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      push_cast
      gcongr; linarith
    exact (hP.hit h hl hr hσ hlt g1).mono fun ω h _ _ => h
  filter_upwards [h1] with ω hω G hG δ hδ
  obtain ⟨η, hη, hu⟩ := unif hG hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (6 / η)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hNη : 6 / N < η := by rwa [div_lt_comm₀ hN0 hη]
  choose! f hf using fun k (hk : 0 < k ∧ k + 1 < N) => hω N k hk.1 hk.2
  refine ⟨(Finset.range N).sup f, fun ι hι hp hex a b ha hb => ?_⟩
  by_contra hcon
  have hL := hP.kp hp ω hex
  have hsh : ∀ {x : ℝ}, x < 0 → clf T σ ι ω (realPt x) ∈ shore .left := fun hx => hL.shore (mem_shoreL hx.le)
  have hη' : η ≤ |th (clf T σ ι ω (realPt a)) - th (clf T σ ι ω (realPt b))| :=
    not_lt.1 fun h => hcon (hu _ (hsh ha) _ (hsh hb) h)
  clear hcon
  wlog hab : th (clf T σ ι ω (realPt a)) ≤ th (clf T σ ι ω (realPt b)) generalizing a b
  · exact this b a hb ha (by rwa [abs_sub_comm]) (le_of_not_ge hab)
  obtain ⟨ea, a1⟩ := hL.spec ha
  obtain ⟨eb, b1⟩ := hL.spec hb
  rw [abs_of_nonpos (by linarith), ea, eb] at hη'
  set A := th (realPt (rv (clf T σ ι ω) a)) with hA
  set B' := th (realPt (rv (clf T σ ι ω) b)) with hB'
  have hA1 : -1 ≤ A := by
    have h5 : (0 : ℝ) < rv (clf T σ ι ω) a ^ 2 + 1 := by positivity
    have : 2 / (rv (clf T σ ι ω) a ^ 2 + 1) ≤ 2 := by
      rw [div_le_iff₀ h5]; nlinarith [sq_nonneg (rv (clf T σ ι ω) a)]
    show -1 ≤ (cayley _).re
    rw [cay_re]; linarith
  have hB1 : B' < 1 := by
    show (cayley _).re < 1
    rw [cay_re]
    have : 0 < 2 / (rv (clf T σ ι ω) b ^ 2 + 1) := by positivity
    linarith
  -- a cell of the grid between the two points
  set k := ⌊(A + 1) * N / 2⌋₊ + 1 with hk
  have hnn : 0 ≤ (A + 1) * N / 2 := by have : 0 ≤ A + 1 := by linarith
                                       positivity
  have k1 : (A + 1) * N / 2 < k := by rw [hk]; push_cast; exact Nat.lt_floor_add_one _
  have k2 : (k : ℝ) ≤ (A + 1) * N / 2 + 1 := by rw [hk]; push_cast; linarith [Nat.floor_le hnn]
  have k3 : A < -1 + 2 * (k : ℝ) / N := by
    have : A + 1 < 2 * k / N := by rw [lt_div_iff₀ hN0]; linarith
    linarith
  have k4 : -1 + 2 * ((k + 1 : ℕ) : ℝ) / N < B' := by
    have h6 : 2 * ((k + 1 : ℕ) : ℝ) / N ≤ A + 1 + 4 / N := by
      rw [div_le_iff₀ hN0, add_mul, div_mul_cancel₀ _ hN0.ne']; push_cast; linarith
    have h7 : 4 / (N : ℝ) ≤ 6 / N := by gcongr; norm_num
    linarith
  have k5 : k + 1 < N := by
    have : 2 * ((k + 1 : ℕ) : ℝ) / N < 2 := by linarith
    rw [div_lt_iff₀ hN0] at this
    exact_mod_cast (by linarith : ((k + 1 : ℕ) : ℝ) < N)
  have hk0 : 0 < k := Nat.succ_pos _
  obtain ⟨g1, g2⟩ := gr_spec hk0 (by omega : k < N)
  obtain ⟨g3, g4⟩ := gr_spec (Nat.succ_pos k) k5
  have m1 : gr N k < rv (clf T σ ι ω) a := by rw [← cay_lt a1.le g1.le]; show th _ < th _; rw [g2]; exact k3
  have m2 : rv (clf T σ ι ω) b < gr N (k + 1) := by rw [← cay_lt g3.le b1.le]; show th _ < th _; rw [g4]; exact k4
  have m3 : gr N (k + 1) < gr N k := by
    rw [← cay_lt g1.le g3.le]; show th _ < th _; rw [g2, g4]; push_cast; gcongr; linarith
  have hba : b ≤ a := by
    by_contra h
    exact absurd (hL.lt (not_le.1 h) hb).1 (not_lt.2 (by linarith))
  obtain ⟨x, hx, ex⟩ := hL.surj hba ha (s := gr N (k + 1)) ⟨m2.le, by linarith⟩
  obtain ⟨y, hy, ey⟩ := hL.surj hba ha (s := gr N k) ⟨by linarith, m1.le⟩
  have hin : ω ∈ In T σ (gr N (k + 1)) (gr N k) ι := ⟨hex, x, y, hx.2.trans_lt ha, hy.2.trans_lt ha, ex, ey⟩
  have hle : f k ≤ ι.length := (Finset.le_sup (f := f) (Finset.mem_range.2 (by omega))).trans hι
  have e := List.take_append_drop (ι.length - f k) ι
  rw [← e] at hin hp
  refine hf k ⟨hk0, k5⟩ (ι.drop (ι.length - f k)) (by rw [List.length_drop]; omega)
    (fun j hj => hp j (List.mem_append_right _ hj)) (hP.In_tail m3 hp hin)

end CriticalFK.P201
