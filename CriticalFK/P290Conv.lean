import CriticalFK.P290Expo

/-! P290, 27: along one good sample the Laplace functionals of the lists of pieces converge, also when all positions are moved a little. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P290
open CriticalFK.S41
open CriticalFK.P287 (per)
open MoT.S13V (PieceOn sumOf)

variable {γ : ℕ → ℝ} {M : ∀ n, NSet (γ n)} {M₂ : NSet 2} {p : ℕ → Cut} {p₀ : Cut} {s : Side} {d : ℕ → CutData} {d₀ : CutData}

/-- Large finite parts of a finite sum. -/
theorem exists_large {S : Set ℕ} {f : ℕ → ℝ≥0∞} (hf : ∑' j, (if j ∈ S then f j else 0) ≠ ⊤) (J₀ : Finset ℕ) (hJ₀ : ∀ j ∈ J₀, j ∈ S) {e : ℝ≥0∞} (he : 0 < e) :
    ∃ J : Finset ℕ, J₀ ⊆ J ∧ (∀ j ∈ J, j ∈ S) ∧ ∑' j, (if j ∈ S then f j else 0) < ∑ j ∈ J, f j + e := by
  set F := ∑' j, (if j ∈ S then f j else 0) with hF
  have h1 : Tendsto (fun K : Finset ℕ => ∑ j ∈ K, (if j ∈ S then f j else 0) + e) atTop (𝓝 (F + e)) := ENNReal.summable.hasSum.add_const e
  obtain ⟨K, hK, hK'⟩ := ((h1.eventually (lt_mem_nhds (ENNReal.lt_add_right hf he.ne'))).and (eventually_ge_atTop J₀)).exists
  refine ⟨K.filter (· ∈ S), fun j hj => Finset.mem_filter.2 ⟨hK' hj, hJ₀ j hj⟩, fun j hj => (Finset.mem_filter.1 hj).2, ?_⟩
  rw [Finset.sum_filter]; exact hK

theorem Smpl.expo_tendsto (S : Smpl γ M M₂ p p₀) (L : Lists γ p p₀ s d d₀) (t : Side) (g : BeadTest) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝 0)) :
    Tendsto (fun n => expoR (γ n) t (d n).out g.fn (τ n)) atTop (𝓝 (expoR 2 t d₀.out g.fn 0)) := by
  obtain ⟨ix, T⟩ := exists_track S L
  have hP := T.per_fin S L
  have in₀ : ∀ {j}, j ∈ occ d₀.out → fieldAt d₀.out j ∈ M₂.N := fun {j} hj => by
    rw [(L.of₀.entry hj).2.1]; exact S.inN₀ (L.of₀.entry hj).1
  have in₁ : ∀ {n j}, j ∈ occ (d n).out → fieldAt (d n).out j ∈ (M n).N := fun {n j} hj => by
    rw [((L.of n).entry hj).2.1]; exact S.inN n s _ ((L.of n).entry hj).1
  have fin₀ : ∀ {j}, j ∈ occ d₀.out → ∀ t, len 2 t (fieldAt d₀.out j) ≠ ⊤ := fun hj t => ((M₂.reg _ (in₀ hj)).2 t).2.ne
  have pf₀ : ∀ {j}, j ∈ occ d₀.out → per 2 (fieldAt d₀.out j) ≠ ⊤ := fun hj => ENNReal.add_ne_top.2 ⟨fin₀ hj _, fin₀ hj _⟩
  have pf₁ : ∀ {n j}, j ∈ occ (d n).out → per (γ n) (fieldAt (d n).out j) ≠ ⊤ := fun {n j} hj =>
    ENNReal.add_ne_top.2 ⟨(((M n).reg _ (in₁ hj)).2 _).2.ne, (((M n).reg _ (in₁ hj)).2 _).2.ne⟩
  let mass : S04.DiskState → ℝ := fun e => (e.2.2 : Measure ℂ).real univ
  have hx : ∀ u, ∑' j, (if j ∈ occ d₀.out then len 2 u (fieldAt d₀.out j) else 0) < ⊤ := fun u => lt_of_le_of_lt (ENNReal.tsum_le_tsum fun j => by
    split_ifs
    · exact per_ge _ _ _
    · exact le_rfl) hP
  have hbig : {j | j ∈ occ d₀.out ∧ g.cut < mass (state 2 (fieldAt d₀.out j))}.Finite := by
    refine (ENNReal.finite_const_le_of_tsum_ne_top hP.ne (ENNReal.ofReal_pos.2 g.cut_pos).ne').subset fun j hj => ?_
    have h1 : mass (state 2 (fieldAt d₀.out j)) = _ := state_mass (in₀ hj.1)
    have h2 := hj.2
    rw [h1] at h2
    show ENNReal.ofReal g.cut ≤ if j ∈ occ d₀.out then _ else _
    rw [ite_eq_left hj.1]
    exact ENNReal.ofReal_le_of_le_toReal h2.le
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  obtain ⟨ε, hε, J₀, hJ₀, H⟩ := expo_close (S := occ d₀.out) (l := lab d₀.out) (x := fun m => len 2 t (fieldAt d₀.out m)) (σ := fun m => state 2 (fieldAt d₀.out m))
    (fn := g.fn) (mass := mass) (cut := g.cut) g.cont g.small (hx t) hbig (half_pos hδ)
  obtain ⟨R, hR, ev⟩ := S.bdd s
  -- the bound for the small pieces
  obtain ⟨c, hc, hc1, hc2⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ g.cut ∧ ENNReal.ofReal (c ^ (1 / 4 : ℝ)) * R ≤ ENNReal.ofReal ε := by
    have h1 : Tendsto (fun c : ℝ => ENNReal.ofReal (c ^ (1 / 4 : ℝ)) * R) (𝓝[>] 0) (𝓝 (ENNReal.ofReal ((0 : ℝ) ^ (1 / 4 : ℝ)) * R)) := by
      refine ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal ?_) (Or.inr hR.ne)
      exact ((Real.continuousAt_rpow_const 0 _ (Or.inr (by norm_num))).tendsto).mono_left nhdsWithin_le_nhds
    rw [Real.zero_rpow (by norm_num), ENNReal.ofReal_zero, zero_mul] at h1
    obtain ⟨c, h2, h3, h4⟩ := ((h1.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).and
      ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds g.cut_pos)))).exists
    exact ⟨c, h3, le_of_lt h4, h2.le⟩
  obtain ⟨θ, hθ, evs⟩ := S.small s s c hc
  have hθ' : 0 < ENNReal.ofReal θ := ENNReal.ofReal_pos.2 hθ
  obtain ⟨J, hJ0, hJ, hJs⟩ := exists_large (S := occ d₀.out) (f := fun m => len 2 s (fieldAt d₀.out m)) (hx s).ne J₀ hJ₀ hθ'
  obtain ⟨V, hV, η, hη, H⟩ := H J hJ0 hJ
  have hη' : 0 < ENNReal.ofReal η := ENNReal.ofReal_pos.2 hη
  -- the total outer lengths
  have total : ∀ᶠ n in atTop, ∑' j, (if j ∈ occ (d n).out then len (γ n) s (fieldAt (d n).out j) else 0) <
      ∑ j ∈ J, len (γ n) s (fieldAt (d n).out (ix n j)) + ENNReal.ofReal θ := by
    simp only [← chainLen_occ] at hJs ⊢
    rw [outer_total S.out₀ L.of₀] at hJs
    simp only [fun n => outer_total (S.out n) (L.of n)]
    exact (S.tr.len s).eventually_lt ((tendsto_finsetSum _ fun j hj => T.len j (hJ j hj) s).add_const _) hJs
  have near : ∀ᶠ n in atTop, ∀ j ∈ J, ix n j ∈ occ (d n).out ∧ state (γ n) (fieldAt (d n).out (ix n j)) ∈ V j ∧
      len (γ n) t (fieldAt (d n).out (ix n j)) ≤ len 2 t (fieldAt d₀.out j) + ENNReal.ofReal η ∧
      len 2 t (fieldAt d₀.out j) ≤ len (γ n) t (fieldAt (d n).out (ix n j)) + ENNReal.ofReal η := (Finset.eventually_all J).2 fun j hj => by
    have hl := T.len j (hJ j hj) t
    have hlt := ENNReal.lt_add_right (fin₀ (hJ j hj) t) hη'.ne'
    filter_upwards [T.mem j (hJ j hj), (T.state j (hJ j hj)).eventually (hV j hj), hl.eventually (gt_mem_nhds hlt),
      (hl.add_const (ENNReal.ofReal η)).eventually (lt_mem_nhds hlt)] with n a b c e using ⟨a, b, c.le, e.le⟩
  have order : ∀ᶠ n in atTop, ∀ j ∈ J, ∀ k ∈ J, (lab d₀.out j < lab d₀.out k ↔ lab (d n).out (ix n j) < lab (d n).out (ix n k)) :=
    (Finset.eventually_all J).2 fun j hj => (Finset.eventually_all J).2 fun k hk => T.ord j (hJ j hj) k (hJ k hk)
  have ht : ∀ᶠ n in atTop, |τ n| ≤ ε := by
    have := (hτ.abs).eventually (ge_mem_nhds (show |(0 : ℝ)| < ε by simpa using hε))
    exact this
  filter_upwards [T.inj_on hJ, total, near, order, ht, ev, evs] with n h1 h2 h3 h4 h5 h6 h7
  have hsmall : ∀ m ∈ occ (d n).out, m ∉ J.image (ix n) → per (γ n) (fieldAt (d n).out m) ≤ ENNReal.ofReal c := by
    intro m hm hmJ
    have k1 : len (γ n) s (fieldAt (d n).out m) + ∑ j ∈ J, len (γ n) s (fieldAt (d n).out (ix n j)) ≤
        ∑' j, (if j ∈ occ (d n).out then len (γ n) s (fieldAt (d n).out j) else 0) := by
      refine le_trans (le_of_eq ?_) (ENNReal.sum_le_tsum (insert m (J.image (ix n))))
      rw [Finset.sum_insert hmJ, Finset.sum_image h1, ite_eq_left hm]
      congr 1
      exact Finset.sum_congr rfl fun j hj => (ite_eq_left (h3 j hj).1).symm
    have k2 : ∑ j ∈ J, len (γ n) s (fieldAt (d n).out (ix n j)) ≠ ⊤ :=
      (ENNReal.sum_lt_top.2 fun j hj => (((M n).reg _ (in₁ (h3 j hj).1)).2 s).2).ne
    have k3 : len (γ n) s (fieldAt (d n).out m) < ENNReal.ofReal θ := by
      have := k1.trans_lt h2
      rw [add_comm] at this
      exact (ENNReal.add_lt_add_iff_left k2).1 this
    refine (ENNReal.le_ofReal_iff_toReal_le (pf₁ hm) hc.le).2 (not_lt.1 fun k => ?_)
    obtain ⟨a, b, -⟩ := (L.of n).entry hm
    rw [b] at k k3
    have k4 := h7 _ a k.le
    have k5 := ENNReal.toReal_lt_of_lt_ofReal k3
    exact absurd k4 (not_lt.2 k5.le)
  have hM : Match (occ d₀.out) (lab d₀.out) (fun m => len 2 t (fieldAt d₀.out m)) (occ (d n).out) (lab (d n).out) (fun m => len (γ n) t (fieldAt (d n).out m))
      (fun m => state (γ n) (fieldAt (d n).out m)) mass J V η ε g.cut (ix n) :=
    { inj := h1
      occ := fun j hj => (h3 j hj).1
      ord := h4
      state := fun j hj => (h3 j hj).2.1
      up := fun j hj => (h3 j hj).2.2.1
      low := fun j hj => (h3 j hj).2.2.2
      small := fun m hm hmJ => by
        have k : mass (state (γ n) (fieldAt (d n).out m)) = _ := state_mass (in₁ hm)
        rw [k]
        exact (ENNReal.toReal_le_of_le_ofReal hc.le (hsmall m hm hmJ)).trans hc1
      rest := by
        refine le_trans ?_ ((mul_le_mul' le_rfl h6).trans hc2)
        rw [(L.of n).sum_wt (S.out n).good (S.inN n s), ← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun m => ?_
        by_cases hm : m ∈ occ (d n).out ∧ m ∉ J.image (ix n)
        · rw [ite_eq_left hm, ite_eq_left hm.1]
          exact (per_ge _ _ _).trans (small_wt hc (hsmall m hm.1 hm.2))
        · rw [ite_eq_right hm]; exact zero_le }
  have := H _ _ _ _ _ (τ n) h5 hM
  rw [Real.dist_eq]
  exact this.trans_lt (half_lt_self hδ)

/-- **The Laplace functionals converge.** -/
theorem Smpl.laplace_tendsto (S : Smpl γ M M₂ p p₀) (s t : Side) (g : BeadTest) :
    Tendsto (fun n => laplace (γ n) t g (pieceList (γ n) s (p n))) atTop (𝓝 (laplace 2 t g (pieceList 2 s p₀))) := by
  have ex : ∀ {γ : ℝ} {q : Cut}, Good q.2 → ∃ d, LOf γ s q d ∧ pieceList γ s q = d.out := fun {γ q} hq => by
    have h := (exists_list hq γ q.1 s).1
    exact ⟨h.choose, h.choose_spec, dite_eq_left h⟩
  choose d h1 h2 using fun n => ex (γ := γ n) (S.out n).good
  obtain ⟨d₀, h3, h4⟩ := ex (γ := 2) S.good₀
  simp only [h2, h4, laplace_expo]
  exact (Real.continuous_exp.tendsto _).comp (S.expo_tendsto ⟨h1, h3⟩ t g tendsto_const_nhds).neg

end CriticalFK.P290
