import CriticalFK.P290Shift
import CriticalFK.P290Kinds
import CriticalFK.P290Tran
import CriticalFK.P290Expo

/-! P290, 37: outside rare events the functional of the whole cut chain is squeezed between functionals of the main bead. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P290
open CriticalFK.S41
open CriticalFK.P287 (per)
open MoT.S13V (PieceOn sumOf)

variable {γ : ℝ} {M : NSet γ}

/-- The cut disk of a bead with its curve. -/
def toCut (x : Dec hWin 1) : Cut := (x.1, x.2 0)

/-- The list of the pieces of the chain and the part which belongs to one bead. -/
theorem sector_list {r : RawChain (Dec hWin 1)} (hl : S13C0.Labelled r) (hg : ∀ n x, r n = some x → GoodCut γ (x.2.1, x.2.2 0)) (s : Side)
    (hb : sumOf (badB M) (sector γ (sideOf s) r) = 0) {n : ℕ} {l : ℝ} {x : Dec hWin 1} (hn : r n = some (l, x)) :
    ∃ (R : RawChain HField) (K : ℕ → Prop), sector γ (sideOf s) r = plainBeads γ R ∧ (toCut x).side γ s = plainBeads γ (pt' R K) ∧ AllIn M R ∧
      chainLen γ s (pt' R K) = len γ s x.1 ∧
      ∀ m ∈ occ R, ¬ K m → ∃ n' ≠ n, ∃ y, r n' = some y ∧ len γ s (fieldAt R m) ≤ len γ s y.2.1 := by
  have hA : ∀ j l h c, r j = some (l, h, c) → S13C0.GoodWalls (walls (sideOf s) c) := fun j l h c hj => by
    rw [const_one c]; exact goodWalls_of (outer_of (hg j _ hj)).good _
  obtain ⟨⟨d, hd⟩, h2⟩ := S13C0.sector_chain (γ := γ) hl (sideOf s) hA
  have e1 := h2 d hd
  have ep : ∀ n, (partOf d n).out = pt' d.out (fun m => d.idx m = n) := fun n => by
    funext m; unfold partOf pt'
    by_cases h : d.idx m = n
    · simp only [h, ite_true]
    · simp only [h, ite_false]
  have tot : ∀ n l x, r n = some (l, x) → chainLen γ s (partOf d n).out = len γ s x.1 := fun n l x hn => by
    have h3 := part_of hd hn
    refine outer_total (p := toCut x) (outer_of (hg n _ hn)) ?_
    show (partOf d n).Of γ half (walls (sideOf s)) (RawChain.single (x.1, fun _ => x.2 0))
    rw [← const_one x.2]; exact h3
  refine ⟨d.out, fun m => d.idx m = n, e1, ?_, (allIn_iff _).2 (e1 ▸ hb), by rw [← ep]; exact tot n l x hn, fun m hm hk => ?_⟩
  · rw [← ep]
    show sector γ (sideOf s) (RawChain.single (x.1, fun _ => x.2 0)) = _
    rw [← const_one x.2]
    exact (S13C0.sector_chain (γ := γ) (S13C0.labelled_single _) (sideOf s) fun j l' h' c' e => by
      obtain ⟨-, e2⟩ := S13C0.single_eq e
      have : x.2 = c' := congrArg Prod.snd e2
      exact this ▸ hA n l x.1 x.2 hn).2 _ (part_of hd hn)
  · obtain ⟨⟨l', g⟩, hg'⟩ := Option.isSome_iff_exists.1 hm
    obtain ⟨l1, h, c, a1, -⟩ := hd.1 m l' g hg'
    refine ⟨d.idx m, hk, _, a1, ?_⟩
    rw [← tot (d.idx m) l1 (h, c) a1, chainLen_occ, ep]
    have hm' : m ∈ occ (pt' d.out fun j => d.idx j = d.idx m) := by
      show (pt' d.out (fun j => d.idx j = d.idx m) m).isSome = true
      rw [pt_val (K := fun j => d.idx j = d.idx m) (m := m) rfl]; exact hm
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum m)
    rw [ite_eq_left hm', pt_field (K := fun j => d.idx j = d.idx m) (m := m) rfl]

/-- The value of the event functions on a list. -/
theorem sum_occ (f : Bead γ → ℝ≥0∞) (R : RawChain HField) : sumOf f (plainBeads γ R) = ∑' m, if m ∈ occ R then f (Bead.of γ (fieldAt R m)) else 0 := by
  rw [S13V.sumOf_beads]
  refine tsum_congr fun m => ?_
  by_cases h : m ∈ occ R
  · rw [ite_eq_left h, ite_eq_left (show (R m).isSome from h)]
  · rw [ite_eq_right h, ite_eq_right (show ¬ (R m).isSome from h)]

theorem occ_field {R : RawChain HField} (H : AllIn M R) {m : ℕ} (hm : m ∈ occ R) : fieldAt R m ∈ M.N := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hm
  rw [P285.fieldAt_eq, hp]; exact H m p hp

/-- **The squeeze for the main bead.** -/
theorem main_squeeze {r : RawChain (Dec hWin 1)} (hl : S13C0.Labelled r) (hg : ∀ n x, r n = some x → GoodCut γ (x.2.1, x.2.2 0)) (s t : Side)
    (hb : sumOf (badB M) (sector γ (sideOf s) r) = 0) {n : ℕ} {l : ℝ} {x : Dec hWin 1} (hn : r n = some (l, x)) (g : BeadTest)
    {c δ η : ℝ} (hc : 0 < c) (hcg : c ≤ g.cut) (hη : 0 ≤ η) {b : ℝ≥0∞} (hb0 : b ≠ 0) (hbt : b ≠ ⊤) (hbc : ENNReal.ofReal (c ^ (1 / 4 : ℝ)) * b⁻¹ ≤ ENNReal.ofReal η)
    (hrest : ∀ n' ≠ n, ∀ y, r n' = some y → len γ s y.2.1 ≤ ENNReal.ofReal δ) (hδ : 0 ≤ δ)
    (E1 : ¬ 1 ≤ sumOf (topB M (smallA M s c δ) (smallA_inv M s c δ)) (sector γ (sideOf s) r)) (E2 : ¬ 1 ≤ sumOf (fun x => b * wtB M x) (sector γ (sideOf s) r)) :
    lapB M t (upT g η hη) ((toCut x).side γ s) ≤ lapB M t g (sector γ (sideOf s) r) ∧
      lapB M t g (sector γ (sideOf s) r) ≤ lapB M t (dnT g η hη) ((toCut x).side γ s) ∧
      sumOf (lenB M s) ((toCut x).side γ s) = len γ s x.1 := by
  obtain ⟨R, K, e1, e2, H, h3, h4⟩ := sector_list hl hg s hb hn
  rw [e1] at E1 E2 ⊢; rw [e2]
  rw [sum_occ] at E1 E2
  have wv : ∀ m ∈ occ R, wtB M (Bead.of γ (fieldAt R m)) = wt (per γ (fieldAt R m)) := fun m hm => by
    unfold wtB; rw [lenB_of M _ (occ_field H hm), lenB_of M _ (occ_field H hm)]; rfl
  have pf : ∀ m ∈ occ R, per γ (fieldAt R m) ≠ ⊤ := fun m hm => by
    have := (M.reg _ (occ_field H hm)).2
    exact (ENNReal.add_lt_top.2 ⟨(this _).2, (this _).2⟩).ne
  -- the pieces of the other beads have a small perimeter
  have k1 : ∀ m ∈ occ R, ¬ K m → (per γ (fieldAt R m)).toReal ≤ c := fun m hm hk => by
    by_contra hcon
    obtain ⟨n', hne, y, hy, hle⟩ := h4 m hm hk
    have hin : fieldAt R m ∈ smallA M s c δ := ⟨occ_field H hm, (not_le.1 hcon).le,
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle.trans (hrest n' hne y hy))).trans_eq (ENNReal.toReal_ofReal hδ)⟩
    refine E1 (le_trans ?_ (ENNReal.le_tsum m))
    rw [ite_eq_left hm]; unfold topB; rw [bfun_of]; unfold onN
    rw [ite_eq_left hin]; exact le_top
  -- the sum of the weights
  have k2 : ∑' m, (if m ∈ occ R then wt (per γ (fieldAt R m)) else 0) ≤ b⁻¹ := by
    have h5 : b * ∑' m, (if m ∈ occ R then wt (per γ (fieldAt R m)) else 0) ≤ 1 := by
      refine le_trans (le_of_eq ?_) (not_le.1 E2).le
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun m => ?_
      by_cases hm : m ∈ occ R
      · rw [ite_eq_left hm, ite_eq_left hm, wv m hm]
      · rw [ite_eq_right hm, ite_eq_right hm, mul_zero]
    rw [ENNReal.le_inv_iff_mul_le, mul_comm]; exact h5
  have k3 : ∑' m, (if m ∈ occ R then per γ (fieldAt R m) else 0) ≤ b⁻¹ := by
    refine (ENNReal.tsum_le_tsum fun m => ?_).trans k2
    split_ifs
    · exact self_le_add_left _ _
    · exact le_rfl
  have k3' := ne_top_of_le_ne_top (ENNReal.inv_ne_top.2 hb0) k3
  have k4 : ∑' j, (if j ∈ occ R ∧ ¬ K j then len γ t (fieldAt R j) else 0) ≤ ENNReal.ofReal η := by
    refine le_trans ?_ (le_trans (mul_le_mul' le_rfl k2) hbc)
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun j => ?_
    by_cases h : j ∈ occ R ∧ ¬ K j
    swap
    · rw [ite_eq_right h]; exact zero_le
    rw [ite_eq_left h, ite_eq_left h.1]
    have h6 := k1 j h.1 h.2
    have h7 := pf j h.1
    exact ((per_ge γ t _).trans (small_wt hc ((ENNReal.ofReal_toReal h7).symm.le.trans (ENNReal.ofReal_le_ofReal h6))))
  have k5 : {m | m ∈ occ R ∧ g.cut ≤ (per γ (fieldAt R m)).toReal}.Finite := by
    refine (ENNReal.finite_const_le_of_tsum_ne_top k3' (ε := ENNReal.ofReal g.cut) (ENNReal.ofReal_pos.2 g.cut_pos).ne').subset fun m hm => ?_
    show ENNReal.ofReal g.cut ≤ (if m ∈ occ R then per γ (fieldAt R m) else 0)
    rw [ite_eq_left hm.1]
    exact (ENNReal.ofReal_le_iff_le_toReal (pf m hm.1)).2 hm.2
  have k6 : chainLen γ t R ≠ ⊤ := by
    refine ne_top_of_le_ne_top k3' ?_
    rw [chainLen_occ]
    refine ENNReal.tsum_le_tsum fun m => ?_
    split_ifs
    · cases t; exacts [self_le_add_right _ _, self_le_add_left _ _]
    · exact le_rfl
  obtain ⟨a1, a2⟩ := squeeze H K t g hη k5 (fun m hm hk => (k1 m hm hk).trans hcg) k4 k6
  rw [lapB_eq H, lapB_eq (H.pt K), lapB_eq (H.pt K), sum_len (H.pt K)]
  exact ⟨ENNReal.ofReal_le_ofReal a1, ENNReal.ofReal_le_ofReal a2, h3⟩

end CriticalFK.P290
