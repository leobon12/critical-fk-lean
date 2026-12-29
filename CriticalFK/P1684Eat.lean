import CriticalFK.P1684Seen
import CriticalFK.P1684Many
import CriticalFK.P1647Jump
import CriticalFK.P1648Main

/-! P1684: every consuming interface has many common slots with a creating one, or common slots only at its position 0. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1684
open P1338
open I01 S08 P799 P965 P1645 P1647 P1514
open P873 (IsCentral)
open P1648 (Eater)

/-- Many common slots, or all of them at the consumer position 0. -/
def Broad (S T : ℕ → List (ℕ × ℕ)) : Prop := ∀ K : ℕ, ∀ᶠ j in atTop, K ≤ (common (S j) (T j)).card ∨ ∀ b ∈ common (S j) (T j), b = 0

section lists
variable {S T : ℕ → List (ℕ × ℕ)}

theorem broad_zero (h : ∀ᶠ j in atTop, ∀ v a b, (v, a) ∈ S j → (v, b) ∈ T j → b = 0) : Broad S T := fun K => by
  filter_upwards [h] with j hj
  refine .inr fun b hb => ?_
  obtain ⟨v, a, h1, h2⟩ := mem_common.1 hb
  exact hj v a b h1 h2

theorem broad_empty (h : ∀ᶠ j in atTop, T j = []) : Broad S T :=
  broad_zero (h.mono fun j hj v a b _ h2 => by rw [hj] at h2; exact (List.not_mem_nil h2).elim)

/-- `K + 1` different common positions, up to one exception. -/
theorem card_common {S T : List (ℕ × ℕ)} {K : ℕ} (f : ℕ → ℕ) (x : ℕ) (hf : ∀ i < K + 1, ∀ i' < K + 1, f i = f i' → i = i')
    (h : ∀ i < K + 1, f i ≠ x → f i ∈ common S T) : K ≤ (common S T).card := by
  have h1 : ((Finset.range (K + 1)).image f).card = K + 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    exact fun i hi i' hi' e => hf i (Finset.mem_range.1 hi) i' (Finset.mem_range.1 hi') e
  have h2 : ((Finset.range (K + 1)).image f).erase x ⊆ common S T := fun y hy => by
    obtain ⟨h3, h4⟩ := Finset.mem_erase.1 hy
    obtain ⟨i, h5, rfl⟩ := Finset.mem_image.1 h4
    exact h i (Finset.mem_range.1 h5) h3
  have h3 := Finset.pred_card_le_card_erase (s := (Finset.range (K + 1)).image f) (a := x)
  have h4 := Finset.card_le_card h2
  omega
end lists

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ} {S T : ℕ → List (ℕ × ℕ)}

/-- Many labels on a side of the caller, which the consumer reads up to one exception. -/
theorem side_many {t : MosaicTime} (s : F14.Side) {lo ex : ℕ → ℤ}
    (hS : ∀ N : ℕ, ∀ᶠ j in atTop, ∃ k0 : ℤ, ∀ i : ℕ, i < N → lo j ≤ k0 + i ∧ ∃ d, AtS p ω h m n t j fun z => Rel (z.frame.sideList s) (S j) (k0 + i) d)
    (hT : ∀ᶠ j in atTop, ∀ z, mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z →
      ∀ (q v : ℕ), (z.frame.sideList s)[q]? = some v → lo j ≤ q → (q : ℤ) ≠ ex j → (v, (z.frame.sideList s).length - q) ∈ T j) (K : ℕ) :
    ∀ᶠ j in atTop, K ≤ (common (S j) (T j)).card := by
  filter_upwards [hS (K + 1), hT] with j ⟨k0, h1⟩ h2
  obtain ⟨-, d, z, hz, -⟩ := h1 0 (by omega)
  have h3 : ∀ i < K + 1, ∃ q v e : ℕ, (q : ℤ) = k0 + i ∧ (z.frame.sideList s)[q]? = some v ∧ (v, e) ∈ S j ∧ lo j ≤ q := fun i hi => by
    obtain ⟨h4, d, z', hz', q, v, e, h5, -, h7, h8⟩ := h1 i hi
    cases hz.symm.trans hz'
    exact ⟨q, v, e, h5, h7, h8, by omega⟩
  choose! q v e k1 k2 k3 k4 using h3
  have kl : ∀ i < K + 1, q i < (z.frame.sideList s).length := fun i hi => (List.getElem?_eq_some_iff.1 (k2 i hi)).1
  refine card_common (fun i => (z.frame.sideList s).length - q i) ((z.frame.sideList s).length - (ex j).toNat) (fun i hi i' hi' h => ?_) fun i hi hne => ?_
  · have := k1 i hi; have := k1 i' hi'; have := kl i hi; have := kl i' hi'
    omega
  · refine mem_common.2 ⟨v i, e i, k3 i hi, h2 z hz _ _ (k2 i hi) (k4 i hi) fun h => hne ?_⟩
    have : (ex j).toNat = q i := by omega
    rw [this]

/-- **A consumer which reads one side** from the height `lo` on, up to one exception, and perhaps the target. -/
theorem broad_side {t : MosaicTime} (A : FatS p ω h m S n t) (hl : Live p ω h m n t) (s : F14.Side) {lo ex : ℕ → ℤ} (hlo : ∀ E, Ends p ω h m n s E → lo ∈ E)
    {g : Prop} (hg : g → s = .left ∧ TSide p ω h m S n t ∧ ∀ j, lo j = 0)
    (hT : ∀ᶠ j in atTop, ∀ z, mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z →
      (∀ v b, (v, b) ∈ T j → b = 0 ∨ (∃ q : ℕ, (z.frame.sideList s)[q]? = some v ∧ lo j ≤ q) ∨ (g ∧ v = z.frame.target)) ∧
      ∀ (q v : ℕ), (z.frame.sideList s)[q]? = some v → lo j ≤ q → (q : ℤ) ≠ ex j → (v, (z.frame.sideList s).length - q) ∈ T j) : Broad S T := by
  obtain ⟨E, HE, R⟩ := A.side s
  have R' := R.within HE.fam (hlo E HE) (HE.len A.anch.cut)
  rcases R'.long HE.fam with H | H
  · have tcase : g → TSide p ω h m S n t := fun h => (hg h).2.1
    have fin : (g → ∀ᶠ j in atTop, AtS p ω h m n t j fun z => z.frame.target ∉ Lb (S j)) → Broad S T := fun h0 => by
      refine broad_zero ?_
      have h0 : ∀ᶠ j in atTop, g → AtS p ω h m n t j fun z => z.frame.target ∉ Lb (S j) := by
        by_cases h : g
        · exact (h0 h).mono fun j hj _ => hj
        · exact .of_forall fun j h' => (h h').elim
      filter_upwards [H, hl, h0, hT] with j h1 ⟨c, z, h2, h3, h4⟩ h5 h6 v a b h7 h8
      rcases (h6 z h4).1 v b h8 with h9 | ⟨q, h9, h10⟩ | ⟨h9, rfl⟩
      · exact h9
      · exact (h1 q ⟨⟨h10, by rw [sideLen_eq h4]; exact_mod_cast (List.getElem?_eq_some_iff.1 h9).1⟩, a, z, h4, q, v, a, rfl, rfl, h9, h7⟩).elim
      · exact ((AtS.iff h4).1 (h5 h9) (List.mem_map.2 ⟨_, h7, rfl⟩)).elim
    by_cases h0 : g
    · obtain ⟨rfl, h1 | h1, h2⟩ := hg h0
      · exact fin fun _ => h1
      · refine fun K => (side_many .left (lo := lo) (ex := ex) (fun N => ?_) (hT.mono fun j hj z hz => (hj z hz).2) K).mono fun j hj => .inl hj
        filter_upwards [h1 N] with j ⟨z, hz, h3⟩
        refine ⟨0, fun i hi => ⟨by rw [h2 j]; omega, ?_⟩⟩
        obtain ⟨d, h4⟩ := h3 i hi
        exact ⟨d, z, hz, by simpa [SlotFrame.sideList] using h4⟩
    · exact fin fun h => (h0 h).elim
  · refine fun K => (side_many s (lo := lo) (ex := ex) (fun N => ?_) (hT.mono fun j hj z hz => (hj z hz).2) K).mono fun j hj => .inl hj
    exact (H N).mono fun j ⟨k0, h1⟩ => ⟨k0, fun i hi => ⟨(h1 i hi).1.1, (h1 i hi).2⟩⟩

theorem broad_apart {t : MosaicTime} (A : Apart p ω h m S n t) (hl : Live p ω h m n t)
    (hT : ∀ᶠ j in atTop, ∀ z, mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z → ∀ v b, (v, b) ∈ T j → v ∈ z.disk.boundary) : Broad S T := by
  refine broad_zero ?_
  filter_upwards [A, hl, hT] with j h1 ⟨c, z, h2, h3, h4⟩ h5 v a b h7 h8
  exact (h1 z h4 v (List.mem_map.2 ⟨_, h7, rfl⟩) (h5 z h4 v b h8)).elim

/-- **A fresh terminal** reads the whole rim. -/
theorem broad_rim (G : P1338.Good p ω h m) (A : FatR p ω h m S n) (hfr : ∀ᶠ j in atTop, ∃ d, mosaicCaller (p.finite j ω) n = some d ∧ d.fresh = true)
    (hT : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c ∧ T j = c.disk.boundary.zipIdx) : Broad S T := by
  have hn := A.ok.here
  have on : ∀ᶠ j in atTop, ∀ k : ℕ, k ∈ common (S j) (T j) ↔ ∃ d, OnRim p ω S n j k d := by
    filter_upwards [hT] with j ⟨c, h1, h2⟩ k
    rw [mem_common, h2]
    constructor
    · rintro ⟨v, a, h3, h4⟩
      exact ⟨a, c, h1, k, v, a, rfl, rfl, List.mem_zipIdx_iff_getElem?.1 h4, h3⟩
    · rintro ⟨d, c', h3, k', v, e, h4, h5, h6, h7⟩
      cases h1.symm.trans h3
      obtain rfl : k' = k := by omega
      exact ⟨v, e, h7, List.mem_zipIdx_iff_getElem?.2 h6⟩
  have none : (∀ᶠ j in atTop, ∀ k d, ¬ OnRim p ω S n j k d) → Broad S T := fun h0 K => by
    filter_upwards [h0, on] with j h1 h2
    refine .inr fun b hb => ?_
    obtain ⟨d, h3⟩ := (h2 b).1 hb
    exact (h1 _ _ h3).elim
  have main : FatF p ω h m S n → Broad S T := fun A => by
    obtain ⟨U, -, hc, L, hL, hr⟩ := A.run
    have split : ∀ L' : List (Sq × Sq), (∀ a ∈ L', a.1 ∈ U ∧ a.2 ∈ U) → (∀ᶠ j in atTop, ∀ a ∈ L', a.2 j ≤ a.1 j) ∨
        ∃ a ∈ L', ∀ N : ℤ, ∀ᶠ j in atTop, a.1 j + N ≤ a.2 j := by
      intro L'
      induction L' with
      | nil => exact fun _ => .inl (.of_forall fun j a ha => (List.not_mem_nil ha).elim)
      | cons a L' ih =>
        intro hL
        rcases ih fun b hb => hL b (List.mem_cons_of_mem _ hb) with h1 | ⟨b, hb, h1⟩
        swap
        · exact .inr ⟨b, List.mem_cons_of_mem _ hb, h1⟩
        obtain ⟨h2, h3⟩ := hL a List.mem_cons_self
        have out : (∀ᶠ j in atTop, a.2 j ≤ a.1 j) → (∀ᶠ j in atTop, ∀ b ∈ a :: L', b.2 j ≤ b.1 j) := fun h => by
          filter_upwards [h, h1] with j k1 k2 b hb
          rcases List.mem_cons.1 hb with rfl | hb
          exacts [k1, k2 b hb]
        rcases (hc _ h2 _ h3 0).cases with h4 | h4 | h4
        · exact .inl (out (h4.mono fun j hj => by simp at hj; omega))
        · exact .inl (out ((h4 0).mono fun j hj => by simp at hj; omega))
        · exact .inr ⟨a, List.mem_cons_self, fun N => (h4 N).mono fun j hj => by simp at hj; omega⟩
    rcases split L hL with H | ⟨a, ha, H⟩
    · refine none ?_
      filter_upwards [H, hr, G.rim_top hn 1, hT] with j h1 ⟨_, h2⟩ h3 ⟨c, h5, _⟩ k d hd
      have hk : k % rimLen (p.finite j ω) n = k := by
        obtain ⟨c', h6, k', v, e, h7, -, h9, -⟩ := hd
        have h8 := (List.getElem?_eq_some_iff.1 h9).1
        rw [P656.boundary_length] at h8
        rw [rimLen_eq h6]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      obtain ⟨b, hb, i, h6, h7⟩ := (h2 k).1 ⟨d, by rwa [hk]⟩
      have := h1 b hb; omega
    · intro K
      filter_upwards [H (K + 1), hr, G.rim_top hn (K + 1), on] with j h1 ⟨_, h2⟩ h3 h4
      left
      have h0 : 0 < rimLen (p.finite j ω) n := by omega
      have nn : ∀ i : ℕ, (((a.1 j + i) % rimLen (p.finite j ω) n).toNat : ℤ) = (a.1 j + i) % rimLen (p.finite j ω) n := fun i =>
        Int.toNat_of_nonneg (Int.emod_nonneg _ h0.ne')
      obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : ℤ) = rimLen (p.finite j ω) n := ⟨(rimLen (p.finite j ω) n).toNat, by omega⟩
      refine card_common (fun i => ((a.1 j + i) % rimLen (p.finite j ω) n).toNat) N (fun i hi i' hi' h => ?_) fun i hi _ => ?_
      · have h5 : (a.1 j + i) % rimLen (p.finite j ω) n = (a.1 j + i') % rimLen (p.finite j ω) n := by rw [← nn i, h, nn i']
        have h7 : ((i : ℤ) - i') % rimLen (p.finite j ω) n = 0 := by
          have := Int.emod_eq_emod_iff_emod_sub_eq_zero.1 h5
          rwa [show a.1 j + (i : ℤ) - (a.1 j + i') = i - i' by ring] at this
        have h8 := Int.eq_zero_of_abs_lt_dvd (Int.dvd_of_emod_eq_zero h7) (by rw [abs_lt]; constructor <;> omega)
        omega
      · rw [h4]
        rw [nn]
        exact (h2 _).2 ⟨a, ha, 0, by simp, by simp; omega⟩
  cases A with
  | fresh A => exact main A
  | none A => exact none A.run
  | kid A => exact main (A.fresh G hfr)

end CriticalFK.P1684
