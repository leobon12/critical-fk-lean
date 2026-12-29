import CriticalFK.P1338Sees
import CriticalFK.P1647Main

/-! P1338: **the common labels of a creating and a consuming port**: none, or only the active slot or the target of the consumer, or more than any number. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1338
open I01 S08 P799 P965 P1645 P1647 P1514
open P873 (IsCentral)
open P872 (step_data)
open P865 (isRing firstAt_eq adm_of request_eq pieceAt pieces_get ring_jump)
open P1648 (Eater)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ} {S T : ℕ → List (ℕ × ℕ)}
  {i' : ℕ} {r' : MosaicRequest} {t' : MosaicTime}

/-- More common labels than any number. -/
def Long (S T : ℕ → List (ℕ × ℕ)) : Prop :=
  ∀ N : ℕ, ∀ᶠ j in atTop, ∃ B : Finset ℕ, N ≤ B.card ∧ ∀ b ∈ B, ∃ v e, (v, e) ∈ S j ∧ (v, b) ∈ T j

theorem Long.mk (H : ∀ N : ℕ, ∀ᶠ j in atTop, ∃ (g : ℕ → ℕ) (x : ℕ), (∀ i < N, ∀ i' < N, i ≠ x → i' ≠ x → g i = g i' → i = i') ∧
    ∀ i < N, i ≠ x → ∃ v e, (v, e) ∈ S j ∧ (v, g i) ∈ T j) : Long S T := by
  intro N
  filter_upwards [H (N + 1)] with j ⟨g, x, h1, h2⟩
  refine ⟨((Finset.range (N + 1)).erase x).image g, ?_, fun b hb => ?_⟩
  · rw [Finset.card_image_of_injOn]
    · have := Finset.pred_card_le_card_erase (s := Finset.range (N + 1)) (a := x)
      simpa using this
    · intro i hi i' hi' e
      simp only [Finset.coe_erase, Finset.coe_range, Set.mem_sdiff, mem_Iio, mem_singleton_iff] at hi hi'
      exact h1 i hi.1 i' hi'.1 hi.2 hi'.2 e
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨h3, h4⟩ := Finset.mem_erase.1 hi
    exact h2 i (Finset.mem_range.1 h4) h3

/-- Common labels on a side: runs of heights which reach the port, but for one height. -/
theorem Long.side {R : ℕ → ℤ → Prop} (H : ∀ N : ℕ, ∀ᶠ j in atTop, ∃ k, ∀ i : ℕ, i < N → R j (k + i)) {L : Sq} {x : Sq}
    (h1 : ∀ᶠ j in atTop, ∀ k, R j k → k ≠ x j → ∃ b : ℕ, (b : ℤ) = L j - k ∧ ∃ v e, (v, e) ∈ S j ∧ (v, b) ∈ T j) : Long S T := by
  refine .mk fun N => ?_
  filter_upwards [H N, h1] with j ⟨k, h2⟩ h3
  have h4 : ∀ i < N, i ≠ (x j - k).toNat ∨ ¬ (k ≤ x j) → ∃ b : ℕ, (b : ℤ) = L j - (k + i) ∧ ∃ v e, (v, e) ∈ S j ∧ (v, b) ∈ T j := fun i hi hx =>
    h3 _ (h2 i hi) (by omega)
  refine ⟨fun i => (L j - (k + i)).toNat, (x j - k).toNat, fun i hi i' hi' hx hx' e => ?_, fun i hi hx => ?_⟩
  · obtain ⟨b, hb, -⟩ := h4 i hi (.inl hx)
    obtain ⟨b', hb', -⟩ := h4 i' hi' (.inl hx')
    dsimp only at e
    omega
  · obtain ⟨b, hb, h5⟩ := h4 i hi (.inl hx)
    have : (L j - (k + i)).toNat = b := by omega
    dsimp only
    rw [this]; exact h5

/-- The three cases; `A` describes the target. -/
def Dich (S T : ℕ → List (ℕ × ℕ)) (A : ℕ → ℕ → Prop) : Prop :=
  (∀ᶠ j in atTop, ∀ v e b, (v, e) ∈ S j → (v, b) ∈ T j → False) ∨ (∀ᶠ j in atTop, ∀ v e b, (v, e) ∈ S j → (v, b) ∈ T j → b = 0 ∨ A j b) ∨ Long S T

variable {A : ℕ → ℕ → Prop}

theorem Dich.empty (e : ∀ᶠ j in atTop, T j = []) : Dich S T A :=
  .inl (e.mono fun j hj v e b _ hb => by rw [hj] at hb; exact List.not_mem_nil hb)

theorem Dich.apart (hl : Live p ω h m n t') (H : Apart p ω h m S n t')
    (hT : ∀ᶠ j in atTop, ∀ z, mosaicState (p.finite j ω) n (stp p ω h m n t' j) = some z → ∀ v b, (v, b) ∈ T j → v ∈ z.disk.boundary) : Dich S T A := by
  refine .inl ?_
  filter_upwards [hl, H, hT] with j ⟨c, z, h1, h2, h3⟩ h4 h5 v e b he hb
  exact h4 z h3 v (List.mem_map.2 ⟨_, he, rfl⟩) (h5 z h3 v b hb)

theorem label_mem {x : PalmSample} {z : PeelState (ST1.representative x.2.1.1.1)} (hz : z.Valid) {s : F14.Side} {v b : ℕ} (hv : (v, b) ∈ sideLabels z.frame s) : v ∈ z.disk.boundary := by
  rcases mem_sideLabels.1 hv with ⟨-, h1⟩ | ⟨q, -, h1⟩
  · exact (mem_boundary hz).2 (.inl h1)
  · exact (mem_boundary hz).2 (.inr (.inr ⟨s, q, h1⟩))

/-- **A sweep** consumes runs. -/
theorem sweep_dich (G : Good p ω h m) {i : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.sweep n t u)) (s : F14.Side) (H : SeenF p ω h m S n t)
    (hT : ∀ᶠ j in atTop, ∀ z w, mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z → mosaicState (p.finite j ω) n (stp p ω h m n u j) = some w →
      T j = (sideLabels z.frame s).filter fun a => a.1 ∉ w.disk.boundary) : Dich S T A := by
  have hm := List.mem_of_getElem? hi
  have ct : IsCut h n t := .sweep_first hm
  have cu : IsCut h n u := .sweep_last hm
  have st := sweep_states G.env hi
  rcases H with H | ⟨H, -⟩
  · refine .apart (st.mono fun j ⟨c, z, w, h1, h2, h3, h4, h5⟩ => ⟨c, z, h1, h2, h3⟩) H ?_
    filter_upwards [st, hT] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ h6 z' hz v b hb
    cases h3.symm.trans hz
    rw [h6 z w h3 h4] at hb
    exact label_mem (valid_state h1 h2 h3) (List.mem_filter.1 hb).1
  obtain ⟨X, HX, R⟩ := H.side s
  rcases (R.within HX.fam (HX.low t u ct cu) (HX.len ct)).long HX.fam with K | K
  · refine .inr (.inl ?_)
    filter_upwards [st, hT, K] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ h6 h7 v e b he hb
    rw [h6 z w h3 h4] at hb
    obtain ⟨h8, h9⟩ := List.mem_filter.1 hb
    rcases mem_sideLabels.1 h8 with ⟨h0, -⟩ | ⟨q, h10, h11⟩
    · exact .inl h0
    refine (h7 q ⟨⟨?_, ?_⟩, e, (AtS.iff h3).2 ⟨q, v, e, rfl, rfl, h11, he⟩⟩).elim
    · have h12 := mt (kept h1 h2 h5 h3 h4 h11).2 (by simpa using h9)
      simp only [lowAt]
      by_contra h13
      exact h12 (.inl (by exact_mod_cast not_le.1 h13))
    · rw [sideLen_eq h3]
      exact_mod_cast (List.getElem?_eq_some_iff.1 h11).1
  · refine .inr (.inr (.side (R := fun j k => (lowAt (fun j => p.finite j ω) p.scale h m n t u s j ≤ k ∧ k < sideLen (p.finite j ω) n (stp p ω h m n t j) s) ∧
      ∃ d, AtS p ω h m n t j fun z => Rel (z.frame.sideList s) (S j) k d) K (L := fun j => sideLen (p.finite j ω) n (stp p ω h m n t j) s)
      (x := fun j => sideLen (p.finite j ω) n (stp p ω h m n u j) s) ?_))
    filter_upwards [st, hT] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ h6 k ⟨⟨k1, k2⟩, d, k3⟩ hx
    obtain ⟨q, v, e, rfl, rfl, k4, k5⟩ := (AtS.iff h3).1 k3
    have hq := (List.getElem?_eq_some_iff.1 k4).1
    rw [sideLen_eq h4] at hx
    rw [sideLen_eq h3]
    refine ⟨(z.frame.sideList s).length - q, by omega, v, e, k5, ?_⟩
    rw [h6 z w h3 h4]
    refine List.mem_filter.2 ⟨mem_sideLabels.2 (.inr ⟨q, by omega, k4⟩), ?_⟩
    simp only [decide_eq_true_eq]
    rw [kept h1 h2 h5 h3 h4 k4]
    rintro (k6 | ⟨-, k6⟩)
    · simp only [lowAt] at k1
      have : (P965.low (p.finite j ω) n (stp p ω h m n t j) (stp p ω h m n u j) s : ℤ) ≤ q := k1
      omega
    · exact hx (by exact_mod_cast k6)

/-- **A list of a whole side**, with or without the target. -/
theorem side_dich {t : MosaicTime} (hl : Live p ω h m n t) (s : F14.Side) (H : FatS p ω h m S n t)
    (hT : ∀ᶠ j in atTop, ∀ z, mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z →
      (∀ v b, (v, b) ∈ sideLabels z.frame s → (v, b) ∈ T j) ∧ ∀ v b, (v, b) ∈ T j → (v, b) ∈ sideLabels z.frame s ∨ (v = z.frame.target ∧ A j b)) :
    ((∀ᶠ j in atTop, ∀ k, ¬ ∃ d, AtS p ω h m n t j fun z => Rel (z.frame.sideList s) (S j) k d) ∧
      ∀ᶠ j in atTop, ∀ v e b, (v, e) ∈ S j → (v, b) ∈ T j → b = 0 ∨ (AtS p ω h m n t j (fun z => v = z.frame.target) ∧ A j b)) ∨ Long S T := by
  obtain ⟨X, HX, R⟩ := H.side s
  rcases R.long HX.fam with K | K
  · refine .inl ⟨K, ?_⟩
    filter_upwards [hl, hT, K] with j ⟨c, z, h1, h2, h3⟩ h4 h5 v e b he hb
    rcases (h4 z h3).2 v b hb with h6 | ⟨h6, h7⟩
    · rcases mem_sideLabels.1 h6 with ⟨h0, -⟩ | ⟨q, h10, h11⟩
      · exact .inl h0
      · exact (h5 q ⟨e, (AtS.iff h3).2 ⟨q, v, e, rfl, rfl, h11, he⟩⟩).elim
    · exact .inr ⟨(AtS.iff h3).2 h6, h7⟩
  · refine .inr (.side (R := fun j k => ∃ d, AtS p ω h m n t j fun z => Rel (z.frame.sideList s) (S j) k d) K
      (L := fun j => sideLen (p.finite j ω) n (stp p ω h m n t j) s) (x := fun _ => -1) ?_)
    filter_upwards [hl, hT] with j ⟨c, z, h1, h2, h3⟩ h4 k ⟨d, k3⟩ _
    obtain ⟨q, v, e, rfl, rfl, k4, k5⟩ := (AtS.iff h3).1 k3
    have hq := (List.getElem?_eq_some_iff.1 k4).1
    rw [sideLen_eq h3]
    exact ⟨(z.frame.sideList s).length - q, by omega, v, e, k5, (h4 z h3).1 v _ (mem_sideLabels.2 (.inr ⟨q, by omega, k4⟩))⟩

/-- **The rim of a fresh caller.** -/
theorem FatF.long (G : Good p ω h m) (H : FatF p ω h m S n) (hT : ∀ᶠ j in atTop, ∀ c, mosaicCaller (p.finite j ω) n = some c → T j = c.disk.boundary.zipIdx) :
    Dich S T A := by
  have hn := H.ok.here
  obtain ⟨U, hU, cyc, L, hL, hr⟩ := H.run
  have key : ∀ L : List (Sq × Sq), (∀ a ∈ L, a.1 ∈ U ∧ a.2 ∈ U) → (∀ᶠ j in atTop, ∀ a ∈ L, a.2 j ≤ a.1 j) ∨ ∃ a ∈ L, ∀ N : ℤ, ∀ᶠ j in atTop, a.1 j + N ≤ a.2 j := by
    intro L
    induction L with
    | nil => intro _; exact .inl (by simp)
    | cons a L ih =>
      intro h
      obtain ⟨k1, k2⟩ := h a List.mem_cons_self
      have ne : (∀ᶠ j in atTop, a.2 j ≤ a.1 j) → (∀ᶠ j in atTop, ∀ a' ∈ a :: L, a'.2 j ≤ a'.1 j) ∨ ∃ a' ∈ a :: L, ∀ N : ℤ, ∀ᶠ j in atTop, a'.1 j + N ≤ a'.2 j := by
        intro k3
        rcases ih fun a ha => h a (List.mem_cons_of_mem _ ha) with k4 | ⟨a', ha', k4⟩
        · left
          filter_upwards [k3, k4] with j r1 r2 a' ha'
          rcases List.mem_cons.1 ha' with rfl | ha'
          exacts [r1, r2 a' ha']
        · exact .inr ⟨a', List.mem_cons_of_mem _ ha', k4⟩
      rcases ((cyc _ k1 _ k2 0).congr (.of_forall fun j => by simp) (.of_forall fun _ => rfl) : Sp a.1 a.2).cases with k3 | k3 | k3
      · exact ne (k3.mono fun j hj => hj.ge)
      · exact ne ((k3 0).mono fun j hj => by omega)
      · exact .inr ⟨a, List.mem_cons_self, k3⟩
  rcases key L hL with K | ⟨a, ha, K⟩
  · refine .inl ?_
    filter_upwards [K, hr, hT, H.fresh] with j h1 h2 h3 ⟨c, h4, _⟩ v e b he hb
    rw [h3 c h4, List.mem_zipIdx_iff_getElem?] at hb
    have hb : c.disk.boundary[b]? = some v := hb
    have h5 := (List.getElem?_eq_some_iff.1 hb).1
    have h6 : (c.disk.boundary.length : ℤ) = rimLen (p.finite j ω) n := by rw [P656.boundary_length, rimLen_eq h4]
    have h7 : (b : ℤ) % rimLen (p.finite j ω) n = b := Int.emod_eq_of_lt (by omega) (by omega)
    obtain ⟨a, ha, i, h8, h9⟩ := (h2.2 b).1 ⟨e, by rw [h7]; exact ⟨c, h4, b, v, e, rfl, rfl, hb, he⟩⟩
    have := h1 a ha
    omega
  · refine .inr (.inr (.mk fun N => ?_))
    filter_upwards [K N, hr, hT, H.fresh, G.rim_top hn (N + 1)] with j h1 h2 h3 ⟨c, h4, _⟩ h0
    set N' := rimLen (p.finite j ω) n with hN'
    refine ⟨fun i => ((a.1 j + i) % N').toNat, N, fun i hi i' hi' _ _ e => ?_, fun i hi _ => ?_⟩
    · have b1 := Int.emod_nonneg (a.1 j + i) (show N' ≠ 0 by omega)
      have b2 := Int.emod_nonneg (a.1 j + i') (show N' ≠ 0 by omega)
      have e : (a.1 j + i) % N' = (a.1 j + i') % N' := by dsimp only at e; omega
      have e := Int.emod_emod_of_dvd _ (dvd_refl N') ▸ (Int.emod_emod_of_dvd _ (dvd_refl N') ▸ e)
      have h5 : N' ∣ (a.1 j + i) - (a.1 j + i') := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 e)
      have h6 : (i : ℤ) - i' = 0 := by
        refine Int.eq_zero_of_abs_lt_dvd (m := N') (by simpa using h5) ?_
        rw [abs_lt]; constructor <;> omega
      omega
    · obtain ⟨d, c', h5, q, v, e, h6, h7, h8, h9⟩ := (h2.2 (a.1 j + i)).2 ⟨a, ha, 0, by omega, by omega⟩
      cases h4.symm.trans h5
      refine ⟨v, e, h9, ?_⟩
      dsimp only
      rw [h3 c h4, List.mem_zipIdx_iff_getElem?]
      change c.disk.boundary[((a.1 j + i) % N').toNat]? = some v
      rw [← h6, Int.toNat_natCast]; exact h8

end CriticalFK.P1338
