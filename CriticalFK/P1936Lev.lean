import CriticalFK.P1885Plan

/-! P1936, for `P1885.Gap5`. The heights at which the ends of the consumers of one caller stand are least lengths (`Lev`), plus 0 or 1. At one good sample two of them on one
side are equal or far apart, and all are large (`sep_ev`). If a fresh disk is retained at its birth, its caller has no other operation (`alone`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1936
open I01 S08 P799 P965 P1645 P1647 P872 P1338
open P1649 (On IsA IsT Bd Rim Alive)
open P1884 (Smp Op)
open P1801 (OnceAll Work)
open P866 (Steady moves)
open P865 (firstAt firstAt_eq request_eq isRing)
open P1514 (lastAt lastAt_eq)
open P1793 (sd)
open P1885

variable {c : FiniteChartCode} {n : S12.Address} {i : ℕ} {r : MosaicRequest}

/-- `g` is a least length of the side `σ` of the caller `n`, over one operation or at one of its two ends. -/
def Lev (A : Smp c) (n : S12.Address) (σ : F14.Side) (g : ℤ) : Prop :=
  ∃ i r, (P865.reqs c)[i]? = some r ∧ r.address = n ∧ moves r = true ∧
    (g = sideLen A.x n (A.T i) σ ∨ g = low A.x n (A.T i) (A.U i) σ ∨ g = sideLen A.x n (A.U i) σ)

/-- Two least lengths which are near each other are equal, and all are large. -/
def Sep (A : Smp c) (n : S12.Address) : Prop :=
  ∀ σ g g', Lev A n σ g → Lev A n σ g' → 5 ≤ g ∧ (g ≤ g' + 5 → g' ≤ g + 5 → g = g')

section good
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks}

theorem here_of (Z : Site p ω m c) (hi : (P865.reqs c)[i]? = some r) (ha : r.address = n) (hm : moves r = true) : Here p ω n := by
  filter_upwards [Z.real] with j hj
  rcases P1803.moves_cases hm with h1 | h1 | ⟨a, t, rfl⟩
  · exact (Op.states ⟨hi, ha, .inl h1⟩ (Z.smp hj)).1.1
  · exact (Op.states ⟨hi, ha, .inr h1⟩ (Z.smp hj)).1.1
  · obtain rfl : a = n := ha
    obtain ⟨z, hz, -⟩ := (Z.smp hj).adm.alive i a t hi
    have hz : mosaicState (p.finite j ω) a _ = some z := hz
    cases h : mosaicCaller (p.finite j ω) a with
    | none => simp [mosaicState, h] at hz
    | some d => exact ⟨d, rfl⟩

/-- First and last step of an operation are cuts of its caller. -/
theorem cuts_of (Z : Site p ω m c) (hi : (P865.reqs c)[i]? = some r) (ha : r.address = n) (hm : moves r = true) :
    ∃ t u, IsCut c.key.requests n t ∧ IsCut c.key.requests n u ∧ ∀ᶠ j in atTop, ∀ hj : c.Realized (p.finite j ω) (p.scale j) m,
      (Z.smp hj).T i = stp p ω c.key.requests m n t j ∧ (Z.smp hj).U i = stp p ω c.key.requests m n u j ∧
        stp p ω c.key.requests m n t j ≤ stp p ω c.key.requests m n u j := by
  rcases P1803.moves_cases hm with h1 | h1 | ⟨a, t, rfl⟩
  · cases r <;> simp only [MosaicRequest.isSweep, Bool.false_eq_true] at h1
    rename_i a t u
    obtain rfl : a = n := ha
    refine ⟨t, u, .sweep_first (List.mem_of_getElem? hi), .sweep_last (List.mem_of_getElem? hi), .of_forall fun j hj => ?_⟩
    have e1 : (Z.smp hj).T i = stp p ω c.key.requests m a t j := firstAt_eq hi
    have e2 : (Z.smp hj).U i = stp p ω c.key.requests m a u j := lastAt_eq hi
    exact ⟨e1, e2, by rw [← e1, ← e2]; exact (P1884.op_lt (Z.smp hj) ⟨hi, rfl, .inl rfl⟩).le⟩
  · refine ⟨.beforeJump i, .afterJump i, .before hi ha h1, .after hi ha h1, ?_⟩
    filter_upwards [jump_facts Z.good.env hi ha h1] with j ⟨d, z, e, _, _, h2, _, _, _, h3⟩ hj
    have e1 : (Z.smp hj).T i = stp p ω c.key.requests m n (.beforeJump i) j := (firstAt_eq hi).trans h3
    have e2 : (Z.smp hj).U i = (Z.smp hj).T i + 1 := P1884.jump_U _ ⟨hi, ha, .inr h1⟩ h1
    have e3 : stp p ω c.key.requests m n (.afterJump i) j = stp p ω c.key.requests m n (.beforeJump i) j + 1 := after_eq h2
    exact ⟨e1, by rw [e2, e1, e3], by omega⟩
  · obtain rfl : a = n := ha
    refine ⟨t, t, .stop (List.mem_of_getElem? hi), .stop (List.mem_of_getElem? hi), .of_forall fun j hj => ⟨firstAt_eq hi, lastAt_eq hi, le_rfl⟩⟩

/-- **Two least lengths of one caller are equal or far apart, and all are large.** -/
theorem sep_ev (Z : Site p ω m c) (n : S12.Address) : ∀ᶠ j in atTop, ∀ hj : c.Realized (p.finite j ω) (p.scale j) m, Sep (Z.smp hj) n := by
  have self : ∀ t j σ, lowAt (fun j => p.finite j ω) p.scale c.key.requests m n t t σ j = sideLen (p.finite j ω) n (stp p ω c.key.requests m n t j) σ := fun t j σ => by
    unfold lowAt; rw [low_self]
  -- the three numbers of one operation as one family
  have fam : ∀ i r, (P865.reqs c)[i]? = some r → r.address = n → moves r = true → ∃ f : Fin 3 → MosaicTime × MosaicTime,
      (∀ a, IsCut c.key.requests n (f a).1 ∧ IsCut c.key.requests n (f a).2 ∧ ∀ᶠ j in atTop, stp p ω c.key.requests m n (f a).1 j ≤ stp p ω c.key.requests m n (f a).2 j) ∧
      ∀ᶠ j in atTop, ∀ hj : c.Realized (p.finite j ω) (p.scale j) m, ∀ (σ : F14.Side) (g : ℤ),
        (g = sideLen (p.finite j ω) n ((Z.smp hj).T i) σ ∨ g = low (p.finite j ω) n ((Z.smp hj).T i) ((Z.smp hj).U i) σ ∨ g = sideLen (p.finite j ω) n ((Z.smp hj).U i) σ) →
          ∃ a, g = lowAt (fun j => p.finite j ω) p.scale c.key.requests m n (f a).1 (f a).2 σ j := by
    intro i r hi ha hm
    obtain ⟨t, u, ht, hu, H⟩ := cuts_of Z hi ha hm
    refine ⟨![(t, t), (t, u), (u, u)], fun a => ?_, ?_⟩
    · fin_cases a
      · exact ⟨ht, ht, .of_forall fun _ => le_rfl⟩
      · exact ⟨ht, hu, by filter_upwards [H, Z.real] with j h1 h2; exact (h1 h2).2.2⟩
      · exact ⟨hu, hu, .of_forall fun _ => le_rfl⟩
    · filter_upwards [H] with j h1 hj σ g hg
      obtain ⟨e1, e2, -⟩ := h1 hj
      rw [e1, e2] at hg
      rcases hg with rfl | rfl | rfl
      · exact ⟨0, (self t j σ).symm⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, (self u j σ).symm⟩
  have key : ∀ᶠ j in atTop, ∀ i r, (P865.reqs c)[i]? = some r → ∀ i' r', (P865.reqs c)[i']? = some r' → r.address = n → moves r = true → r'.address = n → moves r' = true →
      ∀ hj : c.Realized (p.finite j ω) (p.scale j) m, ∀ (σ : F14.Side) (g g' : ℤ),
        (g = sideLen (p.finite j ω) n ((Z.smp hj).T i) σ ∨ g = low (p.finite j ω) n ((Z.smp hj).T i) ((Z.smp hj).U i) σ ∨ g = sideLen (p.finite j ω) n ((Z.smp hj).U i) σ) →
        (g' = sideLen (p.finite j ω) n ((Z.smp hj).T i') σ ∨ g' = low (p.finite j ω) n ((Z.smp hj).T i') ((Z.smp hj).U i') σ ∨ g' = sideLen (p.finite j ω) n ((Z.smp hj).U i') σ) →
          5 ≤ g ∧ (g ≤ g' + 5 → g' ≤ g + 5 → g = g') := by
    refine all_reqs (Q := fun i r j => ∀ i' r', (P865.reqs c)[i']? = some r' → r.address = n → moves r = true → r'.address = n → moves r' = true →
      ∀ hj : c.Realized (p.finite j ω) (p.scale j) m, ∀ (σ : F14.Side) (g g' : ℤ),
        (g = sideLen (p.finite j ω) n ((Z.smp hj).T i) σ ∨ g = low (p.finite j ω) n ((Z.smp hj).T i) ((Z.smp hj).U i) σ ∨ g = sideLen (p.finite j ω) n ((Z.smp hj).U i) σ) →
        (g' = sideLen (p.finite j ω) n ((Z.smp hj).T i') σ ∨ g' = low (p.finite j ω) n ((Z.smp hj).T i') ((Z.smp hj).U i') σ ∨ g' = sideLen (p.finite j ω) n ((Z.smp hj).U i') σ) →
          5 ≤ g ∧ (g ≤ g' + 5 → g' ≤ g + 5 → g = g')) fun i r hi => ?_
    refine all_reqs (Q := fun i' r' j => r.address = n → moves r = true → r'.address = n → moves r' = true →
      ∀ hj : c.Realized (p.finite j ω) (p.scale j) m, ∀ (σ : F14.Side) (g g' : ℤ),
        (g = sideLen (p.finite j ω) n ((Z.smp hj).T i) σ ∨ g = low (p.finite j ω) n ((Z.smp hj).T i) ((Z.smp hj).U i) σ ∨ g = sideLen (p.finite j ω) n ((Z.smp hj).U i) σ) →
        (g' = sideLen (p.finite j ω) n ((Z.smp hj).T i') σ ∨ g' = low (p.finite j ω) n ((Z.smp hj).T i') ((Z.smp hj).U i') σ ∨ g' = sideLen (p.finite j ω) n ((Z.smp hj).U i') σ) →
          5 ≤ g ∧ (g ≤ g' + 5 → g' ≤ g + 5 → g = g')) fun i' r' hi' => ?_
    by_cases hc : r.address = n ∧ moves r = true ∧ r'.address = n ∧ moves r' = true
    swap
    · exact .of_forall fun j h1 h2 h3 h4 => (hc ⟨h1, h2, h3, h4⟩).elim
    obtain ⟨h1, h2, h3, h4⟩ := hc
    have hn := here_of Z hi h1 h2
    obtain ⟨f, F, F'⟩ := fam i r hi h1 h2
    obtain ⟨f', E, E'⟩ := fam i' r' hi' h3 h4
    have sides : ∀ {Q : F14.Side → ℕ → Prop}, (∀ σ, ∀ᶠ j in atTop, Q σ j) → ∀ᶠ j in atTop, ∀ σ, Q σ j := fun h => by
      filter_upwards [h .left, h .right] with j a b σ; cases σ; exacts [a, b]
    have big := sides fun σ => eventually_all.2 fun a : Fin 3 => low_top Z.good hn (F a).1 (F a).2.1 σ (F a).2.2.frequently 5
    let L := fun (t : MosaicTime × MosaicTime) (σ : F14.Side) (j : ℕ) => lowAt (fun j => p.finite j ω) p.scale c.key.requests m n t.1 t.2 σ j
    have near1 : ∀ σ a b, ∀ᶠ j in atTop, L (f a) σ j ≤ L (f' b) σ j + 5 → L (f' b) σ j ≤ L (f a) σ j + 5 → L (f a) σ j = L (f' b) σ j := fun σ a b => by
      by_contra hne
      have H := Z.good.lows_sp hn (F a).1 (F a).2.1 (E b).1 (E b).2.1 σ
      have h5 := sp_near H 5 ((not_eventually.1 hne).mono fun j hj => by push Not at hj; exact ⟨hj.1, hj.2.1⟩)
      exact hne (h5.mono fun j hj _ _ => hj)
    have near := sides fun σ => eventually_all.2 fun a : Fin 3 => eventually_all.2 fun b : Fin 3 => near1 σ a b
    filter_upwards [big, near, F', E'] with j b1 b2 b3 b4 _ _ _ _ hj σ g g' hg hg'
    obtain ⟨a, rfl⟩ := b3 hj σ g hg
    obtain ⟨b, rfl⟩ := b4 hj σ g' hg'
    exact ⟨b1 σ a, fun k1 k2 => b2 σ a b k1 k2⟩
  filter_upwards [key] with j H hj σ g g' ⟨i, r, h1, h2, h3, h4⟩ ⟨i', r', h1', h2', h3', h4'⟩
  exact H i r h1 i' r' h1' h2 h3 h2' h3' hj σ g g' h4 h4'

end good

/-- Nothing comes after a terminal. -/
theorem after_stop (A : Smp c) {i0 : ℕ} {t : MosaicTime} (h0 : (P865.reqs c)[i0]? = some (.terminal n t)) (h : Op c n i r) : A.U i ≤ A.T i0 := by
  have hne : i ≠ i0 := by
    rintro rfl
    cases h.1.symm.trans h0
    rcases h.2.2 with h | h <;> cases h
  have hs := A.adm.separate i r i0 _ h.1 h0 hne
  obtain ⟨h1, h2, h3⟩ := h
  rw [show A.T i0 = _ from firstAt_eq h0, show A.U i = _ from lastAt_eq h1]
  unfold MosaicPiece.Separate at hs
  rw [request_eq, request_eq] at hs
  cases r <;> simp_all [MosaicRequest.isSweep, MosaicRequest.isJump, MosaicRequest.address]

/-- A fresh disk retained at its birth is the only operation of its caller. -/
theorem alone (A : Smp c) {i0 : ℕ} (h0 : (P865.reqs c)[i0]? = some (.terminal n .start)) (hf : P866.freshAt A.x n = some true) : ¬ Work c A.x i r n := by
  intro h
  have hop : Op c n i r → False := fun hop => by
    have h1 := after_stop A h0 hop
    have h2 := P1884.op_lt A hop
    have h3 : A.T i0 = 0 := by rw [show A.T i0 = _ from firstAt_eq h0]; rfl
    omega
  rcases P1803.moves_cases h.2.2.1 with h1 | h1 | ⟨b, t, rfl⟩
  · exact hop ⟨h.1, h.2.1, .inl h1⟩
  · exact hop ⟨h.1, h.2.1, .inr h1⟩
  · obtain rfl : b = n := h.2.1
    obtain rfl := P865.terminal_unique A.adm h.1 h0
    cases h.1.symm.trans h0
    exact h.2.2.2 ⟨rfl, hf⟩

end CriticalFK.P1936
#print axioms CriticalFK.P1936.sep_ev
