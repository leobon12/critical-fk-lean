import CriticalFK.S17StatementsShortcuts

/-! P373: a protected certificate is the same as eventual realization of its two ends inside
every open neighborhood of the protection. The record which stays at the first end, spends the
whole budget at once and has the protection as every closed subrange is coherent. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P373
open CriticalFK.S17

variable {Ω : Type*} {O : Window} {W : ℕ → Type*}

/-- One walk whose whole-edge portions cut at its two ends obey the losses. -/
def EndWalk (E : PassageData Ω O W) (ω : Ω) (j : ℕ) (V : Set O) (x y : O) (t ε η : ℝ≥0)
    (w : W j) : Prop :=
  E.available ω j w ∧ dist (E.vertex ω j w 0) x < ε ∧
    dist (E.vertex ω j w (E.edges ω j w)) y < ε ∧
    (E.available ω j (E.part j w 0 0) ∧ range (E.draw ω j (E.part j w 0 0)) ⊆ V ∧
      E.cost ω j (E.part j w 0 0) ≤ η) ∧
    (E.available ω j (E.part j w 0 (E.edges ω j w)) ∧
      range (E.draw ω j (E.part j w 0 (E.edges ω j w))) ⊆ V ∧
      E.cost ω j (E.part j w 0 (E.edges ω j w)) ≤ (t : ℝ≥0∞) + η) ∧
    (E.available ω j (E.part j w (E.edges ω j w) (E.edges ω j w)) ∧
      range (E.draw ω j (E.part j w (E.edges ω j w) (E.edges ω j w))) ⊆ V ∧
      E.cost ω j (E.part j w (E.edges ω j w) (E.edges ω j w)) ≤ η)

def EndRealized (E : PassageData Ω O W) (ω : Ω) (K : Set O) (x y : O) (t : ℝ≥0) : Prop :=
  ∀ V : Set O, IsOpen V → K ⊆ V → ∀ ε η : ℝ≥0, 0 < ε → 0 < η →
    ∀ᶠ j in atTop, ∃ w : W j, EndWalk E ω j V x y t ε η w

/-- The record of the two ends. -/
def endRecord {X : Type*} (K : Set X) (x y : X) (t : ℝ≥0) : CertificateRecord X :=
  ⟨fun q => if q = 0 then x else y, fun q => if q = 0 then 0 else t, fun _ _ => K⟩

theorem one_ne_zero' : (1 : MarkTime) ≠ 0 := by
  intro h
  have : (1 : ℚ) = 0 := congrArg Subtype.val h
  exact one_ne_zero this

theorem mark_zero {a b : MarkTime} (h : a ≤ b) (hb : b = 0) : a = 0 := by
  subst hb; exact Subtype.ext (le_antisymm h a.2.1)

theorem endRecord_coherent {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {x y : X} (hx : x ∈ K) (hy : y ∈ K) (t : ℝ≥0) : (endRecord K x y t).Coherent K x y t := by
  refine ⟨hK, by simp [endRecord], by simp [endRecord, one_ne_zero'], by simp [endRecord],
    by simp [endRecord, one_ne_zero'], ?_, Subset.rfl, ?_, ?_⟩
  · intro a b hab
    simp only [endRecord]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact zero_le
    · exact absurd (mark_zero hab h2) h1
    · exact le_rfl
  · intro a b _
    refine ⟨hK, ?_, ?_⟩ <;> simp only [endRecord] <;> split_ifs <;> assumption
  · intro a b c _ _; simp [endRecord]

theorem certificate_iff (E : PassageData Ω O W) (ω : Ω) (K : Set O) (x y : O) (t : ℝ≥0) :
    ProtectedCertificate E ω K x y t ↔
      IsCompact K ∧ x ∈ K ∧ y ∈ K ∧ EndRealized E ω K x y t := by
  classical
  constructor
  · rintro ⟨r, ⟨hK, h0, h1, hs0, hs1, hsm, hsub, hc, hu⟩, hr⟩
    have hall : ∀ a b : MarkTime, a ≤ b → r.subrange a b ⊆ K := by
      intro a b hab
      refine Subset.trans ?_ hsub
      rw [hu 0 b 1 b.2.1 b.2.2, hu 0 a b a.2.1 hab]
      exact subset_union_right.trans subset_union_left
    refine ⟨hK, hsub (h0 ▸ (hc 0 1 one_ne_zero'.bot_lt.le).2.1),
      hsub (h1 ▸ (hc 0 1 one_ne_zero'.bot_lt.le).2.2), ?_⟩
    intro V hV hKV ε η hε hη
    have h := hr 1 ![0, 1] (by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all) rfl rfl (fun _ _ => V)
      (fun a b hab => ⟨hV, (hall _ _ (by
        fin_cases a <;> fin_cases b <;> simp_all)).trans hKV⟩) ε η hε hη
    filter_upwards [h] with j hj
    obtain ⟨w, k, hw, -, hk0, hk1, hd, hp⟩ := hj
    have hk1' : k 1 = E.edges ω j w := hk1
    have d0 := hd 0
    have d1 := hd 1
    have p00 := hp 0 0 le_rfl
    have p01 := hp 0 1 (Fin.zero_le _)
    have p11 := hp 1 1 le_rfl
    rw [hk0] at d0 p00 p01
    rw [hk1'] at d1 p01 p11
    refine ⟨w, hw, h0 ▸ d0, h1 ▸ d1, ⟨p00.1, p00.2.1, by simpa using p00.2.2⟩,
      ⟨p01.1, p01.2.1, p01.2.2.trans (add_le_add ?_ le_rfl)⟩,
      ⟨p11.1, p11.2.1, by simpa using p11.2.2⟩⟩
    have : r.spent 1 - r.spent 0 ≤ t := tsub_le_self.trans hs1
    exact_mod_cast this
  · rintro ⟨hK, hx, hy, h⟩
    refine ⟨endRecord K x y t, endRecord_coherent hK hx hy t, ?_⟩
    intro n s hs hs0 hs1 V hV ε η hε hη
    let V' : Set O := ⋂ a, ⋂ b, ⋂ (_ : a ≤ b), V a b
    have hV' : IsOpen V' := isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
      isOpen_iInter_of_finite fun hab => (hV a b hab).1
    have hKV : K ⊆ V' := subset_iInter fun a => subset_iInter fun b =>
      subset_iInter fun hab => (hV a b hab).2
    have hsubV : ∀ a b, a ≤ b → V' ⊆ V a b := fun a b hab =>
      (iInter_subset _ a).trans ((iInter_subset _ b).trans (iInter_subset _ hab))
    filter_upwards [h V' hV' hKV ε η hε hη] with j hj
    obtain ⟨w, hw, d0, d1, p00, p01, p11⟩ := hj
    refine ⟨w, fun a => if s a = 0 then 0 else E.edges ω j w, hw, ?_, by simp [hs0],
      by simp [hs1, one_ne_zero'], ?_, ?_⟩
    · intro a b hab
      by_cases ha : s a = 0
      · simp [ha]
      · have hb : s b ≠ 0 := fun hb => ha (mark_zero (hs hab) hb)
        simp [ha, hb]
    · intro a
      by_cases ha : s a = 0
      · simpa [endRecord, ha] using d0
      · simpa [endRecord, ha] using d1
    · intro a b hab
      by_cases ha : s a = 0
      · by_cases hb : s b = 0
        · simp only [ha, hb, ite_true]
          exact ⟨p00.1, p00.2.1.trans (hsubV a b hab), by simpa [endRecord] using p00.2.2⟩
        · simp only [ha, hb, ite_true, ite_false]
          exact ⟨p01.1, p01.2.1.trans (hsubV a b hab), by simpa [endRecord, hb] using p01.2.2⟩
      · have hb : s b ≠ 0 := fun hb => ha (mark_zero (hs hab) hb)
        simp only [ha, hb, ite_false]
        exact ⟨p11.1, p11.2.1.trans (hsubV a b hab), by simpa [endRecord, ha, hb] using p11.2.2⟩

/-- Closed attainability turns a protected sequence into a certificate at its limiting cost. -/
theorem certificate_of_protected {E : PassageData Ω O W} {ω : Ω} (hE : E.WalkLaws)
    (hA : ClosedAttainability E ω) {K : Set O} {x y : O} {r : ℕ → ℕ} {w : (n : ℕ) → W (r n)}
    (hP : Protected E ω r w K x y) {t : ℝ≥0}
    (ht : liminf (fun n => E.cost ω (r n) (w n)) atTop ≤ t) :
    ProtectedCertificate E ω K x y t := by
  refine (certificate_iff E ω K x y t).2 ⟨hP.2.1, hP.2.2.1, hP.2.2.2.1, ?_⟩
  intro V hV hKV ε η hε hη
  have hlow : lowerProtectedBudget E ω K x y ≤ t := by
    refine le_trans ?_ ht
    unfold lowerProtectedBudget
    exact iInf_le_of_le r (iInf_le_of_le w (iInf_le_of_le hP le_rfl))
  filter_upwards [hA K x y t hP.2.1 hP.2.2.1 hP.2.2.2.1 hlow V hV hKV ε η hε hη] with j hj
  obtain ⟨v, hv, d0, d1, hr, hc⟩ := hj
  obtain ⟨v0, v1, L, -⟩ := hE ω j v hv
  obtain ⟨a1, a2, -, -, a5⟩ := L 0 0 le_rfl (Nat.zero_le _)
  obtain ⟨b1, b2, -, -, b5⟩ := L 0 _ (Nat.zero_le _) le_rfl
  obtain ⟨c1, c2, -, -, c5⟩ := L _ _ le_rfl le_rfl
  refine ⟨v, hv, v0 ▸ d0, v1 ▸ d1, ⟨a1, a5.trans hr, ?_⟩, ⟨b1, b5.trans hr, ?_⟩,
    ⟨c1, c5.trans hr, ?_⟩⟩
  · simp [PassageData.cost, a2]
  · rw [PassageData.cost, b2]; exact hc
  · simp [PassageData.cost, c2]

end CriticalFK.P373
