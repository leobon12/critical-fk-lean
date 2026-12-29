import CriticalFK.P372Walks
import CriticalFK.P372Paths
import CriticalFK.S17StatementsCertificates

/-! P363. A protected certificate is the same as eventual realization of its two ends inside every
open neighborhood of the protection: the record which jumps from the first to the second end, spends
its whole budget there and has the protection as every closed subrange is coherent. (P373 found the
same reduction independently.) Consequences: diagonal closure and symmetry. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P363
open S17

variable {Ω : Type*} {O : Window} {W : ℕ → Type*}

/-- One walk whose whole-edge portions at the two ends lie in `V` and obey the losses. -/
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

theorem EndWalk.mono {E : PassageData Ω O W} {ω : Ω} {j : ℕ} {V V' : Set O} {x y : O}
    {t t' ε ε' η η' : ℝ≥0} {w : W j} (h : EndWalk E ω j V x y t ε η w) (hV : V ⊆ V')
    (hε : ε ≤ ε') (hη : η ≤ η') (ht : t + η ≤ t' + η') : EndWalk E ω j V' x y t' ε' η' w := by
  obtain ⟨hw, d0, d1, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, c1, c2, c3⟩ := h
  have e : (ε : ℝ) ≤ ε' := by exact_mod_cast hε
  have e' : (η : ℝ≥0∞) ≤ η' := by exact_mod_cast hη
  exact ⟨hw, d0.trans_le e, d1.trans_le e, ⟨a1, a2.trans hV, a3.trans e'⟩,
    ⟨b1, b2.trans hV, b3.trans (by exact_mod_cast ht)⟩, c1, c2.trans hV, c3.trans e'⟩

def EndRealized (E : PassageData Ω O W) (ω : Ω) (K : Set O) (x y : O) (t : ℝ≥0) : Prop :=
  ∀ V : Set O, IsOpen V → K ⊆ V → ∀ ε η : ℝ≥0, 0 < ε → 0 < η →
    ∀ᶠ j in atTop, ∃ w : W j, EndWalk E ω j V x y t ε η w

/-- The record of the two ends. -/
def endRecord {X : Type*} (K : Set X) (x y : X) (t : ℝ≥0) : CertificateRecord X :=
  ⟨fun q => if q = 0 then x else y, fun q => if q = 0 then 0 else t, fun _ _ => K⟩

theorem mark_one_ne : (1 : MarkTime) ≠ 0 := fun h =>
  one_ne_zero (congrArg Subtype.val h : (1 : ℚ) = 0)

theorem mark_ne {a b : MarkTime} (h : a ≤ b) (ha : a ≠ 0) : b ≠ 0 := by
  rintro rfl; exact ha (le_antisymm h a.2.1)

theorem endRecord_coherent {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {x y : X} (hx : x ∈ K) (hy : y ∈ K) (t : ℝ≥0) : (endRecord K x y t).Coherent K x y t := by
  refine ⟨hK, by simp [endRecord], by simp [endRecord, mark_one_ne], by simp [endRecord],
    by simp [endRecord, mark_one_ne], ?_, Subset.rfl, ?_, fun a b c _ _ => (union_self K).symm⟩
  · intro a b hab
    by_cases ha : a = 0
    · simp [endRecord, ha]
    · simp [endRecord, ha, mark_ne hab ha]
  · intro a b _
    refine ⟨hK, ?_, ?_⟩ <;> simp only [endRecord] <;> split_ifs <;> assumption

theorem certificate_iff (E : PassageData Ω O W) (ω : Ω) (K : Set O) (x y : O) (t : ℝ≥0) :
    ProtectedCertificate E ω K x y t ↔
      IsCompact K ∧ x ∈ K ∧ y ∈ K ∧ EndRealized E ω K x y t := by
  classical
  constructor
  · rintro ⟨r, ⟨hK, h0, h1, -, hs1, -, hsub, hc, hu⟩, hr⟩
    have h01 : (0 : MarkTime) ≤ 1 := (1 : MarkTime).2.1
    have e0 : r.subrange 0 0 ⊆ K := (subset_union_left.trans_eq (hu 0 0 1 le_rfl h01).symm).trans hsub
    have e1 : r.subrange 1 1 ⊆ K := (subset_union_right.trans_eq (hu 0 1 1 h01 le_rfl).symm).trans hsub
    refine ⟨hK, hsub (h0 ▸ (hc 0 1 h01).2.1), hsub (h1 ▸ (hc 0 1 h01).2.2), ?_⟩
    intro V hV hKV ε η hε hη
    have h := hr 1 ![0, 1] (by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all) rfl rfl (fun _ _ => V)
      (fun a b hab => ⟨hV, by
        fin_cases a <;> fin_cases b
        · exact e0.trans hKV
        · exact hsub.trans hKV
        · exact absurd hab (by simp)
        · exact e1.trans hKV⟩) ε η hε hη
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
      by simp [hs1, mark_one_ne], ?_, ?_⟩
    · intro a b hab
      by_cases ha : s a = 0
      · simp [ha]
      · simp [ha, mark_ne (hs hab) ha]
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
      · have hb : s b ≠ 0 := mark_ne (hs hab) ha
        simp only [ha, hb, ite_false]
        exact ⟨p11.1, p11.2.1.trans (hsubV a b hab), by simpa [endRecord, ha, hb] using p11.2.2⟩

/-- Diagonal closure at a fixed protection, for arbitrary passage data. -/
theorem certificate_closed (E : PassageData Ω O W) (ω : Ω) (K : Set O) (x y : O) (t : ℝ≥0)
    (h : ∀ ε : ℝ≥0, 0 < ε → ProtectedCertificate E ω K x y (t + ε)) :
    ProtectedCertificate E ω K x y t := by
  have h1 := (certificate_iff E ω K x y _).1 (h 1 one_pos)
  refine (certificate_iff E ω K x y t).2 ⟨h1.1, h1.2.1, h1.2.2.1, ?_⟩
  intro V hV hKV ε η hε hη
  have h2 := ((certificate_iff E ω K x y _).1 (h (η / 2) (half_pos hη))).2.2.2
    V hV hKV ε (η / 2) hε (half_pos hη)
  filter_upwards [h2] with j ⟨w, hw⟩
  exact ⟨w, hw.mono Subset.rfl le_rfl (half_le_self hη.le) (by rw [add_assoc, add_halves])⟩

theorem certificate_mono {E : PassageData Ω O W} {ω : Ω} {K K' : Set O} {x y : O} {t t' : ℝ≥0}
    (h : ProtectedCertificate E ω K x y t) (hK' : IsCompact K') (hK : K ⊆ K') (ht : t ≤ t') :
    ProtectedCertificate E ω K' x y t' := by
  obtain ⟨-, hx, hy, h⟩ := (certificate_iff E ω K x y t).1 h
  refine (certificate_iff E ω K' x y t').2 ⟨hK', hK hx, hK hy, ?_⟩
  intro V hV hKV ε η hε hη
  filter_upwards [h V hV (hK.trans hKV) ε η hε hη] with j ⟨w, hw⟩
  exact ⟨w, hw.mono Subset.rfl le_rfl le_rfl (add_le_add_left ht _)⟩

/-- For actual walk readers only the ends, the range and the cost of the whole walk matter. -/
def FreeWalk (E : PassageData Ω O W) (ω : Ω) (j : ℕ) (V : Set O) (x y : O) (ε : ℝ≥0)
    (c : ℝ≥0∞) (w : W j) : Prop :=
  E.available ω j w ∧ dist (E.draw ω j w 0) x < ε ∧ dist (E.draw ω j w 1) y < ε ∧
    range (E.draw ω j w) ⊆ V ∧ E.cost ω j w ≤ c

theorem certificate_iff_free {E : PassageData Ω O W} (hE : E.WalkLaws) (ω : Ω) (K : Set O)
    (x y : O) (t : ℝ≥0) :
    ProtectedCertificate E ω K x y t ↔ IsCompact K ∧ x ∈ K ∧ y ∈ K ∧
      ∀ V : Set O, IsOpen V → K ⊆ V → ∀ ε η : ℝ≥0, 0 < ε → 0 < η →
        ∀ᶠ j in atTop, ∃ w : W j, FreeWalk E ω j V x y ε ((t : ℝ≥0∞) + η) w := by
  rw [certificate_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h V hV hKV ε η hε hη
    filter_upwards [h V hV hKV ε η hε hη] with j ⟨w, hw, d0, d1, _, ⟨b1, b2, b3⟩, _⟩
    obtain ⟨-, -, e0, e1, -⟩ := (hE ω j w hw).2.2.1 0 _ (Nat.zero_le _) le_rfl
    exact ⟨_, b1, e0 ▸ d0, e1 ▸ d1, b2, b3⟩
  · intro h V hV hKV ε η hε hη
    filter_upwards [h V hV hKV ε η hε hη] with j ⟨w, hw, d0, d1, hr, hc⟩
    obtain ⟨v0, v1, L, -⟩ := hE ω j w hw
    obtain ⟨a1, a2, -, -, a5⟩ := L 0 0 le_rfl (Nat.zero_le _)
    obtain ⟨b1, b2, -, -, b5⟩ := L 0 _ (Nat.zero_le _) le_rfl
    obtain ⟨c1, c2, -, -, c5⟩ := L _ _ le_rfl le_rfl
    refine ⟨w, hw, v0 ▸ d0, v1 ▸ d1, ⟨a1, a5.trans hr, ?_⟩, ⟨b1, b5.trans hr, ?_⟩,
      ⟨c1, c5.trans hr, ?_⟩⟩
    · simp [PassageData.cost, a2]
    · rw [PassageData.cost, b2]; exact hc
    · simp [PassageData.cost, c2]

/-- Reversal of the walks. -/
theorem certificate_symm {E : PassageData Ω O W} (hE : E.WalkLaws) {ω : Ω} {K : Set O} {x y : O}
    {t : ℝ≥0} (h : ProtectedCertificate E ω K x y t) : ProtectedCertificate E ω K y x t := by
  obtain ⟨hK, hx, hy, h⟩ := (certificate_iff_free hE ω K x y t).1 h
  refine (certificate_iff_free hE ω K y x t).2 ⟨hK, hy, hx, ?_⟩
  intro V hV hKV ε η hε hη
  filter_upwards [h V hV hKV ε η hε hη] with j ⟨w, hw, d0, d1, hr, hc⟩
  obtain ⟨b1, b2, b3, b4, b5⟩ := (hE ω j w hw).2.2.2
  exact ⟨_, b1, b3 ▸ d1, b4 ▸ d0, b5 ▸ hr, by rwa [PassageData.cost, b2]⟩

theorem F_U_symm {E : PassageData Ω O W} (hE : E.WalkLaws) (ω : Ω) (U : Set O) (x y : O) :
    F_U E ω U x y = F_U E ω U y x := by
  have h : ∀ t, CertificateBudget E ω U x y t ↔ CertificateBudget E ω U y x t := fun t =>
    exists_congr fun K => and_congr_right fun _ => and_congr_right fun _ =>
      ⟨certificate_symm hE, certificate_symm hE⟩
  simp only [F_U, h, eq_comm (a := x) (b := y)]

end CriticalFK.P363
