import CriticalFK.P2022Fill
import CriticalFK.P1925Regroup

/-! P2022: the sum over the hidden data of one key and one choice of sides lies between two sums over words. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P2022
open I01 P1402 P1925
open P1302 (callers readsTarget)
open P1751 (rimLen recorded hiddenMass Hidden)
open P1893 (Generic Draft Loose ListsOk SameKind codeAt keyOf)
open H22 (pool layout TakenBy hiddenOf)

variable {c : FiniteChartCode} {D : Data c} {e : S12.Address → ℕ → ℝ} {d P : ℝ} {m m' : MosaicMarks} {x y : PalmSample}

/-- Hidden data with the sides σ. -/
def withSides (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (k : RawChartKey c) (σ : List (List F14.Side)) : Set Hidden :=
  {h | h ∈ hiddenOf c P m k ∧ h.1.map Prod.fst = σ}

theorem mass_lists (L : List (List F14.Side × ℕ)) (G : S12.Address → Option (ℕ × List ℕ)) : hiddenMass c (L, (callers c).map G) =
    ∏ b ∈ (callers c).toFinset, ((G b).map fun v => ((v.1 : ℝ≥0∞)⁻¹) ^ (v.2.length - recorded c b)).getD 1 := by
  rw [List.prod_toFinset _ (P1598.callers_nodup c), hiddenMass]
  congr 1
  induction callers c with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.zip_cons_cons, ih]

/-- Forget the recorded entries. -/
theorem prod_births (g : S12.Address → ℝ≥0∞) (h : ∀ b ∈ callers c, D.B b ≠ b → g b = 1) : ∏ b ∈ (callers c).toFinset, g b = ∏ b : D.Birth, g b := by
  rw [← Finset.prod_filter_of_ne (p := fun b => D.B b = b) fun b hb hg => by_contra fun h1 => hg (h b (List.mem_toFinset.1 hb) h1)]
  exact Finset.prod_subtype _ (fun b => by simp) g

namespace Sees

theorem mass (h : Sees D e d P m x) {l : D.Birth → List ℕ} (hF : ∀ b : D.Birth, Fit (D.pat b.1 (D.val x b)) (ins (D.pat b.1 (D.val x b)) (l b)))
    (L : List (List F14.Side × ℕ)) : hiddenMass c (L, (callers c).map (D.lists x l)) = ∏ b : D.Birth, ((rimLen x b : ℝ≥0∞)⁻¹) ^ (l b).length := by
  rw [mass_lists, prod_births (D := D)]
  · refine Finset.prod_congr rfl fun b _ => ?_
    have h1 : D.lists x l b = some (rimLen x b, ins (D.pat b.1 (D.val x b)) (l b)) := dite_eq_left b.2
    rw [h1, Option.map_some, Option.getD_some]
    congr 1
    have h2 := del_length _ _ (hF b)
    rw [del_ins, D.pat_count (h.val_some b)] at h2
    have h3 : recorded c b = (D.Rec b).ncard := by
      rw [h.targets.count b b.2.1]
      congr 1
      ext i
      exact exists_congr fun a => ⟨fun h1 => ⟨h1.1, (h.birth a (reads_caller h1.1)).symm.trans h1.2.1, h1.2.2⟩,
        fun h1 => ⟨h1.1, (h.birth a (reads_caller h1.1)).trans h1.2.1, h1.2.2⟩⟩
    dsimp only
    omega
  · intro b _ hb
    have h1 : D.lists x l b = none := dite_eq_right fun h => hb h.2
    rw [h1]; rfl

theorem lists_inj {l l' : D.Birth → List ℕ} (h : (callers c).map (D.lists x l) = (callers c).map (D.lists x l')) : l = l' := by
  funext b
  have h1 := List.map_inj_left.1 h b b.2.1
  have h2 : ∀ l, D.lists x l b = some (rimLen x b, ins (D.pat b.1 (D.val x b)) (l b)) := fun l => dite_eq_left b.2
  rw [h2, h2] at h1
  have h3 := congrArg Prod.snd (Option.some.inj h1)
  rw [← del_ins (D.pat b.1 (D.val x b)) (l b), ← del_ins (D.pat b.1 (D.val x b)) (l' b)]
  exact congrArg _ h3

/-- Mass of the lists with words in L. -/
def listSum (D : Data c) (e : S12.Address → ℕ → ℝ) (d P : ℝ) (x : PalmSample) (L : Set (D.Birth → List (Option (Fin D.q)))) : ℝ≥0∞ :=
  ∑' l : {l : D.Birth → List ℕ | (∀ b, ∀ v ∈ l b, v < rimLen x b) ∧ D.word e d P l ∈ L}, ∏ b : D.Birth, ((rimLen x b : ℝ≥0∞)⁻¹) ^ (l.1 b).length

/-- **THE SQUEEZE.** -/
theorem squeeze (h : Sees D e d P m x) (hrel : P1893.Relist) (hmass : P1893.Mass) (hc : c.Separable) (hP : 1 < P) (hd : 0 ≤ d)
    (he : ∀ b ∈ callers c, ∀ i < D.n b, e b i < e b (i + 1)) {k : RawChartKey c} (hk : keyOf c P m x = k) {σ : List (List F14.Side)}
    (hσ : (layout c P m x).map Prod.fst = σ)
    (hall : ∀ y, Draft c P m y → codeAt c P m y = c → keyOf c P m y = k → (layout c P m y).map Prod.fst = σ →
      Sees D e d P m y ∧ layout c P m y = layout c P m x ∧ ∀ b ∈ callers c, rimLen y b = rimLen x b) :
    listSum D e d P x D.L₀ ≤ ∑' z : withSides c P m k σ, hiddenMass c z ∧
      ∑' z : withSides c P m k σ, hiddenMass c z ≤ listSum D e d P x (D.L₀ ∪ D.L₁) := by
  constructor
  · let Φ : {l : D.Birth → List ℕ | (∀ b, ∀ v ∈ l b, v < rimLen x b) ∧ D.word e d P l ∈ D.L₀} → withSides c P m k σ := fun l =>
      ⟨(layout c P m x, (callers c).map (D.lists x l.1)), hk ▸ h.filling hrel hmass hc hP hd he l.2.1 l.2.2, hσ⟩
    have hΦ : Function.Injective Φ := fun l l' h1 => Subtype.ext (lists_inj (congrArg (fun z => z.1.2) h1))
    refine le_trans (le_of_eq (tsum_congr fun l => ?_)) (ENNReal.tsum_comp_le_tsum_of_injective hΦ fun z => hiddenMass c z)
    exact (h.mass (h.filling_fit l.2.2) _).symm
  · have hex : ∀ z : withSides c P m k σ, ∃ l : D.Birth → List ℕ, ((∀ b, ∀ v ∈ l b, v < rimLen x b) ∧ D.word e d P l ∈ D.L₀ ∪ D.L₁) ∧
        z.1 = (layout c P m x, (callers c).map (D.lists x l)) ∧ hiddenMass c z = ∏ b : D.Birth, ((rimLen x b : ℝ≥0∞)⁻¹) ^ (l b).length := by
      rintro ⟨z, ⟨y, h1, h2, h3⟩, h4⟩
      obtain ⟨y', h5, h6⟩ := P1893.draft_of (by linarith) h1
      have F := P1893.full_of h1.1 h5
      have h7 : H22.hidden c P m y' = z := F.hidden_eq.symm.trans h3
      have h8 : keyOf c P m y' = k := F.key_eq.symm.trans h2
      obtain ⟨S, s1, s2⟩ := hall y' h6 h5.1.1.2 h8 (by rw [← h4, ← h7]; rfl)
      obtain ⟨l, l1, l2, l3, l4⟩ := h.own_word S hd he (h8.trans hk.symm) s2
      have h9 : z = (layout c P m x, (callers c).map (D.lists x l)) := by rw [← h7]; exact Prod.ext s1 l3
      exact ⟨l, ⟨l1, l2⟩, h9, by dsimp only; rw [h9]; exact h.mass l4 _⟩
    choose l l1 l2 l3 using hex
    let Ψ : withSides c P m k σ → {l : D.Birth → List ℕ | (∀ b, ∀ v ∈ l b, v < rimLen x b) ∧ D.word e d P l ∈ D.L₀ ∪ D.L₁} := fun z => ⟨l z, l1 z⟩
    have hΨ : Function.Injective Ψ := fun z z' h1 => Subtype.ext (by
      have h2 : l z = l z' := congrArg Subtype.val h1
      rw [l2 z, l2 z', h2])
    refine le_trans (le_of_eq (tsum_congr l3)) (ENNReal.tsum_comp_le_tsum_of_injective hΨ fun l => ∏ b : D.Birth, ((rimLen x b : ℝ≥0∞)⁻¹) ^ (l.1 b).length)

/-- The same sum over words. -/
theorem listSum_eq (hpos : ∀ b : D.Birth, 0 < rimLen x b) (L : Set (D.Birth → List (Option (Fin D.q)))) : listSum D e d P x L =
    ∑' w : L, ENNReal.ofReal (wordMass (fun (b : D.Birth) a => freq (rimLen x b) (letter D.q (D.n b) (e b) P d) a) w.1) :=
  regroup D.Birth (Option (Fin D.q)) (fun b => rimLen x b) hpos (fun b => letter D.q (D.n b) (e b) P d) L

end Sees
end CriticalFK.P2022
