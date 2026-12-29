import CriticalFK.P2119Defs

/-! P2119: exchanging one filling in the data: what is read, and the weight. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P2119
open I01 P564
open P1302 (callers CallerCode)
open P1596 (noCode)

/-- Weight of a filling in the critical disk of its own perimeter. -/
def atom (G : S08.Filling) : ℝ≥0∞ := S13.terminalAtomMass (some G.1) G

variable {c : FiniteChartCode} {P : ℝ} {D : Data} {s : Site} {F G : S08.Filling}

theorem got_lt (h : got c s D = some F) : ∃ o, D.1.1.2[(callers c).idxOf s.1]? = some (some o) ∧ getDisk s.2 o = some F := by
  obtain ⟨o, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨o, by simpa [nodeOf, Option.join_eq_some_iff] using h1, h2⟩

theorem get_set {t : Option ℕ} {o : CallerCode} (h : getDisk t o = some F) : getDisk t (setDisk G t o) = some G := by
  cases t with
  | none => rfl
  | some t =>
    unfold getDisk setDisk at *
    dsimp only at *
    split_ifs at h ⊢ with h1
    obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.1 h
    simp [he]

theorem set_set (t : Option ℕ) (o : CallerCode) : setDisk F t (setDisk G t o) = setDisk F t o := by
  cases t with
  | none => rfl
  | some t =>
    unfold setDisk
    dsimp only
    rw [List.modify_modify_eq]; rfl

theorem set_self {t : Option ℕ} {o : CallerCode} (h : getDisk t o = some F) : setDisk F t o = o := by
  cases t with
  | none => cases o; cases h; rfl
  | some t =>
    unfold getDisk at h
    unfold setDisk
    dsimp only at *
    split_ifs at h with h1
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
    cases o
    simp only [CallerCode.mk.injEq, true_and, and_true]
    refine List.ext_getElem? fun i => ?_
    rw [List.getElem?_modify]
    by_cases hi : t = i
    · subst hi; rw [he]; simp
    · simp [hi]

theorem got_put (h : got c s D = some F) : got c s (put c s G D) = some G := by
  obtain ⟨o, h1, h2⟩ := got_lt h
  have : nodeOf c (put c s G D) s.1 = some (setDisk G s.2 o) := by
    simp [nodeOf, put, h1]
  rw [got, this, Option.bind_some, get_set h2]

theorem put_put : put c s F (put c s G D) = put c s F D := by
  unfold put
  dsimp only
  rw [List.modify_modify_eq]
  congr 5
  funext o
  cases o <;> simp [set_set]

theorem put_self (h : got c s D = some F) : put c s F D = D := by
  obtain ⟨o, h1, h2⟩ := got_lt h
  have : D.1.1.2.modify ((callers c).idxOf s.1) (Option.map (setDisk F s.2)) = D.1.1.2 := by
    refine List.ext_getElem? fun i => ?_
    rw [List.getElem?_modify]
    by_cases hi : (callers c).idxOf s.1 = i
    · rw [← hi, h1]; simp [set_self h2]
    · simp [hi]
  unfold put
  rw [this]

/-- The data before are found from the data after. -/
theorem put_back (h : got c s D = some F) : put c s F (put c s G D) = D := by rw [put_put, put_self h]

/-! The weight. -/
theorem list_ratio {X : Type*} (φ : X × ℕ → ℝ≥0∞) (g : X → X) (a b : ℝ≥0∞) : ∀ (l : List X) (t k : ℕ) (e : X), l[t]? = some e →
    φ (g e, k + t) * a = φ (e, k + t) * b → (((l.modify t g).zipIdx k).map φ).prod * a = ((l.zipIdx k).map φ).prod * b
  | [], t, k, e, h, _ => by simp at h
  | x :: l, 0, k, e, h, h' => by
    cases h
    simp only [List.modify_zero_cons, List.zipIdx_cons, List.map_cons, List.prod_cons]
    rw [mul_right_comm]
    rw [add_zero] at h'
    rw [h', mul_right_comm]
  | x :: l, t+1, k, e, h, h' => by
    simp only [List.modify_succ_cons, List.zipIdx_cons, List.map_cons, List.prod_cons, mul_assoc]
    rw [list_ratio φ g a b l t (k+1) e (by simpa using h) (by rwa [show k + 1 + t = k + (t+1) by omega])]

theorem body_ratio {t : Option ℕ} {o : CallerCode} (h : getDisk t o = some F) (hG : G.1 = F.1) :
    P1595.bodyMass (setDisk G t o) * atom F = P1595.bodyMass o * atom G := by
  cases t with
  | none =>
    cases h
    unfold P1595.bodyMass setDisk
    dsimp only
    rw [hG]
    unfold atom
    rw [hG]
    ring
  | some t =>
    unfold getDisk at h
    dsimp only at h
    split_ifs at h with h1
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
    have key := list_ratio (fun q : (F14.Step × S08.Filling) × ℕ => ENNReal.ofReal (S08.markedWeight q.1.1) *
      if q.2 ∈ o.entered then 1 else S13.terminalAtomMass (some q.1.1.child) q.1.2) (fun e => (e.1, G)) (atom e.2) (atom G) o.steps t 0 e he (by
        simp only [zero_add, h1, ite_false, mul_assoc]
        congr 1
        unfold atom S13.terminalAtomMass
        simp only [Option.some.injEq, hG, ite_true]
        split_ifs with h2
        · exact mul_comm _ _
        · simp)
    unfold P1595.bodyMass setDisk
    dsimp only
    rw [mul_right_comm, mul_assoc (ENNReal.ofReal _), key]
    ring

theorem pull {p x y a b q : ℝ≥0∞} (h : x * a = y * b) : p * x * q * a = p * y * q * b := by
  calc _ = p * (x * a) * q := by ring
    _ = _ := by rw [h]; ring

theorem node_ratio {t : Option ℕ} {o : CallerCode} (h : getDisk t o = some F) (hG : G.1 = F.1) (src φ : Bool) (l : List ℕ) :
    P1920.nodeMass src φ (setDisk G t o) l * atom F = P1920.nodeMass src φ o l * atom G := by
  have hs : (setDisk G t o).size = o.size := by cases t <;> rfl
  unfold P1920.nodeMass
  rw [hs]
  exact pull (body_ratio h hG)

theorem mass_ratio (h : got c s D = some F) (hl : D.1.1.2.length = (callers c).length) (hG : G.1 = F.1) :
    massD c P (put c s G D) * atom F = massD c P D * atom G := by
  obtain ⟨o, h1, h2⟩ := got_lt h
  have hs : s.1 ∈ callers c := by
    rw [← List.idxOf_lt_length_iff, ← hl]
    exact (List.getElem?_eq_some_iff.1 h1).1
  have hn : nodeOf c (put c s G D) s.1 = some (setDisk G s.2 o) := by simp [nodeOf, put, h1]
  have hn0 : nodeOf c D s.1 = some o := by simp [nodeOf, h1]
  have ho : ∀ a ∈ (callers c).toFinset.erase s.1, nodeOf c (put c s G D) a = nodeOf c D a := by
    intro a ha
    obtain ⟨h3, h4⟩ := Finset.mem_erase.1 ha
    have : (callers c).idxOf s.1 ≠ (callers c).idxOf a := fun h => h3 ((List.idxOf_inj hs).1 h).symm
    simp [nodeOf, put, this]
  have hL : ∀ a, listOf c (put c s G D) a = listOf c D a := fun a => rfl
  unfold massD
  rw [← Finset.mul_prod_erase _ _ (List.mem_toFinset.2 hs), ← Finset.mul_prod_erase _ _ (List.mem_toFinset.2 hs)]
  rw [Finset.prod_congr rfl fun a ha => by rw [ho a ha, hL]]
  simp only [hL, hn, hn0, Option.getD_some]
  have := node_ratio h2 hG (P1920.srcOf c s.1) (listOf c D s.1).isSome (((listOf c D s.1).map Prod.snd).getD [])
  change P1302.ringMass P D.1.1.1 * _ * _ * _ = _
  simp only [mul_assoc (P1302.ringMass P D.1.1.1), mul_assoc _ _ (2⁻¹ : ℝ≥0∞)]
  have h3 := pull (p := P1302.ringMass P D.1.1.1) (q := (∏ a ∈ (callers c).toFinset.erase s.1,
    P1920.nodeMass (P1920.srcOf c a) (listOf c D a).isSome ((nodeOf c D a).getD noCode) (((listOf c D a).map Prod.snd).getD [])) * 2⁻¹) this
  simpa only [mul_assoc] using h3

end CriticalFK.P2119
