import CriticalFK.P842Construction

/-! The arbitrary extension of a cap's dart permutation does not affect keys. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P842
open I01 S48 P657

theorem birthMap_congr {φ ψ : ℕ → ℕ} {blue : Bool} {inside : Set ℕ}
    (h : ∀ i ∈ inside, φ i = ψ i) :
    P659.birthMap φ blue inside = P659.birthMap ψ blue inside := by
  funext q
  cases q with
  | nil => rfl
  | cons c q =>
    cases q with
    | nil => rfl
    | cons a l =>
      by_cases hc : c ≤ 1 ∧ a = 0 ∧ l ≠ [] ∧ l.Pairwise (· ≤ ·) ∧
          ∀ i ∈ l, i ∈ inside
      · have he : l.map φ = l.map ψ :=
          List.map_congr_left fun i hi => h i (hc.2.2.2.2 i hi)
        simp only [P659.birthMap,ite_eq_left hc,P659.sortedImage,he]
      · simp only [P659.birthMap,ite_eq_right hc]

/-- The physical map is fixed by the chosen cap and embedded dart map. -/
theorem sideData_keys_eq {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M}
    (A B : P659.SideData D) (ha : joinedDisk D.filling.2 = some A.cap)
    (hb : joinedDisk D.filling.2 = some B.cap) :
    P659.localKeys A.loopsMap A.births = P659.localKeys B.loopsMap B.births := by
  have hc : A.cap = B.cap := Option.some.inj (ha.symm.trans hb)
  have hi : A.inside = B.inside := by
    unfold P659.SideData.inside
    rw [hc]
  have hn : ∀ i ∈ A.inside, A.names i = B.names i := by
    rintro i ⟨a,rfl⟩
    rw [A.number a]
    change sideNumber (D.dart a) = B.names (sideNumber (A.cap.interior.dart a))
    rw [hc]
    exact (B.number a).symm
  have hb' : A.births = B.births := by
    unfold P659.SideData.births
    rw [birthMap_congr hn,hi]
  have hl : A.loopsMap = B.loopsMap := by
    unfold P659.SideData.loopsMap
    rw [hc]
  rw [hb',hl]

/-- Thus canonical per-child choices inherit the joint injectivity supplied
by CapGeometry, even if its witness used other extensions of the dart names. -/
theorem canonical_keys {D : S08.Filling} (J : JoinedDisk D.1 D.2)
    (u : Seeds) (w : Window)
    (A : (e : TraceChild J u w) → P659.SideData e.val.2.child)
    (ha : ∀ e, joinedDisk e.val.2.child.filling.2 = some (A e).cap) :
    ∀ e : TraceChild J u w, ∃ B,
      sideOption e.val.2.child = some B ∧
      P659.localKeys B.loopsMap B.births =
        P659.localKeys (A e).loopsMap (A e).births := by
  intro e
  obtain ⟨B,hB⟩ := sideOption_exists (A e) (ha e)
  exact ⟨B,hB,sideData_keys_eq B (A e) (sideOption_spec hB) (ha e)⟩

end CriticalFK.P842

#print axioms CriticalFK.P842.canonical_keys
