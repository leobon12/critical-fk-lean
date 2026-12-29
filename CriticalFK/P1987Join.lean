import CriticalFK.P1987Main

/-! P1987: the blueprints of the keys k'_i are legal (`LegalFit`), once their numbers are known to behave like those of the charts x_i (`Sheets`):
the tree theorem `P1987Fit.tree`. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1987
open I01 P1402 P1893
open P1302 (callers readsTarget)

/-- The words of the keys k'_i along the charts x_i: blueprints B'_i whose numbers behave like those of the B_i, and every continuation of them is
drawn with the data of k'_i. -/
def Sheets : Prop := OnScales fun c bound P => ∀ ok, Quiet c P ok → ∀ s, Generic c s → ∀ J M X J' K, Duel c bound P ok s J M X J' K →
  ∀ ι L, Fixes c (fun i => P (J i)) M X ι L →
  ∀ (B : ℕ → Blueprint) (W : ℕ → Views), (∀ i, Legal c (B i) (W i) ∧ Drawn c (P (J i)) (M i) (X i) (P (J i)) (keyOf c (P (J i)) (M i) (X i)) (B i) ∧
    Aims c (X i) (B i) (W i) ∧ ∀ a ∈ callers c, (W i).birth a = poolBirth (X i) a) →
  ∃ (E : S12.Address → Prop) (β : S12.Address → S12.Address) (T : S12.Address → Set Pair) (B' : ℕ → Blueprint), Tracks c E β ι T B B' ∧
    (∀ i, ∀ a ∈ callers c, poolBirth (X i) a = β a) ∧
    ∀ᶠ i in atTop, ∀ B'', Agree c E (B' i) B'' → Drawn c (P (J i)) (M i) (X i) (P (J' i)) (K i) B''

theorem legalFit_of (h : Sheets) : LegalFit := by
  intro c hc bound P hP hlim ok hQ s hs J M X J' K D ι L hL B W hBW
  obtain ⟨E, β, T, B', hT, hβ, hB⟩ := h c hc bound P hP hlim ok hQ s hs J M X J' K D ι L hL B W hBW
  have hW : ∀ i, Known c β ι (B i) (W i) := fun i => by
    obtain ⟨h1, -, h3, h4⟩ := hBW i
    refine ⟨h1, fun a ha => (h4 a ha).trans (hβ i a ha), fun a ha hr => ?_⟩
    obtain ⟨n, v, g1, g2⟩ := h3 a hr
    rw [hL.1 i a hr, Option.some.injEq] at g1
    subst g1
    rw [h4 a ha, hβ i a ha] at g2
    exact ⟨v, g2⟩
  filter_upwards [tree hT hW, hB] with i h1 h2
  obtain ⟨B'', W'', g1, g2, g3, g4⟩ := h1
  refine ⟨B'', W'', g2, h2 B'' g1, fun a hr => ?_, fun a ha => (g3 a ha).trans (hβ i a ha).symm⟩
  obtain ⟨v, g5⟩ := g4 a (reads_mem hr) hr
  exact ⟨ι a, v, hL.1 i a hr, by rw [g3 a (reads_mem hr)]; exact g5⟩

end CriticalFK.P1987
