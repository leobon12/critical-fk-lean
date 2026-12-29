import CriticalFK.P1893Plan
import CriticalFK.P1984Read
import CriticalFK.P1984Jumps
import CriticalFK.P1984Leaps
import CriticalFK.P1960Defs

/-! P1984: at one key and one choice of marks the nuisance data may be exchanged (`Gap4_of`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1984
open I01 P1402 P1893
open P1302 (callers)
open P1751 (npart npMass Even NPart)
open H22 (hidden)
open P1923 (lin centralForm)

/-- The exchange at one chart whose key is calm. -/
theorem exchange_at (hB : Build) (hO : Order) {c : FiniteChartCode} (hc : c.Separable) {P : ℝ} (hP : 1 < P) {m : MosaicMarks} {x : PalmSample}
    (D : Draft c P m x) (hx : codeAt c P m x = c) (C : Calm c P (keyOf c P m x)) {n : NPart c} (hn : npMass c P m x n ≠ 0) (E : Even c P n) :
    ∃ y, Draft c P m y ∧ codeAt c P m y = c ∧ keyOf c P m y = keyOf c P m x ∧ hidden c P m y = hidden c P m x ∧ npart c P m y = n := by
  have W := D.whole hx
  have F := fits_of hn
  have hb0 : 0 < palmBlue x := D.2.2.2.2.1
  have hword : ∀ i, keyWord c (keyOf c P m x) i = (actualSweep x P c.key.requests m i).map Prod.fst := fun i => P562.raw_key_word ..
  have hS : Swap c P m x (centralNew c P m x n) (itemNew c P m x n) (restNew c P m x n) := by
    refine swap_ok W F hP E hb0 fun κ hκ i hi => ?_
    have h := C.name i hi κ hκ
    have h1 : P * lin c (centralForm c) (keyScales c P (keyOf c P m x)) = palmBlue x := by
      rw [show keyOf c P m x = rawChartKey c x P m from rfl, P1960.lin_central W.1]
      field_simp
    rw [h1] at h
    exact hword i ▸ h
  have hK : Keep c P m x (centralNew c P m x n) (itemNew c P m x n) :=
    keep_ok W F hP E fun ε hε h0 i hi => hword i ▸ C.jump i hi ε hε h0
  obtain ⟨y, h1, h2, h3, h4⟩ := hB (trim c x) _ _ (print_legal W hb0 hS) (print_selects W hS) (by
    change S03.centralWindow (centralNew c P m x n).length (centralNew c P m x n).sum
    rw [hS.len, hS.sum]; exact D.2.2.2.2.2.1)
  have G : Game c P m x y (centralNew c P m x n) (itemNew c P m x n) (restNew c P m x n) := ⟨W, hb0, D.2.2.2.2.2.2.1, hS, h4⟩
  have Dy := G.draft hK hO hc hP D (level_ok W F E) ⟨h1, h2, h3⟩
  have hy : codeAt c P m y = c := (G.code hK D Dy).trans hx
  have Sy := P1921.st_of (Dy.whole hy)
  exact ⟨y, Dy, hy, G.key hK Sy (Shown.same G hK Sy F), G.hide hK, Shown.nuisance G hK Sy F⟩

/-- **Exchange of the nuisance data at one key.** -/
theorem Gap4_of : CriticalFK.P1893.Gap4 := by
  intro hB hO c hc bound P hP1 hP
  refine ⟨fun _ _ => True, ?_, fun s hs => ?_⟩
  · unfold Usual
    simp
  · obtain ⟨V, hV, hsV, hev⟩ := calm_near hP1 hP hs
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hev
    refine ⟨V, hV, hsV, n₀, fun j hj k _ _ hk m x _ D hx hkey n hn E => ?_⟩
    subst hkey
    refine exchange_at hB hO hc (hP1 j) D hx (hn₀ j hj _ hk ?_) hn E
    rw [show keyOf c (P j) m x = rawChartKey c x (P j) m from rfl, P1960.lin_central (D.whole hx).1]
    exact div_pos (Nat.cast_pos.2 D.2.2.2.2.1) (one_pos.trans (hP1 j))

end CriticalFK.P1984
