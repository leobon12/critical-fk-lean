import CriticalFK.S48DefsFinite
import CriticalFK.P73Incidences

/-! P488: **volumes add along the exploration.** One step identifies the darts of the disk with the darts of the two parts and
finitely many new ones; the number of darts is `3 · volume + perimeter`, so this is counting, no geometry. -/
noncomputable section
open Set
open scoped BigOperators Classical
namespace CriticalFK.P488
open S48

def vol (D : S08.Filling) : ℕ := S03.diskVolume D.2

lemma vol_zero {D : S08.Filling} (h : D.1 = 0) : vol D = 0 := by
  obtain ⟨p, D⟩ := D
  change p = 0 at h
  subst h
  rcases D with u | T
  · rfl
  · exact absurd T.2.property.1 (lt_irrefl 0)

lemma vol_parity (D : S08.Filling) : vol D % 2 = D.1 % 2 := P73.disk_volume_parity D.2

instance dart_finite {p : ℕ} (D : S03.Disk p) : Finite (S03.DiskDart D) := by
  rcases D with u | T
  · exact inferInstanceAs (Finite (Fin 0))
  · exact inferInstanceAs (Finite (ST1.Dart T.1))

lemma card_darts (D : S08.Filling) : Nat.card (S03.DiskDart D.2) = 3 * vol D + D.1 := by
  rw [vol, P73.disk_volume_perimeter]
  obtain ⟨p, u | T⟩ := D
  · change Nat.card (Fin 0) = 2 * 0; simp
  · change Nat.card (ST1.Dart T.1) = 2 * (T.1 : ℕ)
    simp [ST1.Dart, mul_comm]

lemma runWord_length (s : F14.Side) (runs : List ℕ) : (I01.runWord s runs).length = runs.length + runs.sum := by
  have h : ∀ l : List ℕ, ((l.map fun r => true :: List.replicate r false).flatten).length = l.length + l.sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, ih, List.length_cons, List.length_replicate, List.sum_cons]
      omega
  unfold I01.runWord
  rw [h]; split_ifs <;> simp

/-- The triangles which a step uses up: none for a bridge, the ring for a face. -/
def stepVol : F14.Step → ℕ
  | .bridge _ _ => 0
  | .face _ runs => runs.length + runs.sum

lemma card_bridge (C E : S08.Filling) : Nat.card (I01.BridgeDart C.2 E.2) = (3 * vol C + C.1) + (3 * vol E + E.1) + 2 := by
  rw [Nat.card_sum, Nat.card_sum, card_darts, card_darts]; simp

lemma card_face (C E : S08.Filling) (m : ℕ) :
    Nat.card (I01.FaceDart C.2 E.2 m) = (3 * vol C + C.1) + (3 * vol E + E.1) + 2 + 2 * m := by
  rw [Nat.card_sum, Nat.card_sum, Nat.card_sum, card_darts, card_darts, Nat.card_prod]; simp [mul_comm]

lemma reroot_vol {E E₀ : S08.Filling} {i : ℕ} {r : S03.DiskDart E.2 ≃ S03.DiskDart E₀.2} (h : IsReroot E E₀ i r) :
    vol E = vol E₀ := by
  have h1 := Nat.card_congr r
  rw [card_darts, card_darts, h.1] at h1
  omega

theorem attach_vol {D : S08.Filling} {a : F14.Step} {C E : Piece D} (h : Attach D a C E) :
    vol D = vol C.filling + vol E.filling + stepVol a := by
  match a, h with
  | .bridge .left j, ⟨_, E₀, r, e, h1, h2, _⟩ =>
    have h3 := Nat.card_congr e
    rw [card_bridge, card_darts] at h3
    have h4 := reroot_vol h1
    simp only [stepVol]; omega
  | .bridge .right j, ⟨_, E₀, r, e, h1, h2, _⟩ =>
    have h3 := Nat.card_congr e
    rw [card_bridge, card_darts] at h3
    have h4 := reroot_vol h1
    simp only [stepVol]; omega
  | .face s runs, ⟨_, h0, E₀, r, e, h1, h2, _⟩ =>
    have h3 := Nat.card_congr e
    rw [card_face, card_darts, runWord_length] at h3
    have h4 := reroot_vol h1
    simp only [stepVol]; omega

/-- **Volumes add along a run**: pieces, survivor included, and the triangles of the discovered rings. -/
theorem run_vol {D : S08.Filling} {E : Piece D} {b : S08.SideLengths} {w : List F14.Step} {l : List (Piece D)}
    (h : Run D E b w l) : vol E.filling = (l.map fun P => vol P.filling).sum + (w.map stepVol).sum := by
  induction h with
  | stop E b h => simp
  | step T b c a w l C E hT hc hC h hr ih =>
    have h1 := attach_vol h
    change vol E.filling = _ at ih
    simp only [List.map_cons, List.sum_cons]
    change vol T.filling = vol C.filling + _ + _
    omega

end CriticalFK.P488
#print axioms CriticalFK.P488.run_vol
