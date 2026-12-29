import CriticalFK.P503Chord
import CriticalFK.P503Words

noncomputable section
open scoped Classical
namespace CriticalFK.P503
open Equiv S03 ST1 P73

def outerLabels {l q : ℕ} (D : Disk l) (E : Disk q) : FaceOuter E D ≃ I01.BridgeDart D E where
  toFun
    | .inl (.inl (.inl a)) => .inl (.inr a)
    | .inl (.inl (.inr _)) => .inr false
    | .inl (.inr _) => .inr true
    | .inr a => .inl (.inl a)
  invFun
    | .inl (.inl a) => .inr a
    | .inl (.inr a) => .inl (.inl (.inl a))
    | .inr false => .inl (.inl (.inr ()))
    | .inr true => .inl (.inr ())
  left_inv := by rintro (((a | ⟨⟩) | ⟨⟩) | a) <;> rfl
  right_inv := by rintro ((a | a) | (_ | _)) <;> rfl

theorem outerLabels_flip {l q : ℕ} (D : Disk l) (E : Disk q) (a : FaceOuter E D) :
    outerLabels D E (faceOuterFlip E D a) = I01.bridgeFlip D E (outerLabels D E a) := by
  rcases a with ((a | ⟨⟩) | ⟨⟩) | a
  · change outerLabels D E (.inl (chordFlip E (.inl (.inl a)))) = _
    rw [chordFlip_old]
    cases E with
    | inl E => exact Fin.elim0 a
    | inr E => rfl
  · change outerLabels D E (.inl (chordFlip E (.inl (.inr ())))) = _
    rw [chordFlip_root]; rfl
  · change outerLabels D E (.inl (chordFlip E (.inr ()))) = _
    rw [chordFlip_new]; rfl
  · change (Sum.inl (.inl (P84.dA D a)) : I01.BridgeDart D E) = .inl (.inl (diskFlip D a))
    rw [P84.dA_apply]

theorem outerLabels_crossed {l q : ℕ} (D : Disk l) (E : Disk q) (a : FaceOuter E D) :
    faceOuterCrossed E D a ↔ I01.bridgeCrossed D E (outerLabels D E a) := by
  rcases a with ((a | ⟨⟩) | ⟨⟩) | a <;> rfl

theorem rank_cast {m n : ℕ} (h : m = n) (w : Fin n → Bool) (j : ℕ) (b : Bool) :
    P84.rk (fun i => w (finCongr h i)) j b = P84.rk w j b := by
  subst n; rfl

variable {l q k : ℕ} (D : Disk l) (E : Disk q)
  (hk : 0 < k) (hle : k ≤ q+1) (w : RingWord k l)
  (word : List Bool) (hlen : word.length = k+l)
  (hw : ∀ i : Fin (k+l), word[finCongr hlen.symm i] = w.val i)

def faceLabels : (faceRing E D k hk hle w).Y ≃ I01.FaceDart D E word.length :=
  sumCongr (outerLabels D E) (prodCongr (finCongr hlen.symm) (Equiv.refl Bool))

include hw in
theorem word_rank (i : Fin (k+l)) (b : Bool) :
    P84.rk w.val i.val b = ((word.take i.val).filter (fun x => x == b)).length := by
  have hf : w.val = fun j => word[finCongr hlen.symm j] := funext (fun j => (hw j).symm)
  rw [hf]
  exact (rank_cast hlen.symm (fun j : Fin word.length => word[j]) i.val b).trans
    (rank_list word i.val (by have := i.isLt; omega) b)

include hw in
theorem word_blue_count : (word.filter id).length = k := by
  have hf : w.val = fun j => word[finCongr hlen.symm j] := funext (fun j => (hw j).symm)
  have hh := rank_cast hlen.symm (fun j : Fin word.length => word[j]) (k+l) true
  rw [← hf,P84.rk_tot] at hh
  have hr := rank_list word (k+l) (by omega) true
  rw [← hh,List.take_of_length_le (by omega)] at hr
  have he : (fun b : Bool => b == true) = id := by funext b; cases b <;> rfl
  rw [he] at hr
  exact hr.symm

include hw in
theorem faceLabels_base (i : Fin (k+l)) :
    I01.faceBase D E word (finCongr hlen.symm i) =
      some (.inl (outerLabels D E ((faceRing E D k hk hle w).base i))) := by
  have hr := word_rank (q := q) w word hlen hw i (w.val i)
  simp only [I01.faceBase]
  rw [hw]
  simp only [finCongr_apply,Fin.val_cast]
  rw [← hr]
  cases hi : w.val i
  · simp only [Bool.false_eq_true,↓reduceIte]
    obtain ⟨d,hd,he⟩ := faceRing_red_at E D k hk hle w i hi
    rw [he,hd]
    rfl
  · simp only [↓reduceIte]
    rw [faceRing_blue E D k hk hle w i hi]
    have hb : P84.rk w.val i.val true < k := P84.rk_lt w i true hi
    by_cases hz : P84.rk w.val i.val true = 0
    · rw [if_pos hz,hz]; rfl
    · rw [if_neg hz]
      have hn : P84.rk w.val i.val true - 1 + 1 = P84.rk w.val i.val true := by omega
      rw [← hn,chord_iter_new E k _ hle (by omega)]
      have ht := capFace_iter E (P84.rk w.val i.val true - 1) (by omega)
      obtain ⟨d,hd⟩ : ∃ d, boundaryDart E (P84.rk w.val i.val true - 1) = some d := by
        cases hh : boundaryDart E (P84.rk w.val i.val true - 1) with
        | none => rw [hh] at ht; cases ht
        | some d => exact ⟨d,rfl⟩
      rw [hd] at ht
      have hh := Option.some.inj ht
      rw [hh,hn,hd]
      rfl

end CriticalFK.P503
