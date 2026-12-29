import CriticalFK.P503Bridge
import CriticalFK.P503Reroot
import CriticalFK.P503FaceTransport

noncomputable section
open scoped Classical
namespace CriticalFK.P503
open Equiv S03 ST1 P73 I01 F14

theorem bridgeAssembly_stats {p q : ℕ} {D : Disk p} {E : Disk q} {T : Disk (p+q+2)}
    (h : BridgeAssembly D E T) :
    diskVolume T = diskVolume D + diskVolume E ∧
      diskLoops T = diskLoops D + diskLoops E := by
  cases T with
  | inl T => have := T.property; omega
  | inr T =>
    obtain ⟨e⟩ := (isom_enc T _ _ _ _).mp ((bridgeAssembly_iff D E).mp h)
    constructor
    · have hf := cycleCount_equiv _ _ e.e e.face
      rw [cycleCount_rotation] at hf
      change Fintype.card (Face (representative T.2.val).1.val) = _ at hf
      change Fintype.card (Face _) - 1 = _
      rw [hf]
      exact bridgeJoin_volume D E
    · change loopCount _ = _
      rw [enc_loopCount e]
      exact bridgeJoin_loops D E

theorem faceIsom_iff {l q k p : ℕ} (D : Disk l) (E : Disk q)
    (hk : 0 < k) (hle : k ≤ q+1) (w : RingWord k l)
    (word : List Bool) (hlen : word.length = k+l)
    (hw : ∀ i : Fin (k+l), word[finCongr hlen.symm i] = w.val i) (T : Disk p) :
    DiskIsomorphism T (faceFlip D E) (faceNext D E word) (faceCrossed D E) (.inl (.inr false)) ↔
    DiskIsomorphism T (faceRing E D k hk hle w).flipP (faceRing E D k hk hle w).nextP
      (Sum.elim (faceOuterCrossed E D) (fun _ => True)) (.inl (faceRoot E D)) := by
  let e := faceLabels D E hk hle w word hlen
  have hf : ∀ a, e ((faceRing E D k hk hle w).flipP a) = faceFlip D E (e a) :=
    faceLabels_flip D E hk hle w word hlen
  have hg : ∀ a, e ((faceRing E D k hk hle w).nextP a) = faceNext D E word (e a) :=
    faceLabels_next D E hk hle w word hlen hw
  have hx := faceLabels_crossed D E hk hle w word hlen
  constructor
  · intro h
    exact isom_transport e.symm
      (f' := (faceRing E D k hk hle w).flipP)
      (g' := (faceRing E D k hk hle w).nextP)
      (P' := Sum.elim (faceOuterCrossed E D) (fun _ => True))
      (fun a => by apply e.injective; rw [apply_symm_apply,hf,apply_symm_apply])
      (fun a => by apply e.injective; rw [apply_symm_apply,hg,apply_symm_apply])
      (fun a => by rw [hx,apply_symm_apply]) h
  · exact isom_transport e hf hg hx

def ringWordOfList {k l : ℕ} (word : List Bool) (hlen : word.length = k+l)
    (hcount : (word.filter id).length = k) : RingWord k l := by
  refine ⟨fun i => word[finCongr hlen.symm i],?_⟩
  rw [← P84.rk_all]
  have hh := rank_cast hlen.symm (fun j : Fin word.length => word[j]) (k+l) true
  refine hh.trans ?_
  rw [rank_list word (k+l) (by omega),List.take_of_length_le (by omega)]
  have he : (fun b : Bool => b == true) = id := by funext b; cases b <;> rfl
  rw [he,hcount]

theorem faceAssembly_exists {l q p : ℕ} (side : Side) (runs : List ℕ)
    (D : Disk l) (E : Disk q) (hp : 0 < p) (hk : 0 < runs.length)
    (hl : runs.sum = l) (hq : q+2 = p+runs.length) :
    ∃ T : Disk p, FaceAssembly side runs D E T := by
  let word := runWord side runs
  have hlen : word.length = runs.length+l := (runWord_counts side runs).1.trans (by rw [hl])
  let w := ringWordOfList word hlen (runWord_counts side runs).2
  have hle : runs.length ≤ q+1 := by omega
  have heq : q+2-runs.length = p := by omega
  have hh := faceRing_realize E D runs.length hk hle w
  rw [heq] at hh
  obtain ⟨T,hT⟩ := hh
  refine ⟨.inr T,hk,hl,hq,?_⟩
  exact (faceIsom_iff D E hk hle w word hlen (fun _ => rfl) (.inr T)).mpr
    ((isom_enc T _ _ _ _).mpr hT)

theorem faceAssembly_stats {l q p : ℕ} {side : Side} {runs : List ℕ}
    {D : Disk l} {E : Disk q} {T : Disk p} (h : FaceAssembly side runs D E T) :
    diskVolume T = runs.length + l + diskVolume D + diskVolume E ∧
      diskLoops T = 1 + diskLoops D + diskLoops E := by
  obtain ⟨hk,hl,hq,h⟩ := h
  cases T with
  | inl T =>
    obtain ⟨e,hf,hg,hx,hr,-⟩ := h
    cases hr
  | inr T =>
    have hp := T.2.property.1
    have hle : runs.length ≤ q+1 := by omega
    let word := runWord side runs
    have hlen : word.length = runs.length+l := (runWord_counts side runs).1.trans (by rw [hl])
    let w := ringWordOfList word hlen (runWord_counts side runs).2
    obtain ⟨e⟩ := (isom_enc T _ _ _ _).mp
      ((faceIsom_iff D E hk hle w word hlen (fun _ => rfl) (.inr T)).mp h)
    constructor
    · have hf := cycleCount_equiv _ _ e.e e.face
      rw [cycleCount_rotation] at hf
      change Fintype.card (Face (representative T.2.val).1.val) = _ at hf
      change Fintype.card (Face _) - 1 = _
      rw [hf,faceRing_volume]
      omega
    · change loopCount _ = _
      rw [enc_loopCount e,faceRing_loops]
      omega

end CriticalFK.P503
