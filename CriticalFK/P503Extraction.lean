import CriticalFK.P503Assemblies

noncomputable section
open scoped Classical
namespace CriticalFK.P503
open Equiv S03 ST1 P73 I01 F14

theorem baseRing_runs {k l : ℕ} (hk : 0 < k) (w : BaseRing k l) (side : Side) :
    ∃ rs, 0 < rs.length ∧ rs.length = k ∧ rs.sum = l ∧
      runWord side rs = List.ofFn w.val.val := by
  let word := List.ofFn w.val.val
  have hlen : word.length = k+l := List.length_ofFn
  have hw : ∀ i : Fin (k+l), word[finCongr hlen.symm i] = w.val.val i := by
    intro i
    simp [word]
  have hzero : word[0]'(by omega) = true := by
    exact (hw ⟨0,by omega⟩).trans (w.property _ rfl)
  have hhead : word.head? = some true := by
    cases he : word with
    | nil => simp only [he,List.length_nil] at hlen; omega
    | cons b bs => simpa only [he,List.getElem_cons_zero,List.head?_cons] using congrArg some hzero
  obtain ⟨rs,hr,he⟩ := word_runs word hhead side
  have hc := word_blue_count (q := 0) w.val word hlen hw
  have hn := runWord_counts side rs
  rw [he] at hn
  exact ⟨rs,hr,hn.2.symm.trans hc,by omega,he⟩

theorem extract_face {p : ℕ} (T : PositiveDisk p) (side : Side)
    (hn : faceOf (representative T.2.val).1 (edgeFlip T.1 (root T.1)) ≠
      faceOf (representative T.2.val).1 (root T.1)) :
    ∃ l q, ∃ (D : Disk l) (E : Disk q) (rs : List ℕ),
      FaceAssembly side rs D E (.inr T) := by
  obtain ⟨k,l,q,E,D,hk,hle,w,hp,henc⟩ := face_reconstruction T.2.property hn
  obtain ⟨rs,hr,hrk,hrl,hw⟩ := baseRing_runs hk w side
  subst k; subst l
  have hlen : (runWord side rs).length = rs.length+rs.sum := (runWord_counts side rs).1
  have hword : ∀ i : Fin (rs.length+rs.sum),
      (runWord side rs)[finCongr hlen.symm i] = w.val.val i := by
    intro i
    simp [hw]
  refine ⟨rs.sum,q,D,E,rs,hr,rfl,by omega,?_⟩
  exact (faceIsom_iff D E hk hle w.val (runWord side rs) hlen hword (.inr T)).mpr
    ((isom_enc T _ _ _ _).mpr henc)

theorem bridge_children_smaller {p q : ℕ} {D : Disk p} {E : Disk q}
    {T : Disk (p+q+2)} (h : BridgeAssembly D E T) :
    diskEdges D < diskEdges T ∧ diskEdges E < diskEdges T := by
  have hv := (bridgeAssembly_stats h).1
  have hT := disk_volume_perimeter T
  have hD := disk_volume_perimeter D
  have hE := disk_volume_perimeter E
  omega

theorem face_children_smaller {l q p : ℕ} {D : Disk l} {E : Disk q}
    {T : Disk p} {s : Side} {rs : List ℕ} (h : FaceAssembly s rs D E T) :
    diskEdges D < diskEdges T ∧ diskEdges E < diskEdges T := by
  have hv := (faceAssembly_stats h).1
  have hT := disk_volume_perimeter T
  have hD := disk_volume_perimeter D
  have hE := disk_volume_perimeter E
  have hk := h.1
  have hq := h.2.2.1
  omega

end CriticalFK.P503
