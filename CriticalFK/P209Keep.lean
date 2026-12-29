import CriticalFK.P209Enc
import CriticalFK.P209Local
import CriticalFK.P208Geometry

/-! P209: what survives a change of the system inside the pieces. If two systems have the same walls in a
region which contains every loop off a compact part `K` of the pieces, then the pieces, their
bounding loops and the enclosure relation are the same. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped Classical

namespace CriticalFK.P209
open S10 P202

theorem same_side {W V : Wall} (h : SameWall W V) (s : Side) : W.side s = V.side s :=
  P208.sameWall_side h s

theorem SameIn.symm' {R : Set Sph} {S T : WallSystem} (h : SameIn R S T) : SameIn R T S :=
  ⟨fun W hW hU => (h.2 W hW hU).imp fun _ hV => ⟨hV.1, P208.sameWall_symm hV.2⟩,
    fun W hW hU => (h.1 W hW hU).imp fun _ hV => ⟨hV.1, P208.sameWall_symm hV.2⟩⟩

/-- Loops off `K` lie in `R`. -/
def Off (K R : Set Sph) (S : WallSystem) : Prop :=
  ∀ V, Occurs S V → Disjoint V.loop.trace K → V.loop.trace ⊆ R

/-- A piece with its loop off all pieces. -/
def Edge (S : WallSystem) (P : Wall) (t : Side) (V : Wall) (u : Side) : Prop :=
  Inn S P t V u ∧ Disjoint V.loop.trace (hol S P t)

variable {p : Bool} {S T : WallSystem} (hS : ValidSystem p S) (hT : ValidSystem p T) {P Q : Wall}
  (hP : Occurs S P) (hQ : Occurs T Q) (hPQ : SameWall P Q) {t : Side} {K R : Set Sph}

theorem inn_same {V V' : Wall} {u : Side} (h : Inn S P t V u) (hV' : Occurs T V') (hs : SameWall V V')
    (hPQ : SameWall P Q) : Inn T Q t V' u := by
  refine ⟨hV', ?_, ?_⟩
  · rw [← hs.1, ← hPQ.1]; exact h.2.1
  · rw [← same_side hs, ← same_side hPQ]; exact h.2.2

include hS hP in
theorem exists_edge {V : Wall} {u : Side} (hV : Inn S P t V u) :
    ∃ X v, Edge S P t X v ∧ V.side u ⊆ X.side v := by
  obtain ⟨X, v, h1, h2, h3⟩ := exists_child hS hP hV
  exact ⟨X, v, ⟨h1, child_off hS hP h2⟩, h3⟩

include hS hP hPQ in
theorem keep_sub (hR : SameIn R S T) (hO : Off K R S) (hK : K ⊆ hol S P t) :
    hol S P t ⊆ hol T Q t := by
  rintro x ⟨V, u, hV, hx⟩
  obtain ⟨X, v, hX, hs⟩ := exists_edge hS hP hV
  obtain ⟨X', hX', hXX⟩ := hR.1 X hX.1.1 (hO X hX.1.1 (hX.2.mono_right hK))
  exact ⟨X', v, inn_same hX.1 hX' hXX hPQ, same_side hXX v ▸ hs hx⟩

include hS hT hP hQ hPQ in
theorem keep_hol (hR : SameIn R S T) (hO : Off K R S) (hO' : Off K R T) (hK : K ⊆ hol S P t) :
    hol S P t = hol T Q t :=
  have h := keep_sub hS hP hPQ hR hO hK
  h.antisymm (keep_sub hT hQ (P208.sameWall_symm hPQ) hR.symm' hO' (hK.trans h))

include hS hT hP hQ hPQ in
theorem keep_edge (hR : SameIn R S T) (hO : Off K R S) (hO' : Off K R T) (hK : K ⊆ hol S P t)
    {V : Wall} {u : Side} (hV : Edge S P t V u) :
    V.loop.trace ⊆ R ∧ ∃ V', SameWall V V' ∧ Edge T Q t V' u := by
  have h0 := hO V hV.1.1 (hV.2.mono_right hK)
  obtain ⟨V', hV', hs⟩ := hR.1 V hV.1.1 h0
  refine ⟨h0, V', hs, inn_same hV.1 hV' hs hPQ, ?_⟩
  rw [← keep_hol hS hT hP hQ hPQ hR hO hO' hK, ← hs.1]
  exact hV.2

include hT hQ hPQ in
/-- Enclosure with the parent fixed. -/
theorem keep_enc (hR : SameIn R S T) (hO' : Off K R T) (hK' : K ⊆ hol T Q t) {W W' : Wall}
    (hW : W.Valid) (hWW : SameWall W W') {s : Side} (hE : Enc S W s P t) : Enc T W' s Q t := by
  refine ⟨by rw [← same_side hWW, ← same_side hPQ]; exact hE.1, fun V u hV hd => ?_⟩
  obtain ⟨X, v, hX, hs⟩ := exists_edge hT hQ hV
  obtain ⟨X', hX', hXX⟩ := hR.2 X hX.1.1 (hO' X hX.1.1 (hX.2.mono_right hK'))
  refine hE.2 X' v (inn_same hX.1 hX' (P208.sameWall_symm hXX) (P208.sameWall_symm hPQ)) ?_
  rw [← same_side hWW] at hd
  rw [same_side hXX, ← sub_iff (valid_of hT hX.1.1) (side_open hW s)]
  exact ((sub_iff (valid_of hT hV.1) (side_open hW s)).2 hd).trans hs

omit hPQ hP hQ in
include hS hT in
/-- Enclosure when the system changes inside the enclosed side. -/
theorem keep_out (hR : SameIn R S T) (hO : Off K R S) (hO' : Off K R T) {W W' : Wall}
    (hW : W.Valid) (hWW : SameWall W W') {s : Side} (hK : K ⊆ W.side s) (hP : Occurs S P)
    (hE : Enc S W s P t) : P.loop.trace ⊆ R ∧ ∃ Q, Occurs T Q ∧ SameWall P Q ∧ Enc T W' s Q t := by
  have h0 := hO P hP ((enc_loop hS hW hP hE).mono_right hK)
  obtain ⟨Q, hQ, hPQ⟩ := hR.1 P hP h0
  refine ⟨h0, Q, hQ, hPQ, by rw [← same_side hWW, ← same_side hPQ]; exact hE.1, fun V u hV hd => ?_⟩
  have hVv := valid_of hT hV.1
  rw [← same_side hWW] at hd
  have h1 : W.side s ⊆ V.side u := (sub_iff hVv (side_open hW s)).2 hd
  obtain ⟨V', hV', hVV⟩ := hR.2 V hV.1 (hO' V hV.1 ((side_disj hVv u).symm.mono_right (hK.trans h1)))
  refine hE.2 V' u (inn_same hV hV' (P208.sameWall_symm hVV) (P208.sameWall_symm hPQ)) ?_
  rw [same_side hVV]
  exact hd

end CriticalFK.P209
