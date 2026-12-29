import CriticalFK.P2130Loop
import CriticalFK.P1514Defs

/-! P2130: two pieces which meet. If T belongs to a sweep or terminal disk p, V to another one p', and the two triangles have a common side, then this side is on
the rim which one of the two sweeps left (`Left`): it was made by this sweep, and it is there at its end. -/
noncomputable section
open Set
open scoped Classical ENNReal
namespace CriticalFK.P2130
open I01 S03 P1856 P872 P2138 P873 P865 P1343

variable {x : PalmSample}

/-- The base of T was made by the sweep p and is still a slot at its end. -/
def Left (p : MosaicPiece x) (T : TutteTriangle (ST1.representative x.2.1.1.1)) : Prop :=
  (∃ a t u, p.request = .sweep a t u) ∧ ∃ z w, p.before = some z ∧ p.after = some w ∧
    sideNumber (.inr T : TutteSide (ST1.representative x.2.1.1.1)) ∈ w.disk.boundary ∧ sideNumber (.inr T : TutteSide (ST1.representative x.2.1.1.1)) ∉ z.disk.boundary

theorem Meet.symm {n : ℕ+} {M : ST1.Decorated n} {T V : TutteTriangle M} (h : Meet T V) : Meet V T := by
  rcases h with h | ⟨v, w, hv, hw, h⟩
  · exact .inl (by rw [← h, P70.tutteFlip_involutive M])
  · exact .inr ⟨w, v, hw, hv, by rw [← h, P70.tutteFlip_involutive M]⟩

/-- The base of T is on the rim of one disk and T belongs to the other: not for one caller below the other. -/
theorem no_cross {a b : S12.Address} (hab : Under a b) {l l' : ℕ} {z z'} (hz : mosaicState x a l = some z) (hz' : mosaicState x b l' = some z')
    {T V : TutteTriangle (ST1.representative x.2.1.1.1)} (hT : In z.disk T) (hV : sideNumber (.inr V : TutteSide _) ∈ z.disk.boundary)
    (hV' : In z'.disk V) (hT' : sideNumber (.inr T : TutteSide _) ∈ z'.disk.boundary) : False := by
  have fz := P1118.state_fit hz
  have fz' := P1118.state_fit hz'
  obtain ⟨c, hc⟩ := P1118.caller_of_state hz
  obtain ⟨c', hc'⟩ := P1118.caller_of_state hz'
  have hasV : Has (range z'.disk.dart) (sideNumber (.inr V : TutteSide _)) := by
    obtain ⟨d, -, hd⟩ := in_base fz'.exact hV'
    exact ⟨_, ⟨d, rfl⟩, by rw [hd]⟩
  have hasT : Has (range z.disk.dart) (sideNumber (.inr T : TutteSide _)) := by
    obtain ⟨d, -, hd⟩ := in_base fz.exact hT
    exact ⟨_, ⟨d, rfl⟩, by rw [hd]⟩
  rcases P1514.under_strict hab with rfl | ⟨s, hs⟩
  · rcases Nat.le_total l l' with h | h
    · exact in_off fz'.exact fz'.injective hV' (state_keep hc h hz hz' hV hasV)
    · exact in_off fz.exact fz.injective hT (state_keep hc h hz' hz hT' hasT)
  · obtain ⟨d, hd, hsub⟩ := under_some hs hc'
    obtain ⟨k, e, he, hde, hn, ha⟩ := child_darts hd
    have h1 : Has (nameDarts x b) (sideNumber (.inr V : TutteSide _)) := hasV.mono fun q hq => st_sub hc' l' ⟨z', hz', hq⟩
    have h2 : Has (range e.child.dart) (sideNumber (.inr V : TutteSide _)) := hn ▸ h1.mono hsub
    have hSt : Has (St x a l) (sideNumber (.inr V : TutteSide _)) := by
      obtain ⟨r, -, hr⟩ := P1312.mem_boundary.1 hV
      exact ⟨_, ⟨z, hz, r, rfl⟩, hr⟩
    have hle : l ≤ k := by
      by_contra hk
      exact (h2.mono ha).clash hSt (at_st hc (not_le.1 hk))
    obtain ⟨y, hy, hpe, -, hsp, -⟩ := step_data hc he
    have h3 := state_keep hc hle hz hy hV (h2.mono hsp.child)
    have h4 : sideNumber (.inr V : TutteSide _) ∈ d.disk.boundary := by rw [hde]; exact (step_keep hpe h3).1 h2
    have h5 := down_keep hs hd hc' h4 h1
    exact in_off fz'.exact fz'.injective hV' (state_keep hc' (Nat.zero_le l') (P874.requestState_zero hc') hz' h5 hasV)

section piece
variable {P : ℝ} {h : ℕ} {m : MosaicMarks}

/-- A sweep or a terminal disk. -/
def Kind (p : MosaicPiece x) : Prop := (∃ a t u, p.request = .sweep a t u) ∨ ∃ a t, p.request = .terminal a t

/-- One side of a contact. -/
theorem one_side {p : MosaicPiece x} {j : ℕ} (hp : (finiteMosaicPieces x P h m)[j]? = some p) (hv : p.Valid P (mosaicRequests h) m) (hk : Kind p)
    {T V : TutteTriangle (ST1.representative x.2.1.1.1)} (hT : Own p T) (hV : ¬ Own p V) (hm : Meet T V) :
    Left p T ∨ ∃ l z, mosaicState x p.request.address l = some z ∧ In z.disk T ∧ sideNumber (.inr V : TutteSide _) ∈ z.disk.boundary := by
  have hg := P1118.piece_get hp
  rcases hk with ⟨a, t, u, hr⟩ | ⟨a, t, hr⟩
  · rw [hr] at hg
    obtain ⟨-, h1, h2, h3⟩ := hv
    rw [hr] at h3
    obtain ⟨-, -, h4, h5⟩ := h3
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 h1
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h2
    have hz' : mosaicState x a p.first = some z := by rw [← hz, hg]; rfl
    have hw' : mosaicState x a (p.first + p.events.length) = some w := by
      rw [h5, Nat.add_sub_cancel' h4.le, ← hw, hg]; rfl
    have fz := P1118.state_fit hz'
    have fw := P1118.state_fit hw'
    obtain ⟨k1, k2⟩ := own_sweep_in hr hg hT hz' hw'
    rcases meet_in fz.exact hm k1 with k3 | ⟨-, k3⟩
    · left
      rcases sweep_cover hr hg hz' hw' k3 with k4 | k4
      · exact absurd k4 hV
      · rcases meet_in fw.exact hm.symm k4 with k5 | ⟨-, k5⟩
        · exact absurd k5 k2
        · exact ⟨⟨a, t, u, hr⟩, z, w, hz, hw, k5, in_off fz.exact fz.injective k1⟩
    · exact .inr ⟨p.first, z, by rw [hr]; exact hz', k1, k3⟩
  · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hv.2.2.1
    have hz' : mosaicState x a p.first = some z := by rw [← hz, hg, hr]; rfl
    have k1 := (own_terminal hr hp hz).1 hT
    rcases meet_in (P1118.state_fit hz').exact hm k1 with k3 | ⟨-, k3⟩
    · exact absurd ((own_terminal hr hp hz).2 k3) hV
    · exact .inr ⟨p.first, z, by rw [hr]; exact hz', k1, k3⟩

theorem kind_occurs {p : MosaicPiece x} {j : ℕ} (hp : (finiteMosaicPieces x P h m)[j]? = some p) (hk : Kind p) : Occurs (mosaicRequests h) p.request.address := by
  have h1 : (mosaicRequests h)[j]? = some p.request := by
    unfold finiteMosaicPieces at hp
    rw [List.getElem?_map] at hp
    obtain ⟨⟨r, i⟩, hr, rfl⟩ := Option.map_eq_some_iff.mp hp
    rw [List.getElem?_zipIdx] at hr
    obtain ⟨r', h1, h2⟩ := Option.map_eq_some_iff.mp hr
    simp only [Prod.mk.injEq] at h2
    rw [h1, h2.1]; dsimp only; rw [P873.read_request]
  refine P1514.occurs_of h1 ?_
  rintro ⟨t, u, hc⟩
  rcases hk with ⟨a, t, u, hr⟩ | ⟨a, t, hr⟩ <;> rw [hr] at hc <;> cases hc

/-- **Two pieces which meet.** -/
theorem two_sides (H : finiteMosaicAdmissible x P h m) {p p' : MosaicPiece x} {j j' : ℕ} (hp : (finiteMosaicPieces x P h m)[j]? = some p)
    (hp' : (finiteMosaicPieces x P h m)[j']? = some p') (hk : Kind p) (hk' : Kind p') {T V : TutteTriangle (ST1.representative x.2.1.1.1)}
    (hT : Own p T) (hV : Own p' V) (hV' : ¬ Own p V) (hT' : ¬ Own p' T) (hm : Meet T V) : Left p T ∨ Left p' V := by
  rcases one_side hp (H.2.1 p (List.mem_of_getElem? hp)) hk hT hV' hm with h1 | ⟨l, z, hz, h1, h2⟩
  · exact .inl h1
  rcases one_side hp' (H.2.1 p' (List.mem_of_getElem? hp')) hk' hV hT' hm.symm with h3 | ⟨l', z', hz', h3, h4⟩
  · exact .inr h3
  exfalso
  obtain ⟨c, hc⟩ := P1118.caller_of_state hz
  obtain ⟨c', hc'⟩ := P1118.caller_of_state hz'
  rcases nest (unique_of H) (kind_occurs hp hk) (kind_occurs hp' hk') hc hc' with k | k | k
  · exact no_cross k hz hz' h1 h2 h3 h4
  · exact no_cross k hz' hz h3 h4 h1 h2
  · obtain ⟨d, -, hd⟩ := in_base (P1118.state_fit hz).exact h1
    obtain ⟨r, -, hr⟩ := P1312.mem_boundary.1 h4
    have e : z'.disk.dart r = z.disk.dart d := P656.sideNumber_injective (by rw [hr, hd])
    exact disjoint_left.1 k (st_sub hc l ⟨z, hz, d, rfl⟩) (e ▸ st_sub hc' l' ⟨z', hz', r, rfl⟩)
end piece

end CriticalFK.P2130
#print axioms CriticalFK.P2130.two_sides
