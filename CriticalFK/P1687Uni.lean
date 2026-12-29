import CriticalFK.P1687Ring
import CriticalFK.P1648Born
import CriticalFK.P1686Off

/-! P1687: the slots of the window are all in a list or all outside of it, if the labels of the list are arcs above or at the caller. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1687
open I01 S08 P799 P961 P965 P1645 P872 P865 P1514 P1647
open P873 (IsCentral nameDarts)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n q : S12.Address} {h i M : ℕ} {s : F14.Side}
  {T : ℕ → List (ℕ × ℕ)} {r : MosaicRequest}

/-- The slots of the side `s` in front of the jump `i` whose heights differ from the length after it by at most `M`. -/
def Win (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (i : ℕ) (s : F14.Side) (M j : ℕ) : Set ℕ :=
  {v | ∃ z, mosaicState (p.finite j ω) n (stp p ω h m n (.beforeJump i) j) = some z ∧ ∃ k : ℕ, len' p ω h m n i s j - M ≤ k ∧
    (k : ℤ) ≤ len' p ω h m n i s j + M ∧ (z.frame.sideList s)[k]? = some v}

/-- All in or all out. -/
def Uni (W : Set ℕ) (l : List ℕ) : Prop := (∀ v ∈ W, v ∉ l) ∨ ∀ v ∈ W, v ∈ l

theorem Uni.congr {W : Set ℕ} {l l' : List ℕ} (H : Uni W l) (h : ∀ v ∈ W, (v ∈ l) = (v ∈ l')) : Uni W l' :=
  H.imp (fun H v hv h' => H v hv ((h v hv).symm ▸ h')) fun H v hv => h v hv ▸ H v hv

theorem Flat.uni {T : List (ℕ × ℕ)} {j : ℕ} (H : Flat p ω h m n i s M T j) : Uni (Win p ω h m n i s M j) (Lb T) := by
  obtain ⟨z, hz, H⟩ := H
  refine H.imp (fun H v ⟨z', hz', k, h1, h2, h3⟩ h4 => ?_) fun ⟨c, τ, _, H⟩ v ⟨z', hz', k, h1, h2, h3⟩ => ?_
  · cases hz.symm.trans hz'
    obtain ⟨⟨v, d⟩, h5, rfl⟩ := List.mem_map.1 h4
    exact H k h1 h2 d ⟨k, v, d, rfl, rfl, h3, h5⟩
  · cases hz.symm.trans hz'
    obtain ⟨q, w, b, h5, -, h6, h7⟩ := H k h1 h2
    obtain rfl : q = k := by exact_mod_cast h5
    cases h3.symm.trans h6
    exact List.mem_map.2 ⟨_, h7, rfl⟩

/-- The designated jump `i` at `n`, on whose side `s` slots are eaten. -/
structure Jmp (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (i : ℕ) (r : MosaicRequest) (s : F14.Side) : Prop where
  spot : Spot p ω h m
  get : (mosaicRequests h)[i]? = some r
  adr : r.address = n
  jump : r.isJump = true
  less : ∀ᶠ j in atTop, sideLen (p.finite j ω) n (stp p ω h m n (.afterJump i) j) s < sideLen (p.finite j ω) n (stp p ω h m n (.beforeJump i) j) s

namespace Jmp
variable (A : Jmp p ω h m n i r s)
include A

theorem noncentral : ¬ IsCentral r := by rintro ⟨_, _, rfl⟩; cases A.jump
theorem old : ∀ a, r ≠ .fresh a := by rintro a rfl; cases A.jump
theorem occ : Occurs (mosaicRequests h) n := A.adr ▸ occurs_of A.get A.noncentral
theorem named : Named (mosaicRequests h) n := named_of_occurs A.occ
theorem cut : IsCut h n (.beforeJump i) := .before A.get A.adr A.jump

theorem here : Here p ω n := (trace_pos A.spot.env A.named).mono fun _ ⟨c, h, _⟩ => ⟨c, h⟩

theorem live : Live p ω h m n (.beforeJump i) := by
  filter_upwards [trace_pos A.spot.env A.named, A.spot.env.set.legal.at A.get] with j ⟨c, h1, h2⟩ hv
  obtain ⟨z, e, h3, h4, -⟩ := jump_before A.get A.jump hv
  have hd := (jump_first A.jump A.get hv).1
  have hb : stp p ω h m n (.beforeJump i) j = (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r).first := by
    rw [A.adr] at hd
    simp [stp, requestStep, hd]
  exact ⟨c, z, h1, h2, by rw [hb, ← A.adr]; exact h3⟩

theorem uni_side (H : SideK p ω h m (Old p ω h m n (Early p ω h m n i)) T n (.beforeJump i)) :
    ∀ᶠ j in atTop, Uni (Win p ω h m n i s M j) (Lb (T j)) :=
  (flat_of A.spot A.get A.adr A.jump A.less H M).mono fun _ h => h.uni

/-- A list on the sides at an earlier time. -/
theorem uni_later {t : MosaicTime} (H : SideK p ω h m (Old p ω h m n (Early p ω h m n i)) T n t) (ht : IsCut h n t)
    (hle : ∀ᶠ j in atTop, stp p ω h m n t j ≤ stp p ω h m n (.beforeJump i) j) : ∀ᶠ j in atTop, Uni (Win p ω h m n i s M j) (Lb (T j)) :=
  A.uni_side (H.later A.spot ht A.cut hle (.of_forall fun _ => le_rfl) A.live hle)

theorem flat_rim (H : RimK p ω (Old p ω h m n (Early p ω h m n i)) T n) : ∀ᶠ j in atTop, Flat p ω h m n i s M (T j) j :=
  flat_of A.spot A.get A.adr A.jump A.less ((H.start A.spot (early_start i)).later A.spot .start A.cut (early_start i) (.of_forall fun _ => le_rfl)
    A.live (early_start i)) M

theorem uni_rim (H : RimK p ω (Old p ω h m n (Early p ω h m n i)) T n) : ∀ᶠ j in atTop, Uni (Win p ω h m n i s M j) (Lb (T j)) :=
  (A.flat_rim H).mono fun _ h => h.uni

theorem down (hu : Under q n) (hne : q ≠ n) (H : RimOK p ω h m T q) : RimK p ω (Old p ω h m n (Early p ω h m n i)) T n :=
  down_rimK A.spot hu hne H A.get A.noncentral A.old (A.adr ▸ .refl)

/-- The slots of the window are on the boundary of a state of `n`. -/
theorem win_mem (M : ℕ) : ∀ᶠ j in atTop, ∃ c z, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧
    mosaicState (p.finite j ω) n (stp p ω h m n (.beforeJump i) j) = some z ∧
    z.Valid ∧ ∀ v ∈ Win p ω h m n i s M j, v ∈ z.disk.boundary ∧ v ∈ z.frame.sideList s := by
  filter_upwards [A.live] with j ⟨c, z, h1, h2, h3⟩
  have vz := valid_state h1 h2 h3
  refine ⟨c, z, h1, h2, h3, vz, fun v ⟨z', h4, k, h5, h6, h7⟩ => ?_⟩
  cases h3.symm.trans h4
  exact ⟨(mem_boundary vz).2 (.inr (.inr ⟨s, k, h7⟩)), List.mem_of_getElem? h7⟩

theorem win_has (M : ℕ) : ∀ᶠ j in atTop, ∀ v ∈ Win p ω h m n i s M j, P1343.Has (nameDarts (p.finite j ω) n) v := by
  filter_upwards [A.win_mem M] with j ⟨c, z, h1, _, h2, _, h3⟩ v hv
  exact mem_name h1 h2 (h3 v hv).1

/-- **Labels above the caller.** -/
theorem uni_above {t : MosaicTime} {s' : ℕ} (H : Anch p ω h m T q t) (hu : Under (P873.child q s') n)
    (hT : ∀ᶠ j in atTop, ∀ v ∈ Lb (T j), ∃ z, mosaicState (p.finite j ω) q (stp p ω h m q t j) = some z ∧ v ∈ z.disk.boundary) :
    ∀ᶠ j in atTop, Uni (Win p ω h m n i s M j) (Lb (T j)) := by
  have E := A.spot.env
  have ho : Occurs (mosaicRequests h) (P873.child q s') := A.occ.up hu
  obtain ⟨u, h1, h2⟩ := P1648.cut_lab (typ_of E.set) H.cut
  have low : (∀ᶠ j in atTop, stp p ω h m q t j < birthStep (p.finite j ω) q s') ∨ (∀ᶠ j in atTop, stp p ω h m q t j = birthStep (p.finite j ω) q s') →
      ∀ᶠ j in atTop, Uni (Win p ω h m n i s M j) (Lb (T j)) := fun k =>
    A.uni_rim (above_rimK A.spot H A.get A.noncentral A.old hu (A.adr ▸ .refl) k)
  rcases order (typ_of E.set) (named_parent ho) h1 (w := .birth s') ho with k | k | k
  · exact low (.inl (by filter_upwards [k, h2] with j a b; exact lt_of_eq_of_lt b.symm a))
  · exact low (.inr (by filter_upwards [k, h2] with j a b; exact b.symm.trans a))
  · filter_upwards [k, h2, hT, A.win_has M, A.here] with j a b h3 h4 ⟨d, h5⟩
    refine .inl fun v hv hl => ?_
    obtain ⟨z, h6, h7⟩ := h3 v hl
    obtain ⟨e, c, h8, _, h9, h10⟩ := below_birth hu h5
    have h11 : P1343.Has (St (p.finite j ω) q (stp p ω h m q t j)) v := by
      obtain ⟨b, hb, h⟩ := slot_of h7
      exact ⟨b, ⟨z, h6, hb⟩, h⟩
    exact ((h4 v hv).mono (h9.trans h10)).clash h11 (at_st h8 (lt_of_lt_of_eq a b))

/-- **Labels of a disjoint caller.** -/
theorem uni_apart {l : ℕ → List ℕ} (hd : ∀ᶠ j in atTop, Disjoint (nameDarts (p.finite j ω) n) (nameDarts (p.finite j ω) q))
    (hl : ∀ᶠ j in atTop, ∀ v ∈ l j, P1343.Has (nameDarts (p.finite j ω) q) v) : ∀ᶠ j in atTop, Uni (Win p ω h m n i s M j) (l j) := by
  filter_upwards [hd, hl, A.win_has M] with j h1 h2 h3
  exact .inl fun v hv h => (h3 v hv).clash (h2 v h) h1

/-- The place of a named caller. -/
theorem place (hq : Named (mosaicRequests h) q) : q = n ∨ (∃ s', Under (P873.child q s') n) ∨ (∃ s', Under (P873.child n s') q) ∨
    ∀ᶠ j in atTop, Disjoint (nameDarts (p.finite j ω) n) (nameDarts (p.finite j ω) q) := by
  have E := A.spot.env
  by_cases h1 : q = n
  · exact .inl h1
  by_cases h2 : ∃ s', Under (P873.child q s') n
  · exact .inr (.inl h2)
  by_cases h3 : ∃ s', Under (P873.child n s') q
  · exact .inr (.inr (.inl h3))
  refine .inr (.inr (.inr ?_))
  filter_upwards [sit_ev (typ_of E.set), E.adm] with j S hj
  rcases nest S (births_of S (P865.unique_of hj)) hq A.named with h | h | h | h
  exacts [(h1 h).elim, (h2 h).elim, (h3 h).elim, h.symm]

end Jmp
end CriticalFK.P1687
