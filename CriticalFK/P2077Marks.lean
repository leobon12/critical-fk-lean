import CriticalFK.P227Big

/-! P2077: `P227.exists_markers`, the marker list of `P227Big` and its finite classes, for the callers of a set G in place of all present callers. The source points
come in through a finite set and not through `P227.Cpl`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P2077
open S11 P227

section markers
variable {M : Set Sph} {d : DepthReader} {w : ComparisonSample} {s n s' n' : ℕ}
variable {K₂ : Set ℂ} {U V : Window} {δ : ℝ} {m : ℕ} {A : Balls K₂ U δ m} {O : Fin m → Window}

/-- One finite list of markers (the proof of `P227.exists_markers`). -/
theorem exists_markers {G : ℕ → ℕ → Prop} (hB : Base d w.1 U A O) (hs : ∀ s n, G s n → Slot d w s n) (hV : points V ⊆ K₂) (bd : List (Set Sph × Set Sph))
    (hbd : ∀ b ∈ bd, IsClosed b.1 ∧ IsOpen b.2 ∧ b.1 ⊆ b.2 ∧ closure b.2 ⊆ onSphere V) :
    ∃ L : List DirectedPortion, (∀ a ∈ L, a.Simple ∧ a.trace ⊆ onSphere V) ∧
      (∀ s n, G s n → SlotOK {z | ∃ a ∈ L, z = markerPoint a} d w s n) ∧
      (∀ s n, G s n → ∀ a ∈ L, ∀ j, a.finish ∈ ((slotFan ∅ d w s n).P (targetPoint w s n j)).trace → a.finish ∈ callerRegion w s n) ∧
      ∀ s n, G s n → A.Big (slotCaller d w.1 s n) → Clean d w L s n ∧
        ∀ b ∈ bd, ∀ y ∈ (slotFan {z | ∃ a ∈ L, z = markerPoint a} d w s n).Y, Cross L b.1 b.2 ((slotFan {z | ∃ a ∈ L, z = markerPoint a} d w s n).P y) := by
  let Pics : Set (Pic m) := {r | ∃ x : ℕ × ℕ, G x.1 x.2 ∧ A.Big (slotCaller d w.1 x.1 x.2) ∧ r = A.pic O (slotCaller d w.1 x.1 x.2)}
  have hfin : Pics.Finite := hB.finite.subset fun r ⟨x, h1, _, h3⟩ => ⟨x.1, _, (hs _ _ h1).pres.1, h3⟩
  have hrep : ∀ r ∈ Pics, ∃ x : ℕ × ℕ, G x.1 x.2 ∧ A.Big (slotCaller d w.1 x.1 x.2) ∧ r = A.pic O (slotCaller d w.1 x.1 x.2) := fun r h => h
  choose! rp h1 h2 h3 using hrep
  have same : ∀ s n, G s n → A.Big (slotCaller d w.1 s n) → ∃ r ∈ Pics, SamePic A O d w (rp r).1 (rp r).2 s n := fun s n hp hb =>
    have hr : A.pic O (slotCaller d w.1 s n) ∈ Pics := ⟨(s, n), hp, hb, rfl⟩
    ⟨_, hr, hs _ _ (h1 _ hr), hs _ _ hp, h2 _ hr, hb, (h3 _ hr).symm⟩
  -- buffers in between
  have hbuf : ∀ b ∈ bd, ∃ c : Set Sph × Set Sph, IsClosed c.1 ∧ IsOpen c.2 ∧ c.1 ⊆ c.2 ∧ b.1 ⊆ interior c.1 ∧ closure c.2 ⊆ b.2 := fun b hb => by
    obtain ⟨k1, k2, k3, -⟩ := hbd b hb
    obtain ⟨N₁, a1, a2, a3⟩ := normal_exists_closure_subset k1 k2 k3
    obtain ⟨A₁, b1, b2, b3⟩ := normal_exists_closure_subset k1 a1 a2
    exact ⟨(closure A₁, N₁), isClosed_closure, a1, b3, b2.trans (interior_maximal subset_closure b1), a3⟩
  choose! bf c1 c2 c3 c4 c5 using hbuf
  have hL : ∀ r ∈ Pics, ∀ b ∈ bd, ∃ L : List DirectedPortion, (∀ a ∈ L, a.Simple ∧ a.trace ⊆ closure (bf b).2) ∧
      ∀ (F : SphereMap) (x : Sph) (p : ℕ → Curve), CallerMap F → GeometricFan dWin x p →
        Agree (w.1.quantum (rp r).1 (rp r).2).sphereMap F (fan0 (w.2 (rp r).1 (rp r).2) (field0 d w.1 (rp r).1 (rp r).2)) p (onSphere V) →
          ∀ i, Cross L (bf b).1 (bf b).2 ((p i).map F) := fun r hr b hb => by
    have H := hs _ _ (h1 r hr)
    exact cross_tests (callerMap H.all.ok.valid) H.all.ok.disc.all.geo (P223.open_on V) (c1 b hb) (c2 b hb) (c3 b hb)
      ((c5 b hb).trans (subset_closure.trans (hbd b hb).2.2.2))
  choose! Lr d1 d2 using hL
  let L₀ : List DirectedPortion := hfin.toFinset.toList.flatMap fun r => bd.flatMap fun b => Lr r b
  have hL₀ : ∀ {a}, a ∈ L₀ ↔ ∃ r ∈ Pics, ∃ b ∈ bd, a ∈ Lr r b := by
    intro a; simp only [L₀, List.mem_flatMap, Finset.mem_toList, Finite.mem_toFinset]
  let N : ℕ → Set Sph := fun k =>
    let x := Nat.unpair k; let y := Nat.unpair x.1
    if G y.1 y.2 then ((slotFan ∅ d w y.1 y.2).P (targetPoint w y.1 y.2 x.2)).trace ∩ frontier (slotFan ∅ d w y.1 y.2).R else ∅
  have hN : ∀ k, Thin (N k) := fun k => by
    show Thin (if _ then _ else _)
    split_ifs with hp
    · have H := (hs _ _ hp).all.ok
      exact thin_contacts (slot_ok H) (slot_test H _)
    · exact thin_empty
  have hNj : ∀ s n j, G s n → N (Nat.pair (Nat.pair s n) j) = ((slotFan ∅ d w s n).P (targetPoint w s n j)).trace ∩ frontier (slotFan ∅ d w s n).R := fun s n j hp => by
    simp only [N, Nat.unpair_pair]; exact ite_eq_left hp
  let E : Pic m → Set Sph := fun r => if r ∈ Pics then (slotFan ∅ d w (rp r).1 (rp r).2).lay ∩ onSphere V else ∅
  have hE : ∀ r, IsLocallyClosed (E r) := fun r => by
    show IsLocallyClosed (if _ then _ else _)
    split_ifs with hr
    · exact locally_closed_lay (hs _ _ (h1 r hr)).all V
    · exact isClosed_empty.isLocallyClosed
  have hsh : ∀ a ∈ L₀, ∃ a' : DirectedPortion, (∃ x y, 0 ≤ x ∧ x < y ∧ y ≤ 1 ∧ a' = a.part x y) ∧ a'.Simple ∧ a'.trace ⊆ onSphere V ∧
      (∀ r ∈ Pics, a'.trace ⊆ E r ∨ Disjoint a'.trace (E r)) ∧ ∀ k, markerPoint a' ∉ N k ∧ a'.finish ∉ N k := fun a ha => by
    obtain ⟨r, hr, b, hb, hab⟩ := hL₀.1 ha
    obtain ⟨k1, k2⟩ := d1 r hr b hb a hab
    obtain ⟨x, y, l1, l2, l3, l4, l5⟩ := shrink hfin.toFinset hE hN k1
    refine ⟨a.part x y, ⟨x, y, l1, l2, l3, rfl⟩, simple_part' k1 l1 l2 l3, ?_, fun r hr => l4 r (hfin.mem_toFinset.2 hr), l5⟩
    rw [N15_1.trace_part a l1 l2.le l3]
    exact (image_mono (Icc_subset_Icc l1 l3)).trans (k2.trans ((c5 b hb).trans (subset_closure.trans (hbd b hb).2.2.2)))
  choose! sh e1 e2 e3 e4 e5 using hsh
  let L := L₀.map sh
  have hLm : ∀ a ∈ L, ∃ a₀ ∈ L₀, sh a₀ = a := fun a ha => List.mem_map.1 ha
  have hav : ∀ s n, G s n → SlotOK {z | ∃ a ∈ L, z = markerPoint a} d w s n := fun s n hp => by
    have H := (hs _ _ hp).all.ok
    refine H.avoid ?_ ?_
    · refine (L.toFinset.finite_toSet.image markerPoint).subset ?_
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨a, by simpa using ha, rfl⟩
    · rintro j ⟨a, ha, e⟩
      obtain ⟨a₀, h0, rfl⟩ := hLm a ha
      refine (e5 a₀ h0 (Nat.pair (Nat.pair s n) j)).1 ?_
      rw [hNj s n j hp, ← e]
      have hy := slot_test H j
      refine ⟨?_, ((slot_ok H).target _ hy).1⟩
      exact ⟨1, ⟨zero_le_one, le_rfl⟩, (slot_ok H).finish _ hy⟩
  refine ⟨L, fun a ha => ?_, hav, fun s n hp a ha j hf => ?_, fun s n hp hb => ?_⟩
  · obtain ⟨a₀, h0, rfl⟩ := hLm a ha
    exact ⟨e2 a₀ h0, e3 a₀ h0⟩
  · obtain ⟨a₀, h0, rfl⟩ := hLm a ha
    have H := (hs _ _ hp).all.ok
    have h7 := (slot_ok H).inside _ (slot_test H j) _ hf
    rw [← slot_region (M := ∅) (d := d)]
    refine h7.resolve_right fun hh => (e5 a₀ h0 (Nat.pair (Nat.pair s n) j)).2 ?_
    rw [hNj s n j hp]; exact ⟨hf, hh⟩
  have H := hav s n hp
  obtain ⟨r, hr, S⟩ := same s n hp hb
  refine ⟨⟨fun a ha => ?_⟩, fun b hbb => ?_⟩
  · obtain ⟨a₀, h0, rfl⟩ := hLm a ha
    refine ⟨e2 a₀ h0, clean_of (slot_ok H) (tests_sub H) (slot_follow H) (e2 a₀ h0) ?_ ?_ fun hh => hh.2 ⟨_, ha, rfl⟩⟩
    · have hEr : E r = (slotFan ∅ d w s n).lay ∩ onSphere V := by
        show (if _ then _ else _) = _
        rw [ite_eq_left hr]; exact S.lay hB hV
      have := e4 a₀ h0 r hr
      rw [hEr] at this
      rcases this with h | h
      · exact Or.inl (h.trans inter_subset_left)
      · exact Or.inr (Set.disjoint_left.2 fun z hz hh => Set.disjoint_left.1 h hz (mem_inter hh (e3 a₀ h0 hz)))
    · rintro _ ⟨j, rfl⟩ hh
      refine (e5 a₀ h0 (Nat.pair (Nat.pair s n) j)).1 ?_
      rw [hNj s n j hp]
      exact hh
  · refine cross_all (slot_ok H) (tests_sub H) (slot_follow H) (c4 b hbb) (c5 b hbb) (c3 b hbb) ?_
    rintro _ ⟨j, rfl⟩
    rw [test_path H j]
    have := d2 r hr b hbb (w.1.quantum s n).sphereMap _ (fan0 (w.2 s n) (field0 d w.1 s n)) (callerMap H.valid) H.disc.all.geo (S.agree hB hV) j
    refine this.shorten ?_ fun a ha => ?_
    · rw [← test_path H j]; exact (slot_ok H).simple _ (slot_test H j)
    · have h0 : a ∈ L₀ := hL₀.2 ⟨r, hr, b, hbb, ha⟩
      obtain ⟨x, y, l1, l2, l3, l4⟩ := e1 a h0
      exact ⟨x, y, l1, l2, l3, l4 ▸ List.mem_map.2 ⟨a, h0, rfl⟩⟩

end markers

end CriticalFK.P2077
#print axioms CriticalFK.P2077.exists_markers
