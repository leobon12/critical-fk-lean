import CriticalFK.P1821Lows
import CriticalFK.P965Assembly
import CriticalFK.P1647
import CriticalFK.P1648
import CriticalFK.P1649
import CriticalFK.P1514
import CriticalFK.P551Stability

/-! P1821: at one sample and one choice of marks with the properties `Core`, admissibility for infinitely many sizes gives
admissibility and one fixed chart code from some size on. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1821
open I01 S08 P965 P1645 P1644

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {h : ℕ}

/-- What is used of one sample and one choice of marks. -/
structure Core (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) : Prop where
  set : Set3 p ω m
  slice : SliceBalance p ω
  keyed : ∀ A, P964.Keyed (P964.limT (p.limit ω) A)
  far : ∀ A, P1649.Far (P964.limT (p.limit ω) A)
  elim : ∀ (s : Bool) (b : List ℕ) (c : P1680.Lv) (C : List (ℕ × P1680.Lv)), (∀ q ∈ C, q.1 < b.length) →
    P1680.Elim h m (pathAt (p.limit ω) (S48.sideAddress s b)) ((p.limit ω).sources (Encodable.encode (S48.sideAddress s b)))
      ((p.limit ω).perimeter (S48.sideAddress s b)) (P1680.val h m (P1680.pathOf (p.limit ω) s b) (P1680.srcOf (p.limit ω) s b) C) c
  free : ∀ (w : P1681.Word) (l : List (ℤ × ℕ × MosaicTime)) (E : ℤ) (i : ℕ) (lo hi : ℚ) (k : ℕ) (η : ℚ),
    (∀ a ∈ w, a.2.Avoids k) → (∀ a ∈ l, P1681.Avoids k a.2.2) → E ≠ 0 → lo < hi → 0 < η → ¬ P1681.Rel p h (ω, m) w l E i lo hi k η

theorem Core.admissible (C : Core p ω h m) (hA : ∃ᶠ j in atTop, finiteMosaicAdmissible (p.finite j ω) (p.scale j) h m) :
    eventuallyAdmissible p ω h m := by
  have g := C.set.ready
  have hV : ∀ᶠ j in atTop, P542.PiecesValid p ω h m j := P1513.settle g h (hA.mono fun j hj => hj.2.1)
  exact P1514.admissible_ev ⟨g.base, g.conv.good, g.quiet, hV⟩ hA

theorem Core.tame_false (C : Core p ω h m) (hA : eventuallyAdmissible p ω h m) (n : S12.Address) (y : ℕ → ℤ)
    (hy : Seen false (fun j => p.finite j ω) p.scale h m n y) : Tame p.scale y := by
  have S : P1680.Site p ω h m := ⟨C.set.ready, hA, C.keyed, fun n a v hv hf => lows_at C.set hA hv hf,
    fun n a v hv hf s t u ht hu => same_at C.set hA hv hf s t u ht hu, C.elim⟩
  rcases here_or S.ready n with hn | hn
  · obtain ⟨a, v, -, hf⟩ := P1374.follow S.ready.base n hn
    rw [← P661.sideAddress_sideOf a] at hf
    exact P1680.tame_of S _ _ _ rfl n y hf hy
  · exact .inl (P1680.none_fixed hn rfl hy)

theorem Core.tame (C : Core p ω h m) (hA : eventuallyAdmissible p ω h m) (n : S12.Address) (y : ℕ → ℤ)
    (hy : Seen true (fun j => p.finite j ω) p.scale h m n y) : Tame p.scale y := by
  have S : P1681.Site p ω h m := ⟨C.set.ready, C.slice, hA, C.tame_false hA, C.free⟩
  obtain ⟨w, l, q1, q2, q3, q4⟩ := P1681.split S.ready hy
  rcases S.all q1 q2 l.length l le_rfl q3 with ⟨d, h5⟩ | ⟨c, hc, h5⟩
  · exact .inl ⟨d, by filter_upwards [q4, h5] with j r1 r2; rw [r1, r2]⟩
  · exact .inr ⟨c, hc, h5.congr' (q4.mono fun j hj => by simp only [hj])⟩

/-- **The chart code settles.** -/
theorem Core.code (C : Core p ω h m) (hA : eventuallyAdmissible p ω h m) (groups : List (List ℕ)) :
    ∃ c, ∀ᶠ j in atTop, finiteChartCode (p.finite j ω) (p.scale j) h m groups = c := by
  have L : P1649.Late p ω m h := ⟨C.set, C.keyed, C.far, hA.mono fun j hj => hj.2.1⟩
  have hS : Setting p ω h m := ⟨C.set.ready, L.legal, C.tame hA⟩
  have E : P1647.Env p ω h m := ⟨hS, hA, tops_at C.set hA⟩
  have F : P1649.Env p ω m h := ⟨L, E, hA, fun _ _ _ _ h h' => P1649.mark_seen_sharp hS h h'⟩
  have hT : ∀ i k i' k', Fixed fun j => transportRead (p.finite j ω) (p.scale j) h m (i, true, k) (i', false, k') := by
    intro i k i' k'
    cases hr : (mosaicRequests h)[i]? with
    | none => exact ⟨(false, []), .of_forall fun j => quiet_read (quiet_port fun r h => by cases hr.symm.trans h)⟩
    | some r =>
      by_cases hc : r.isChunk = true
      · exact P1648.slice_fixed E hr hc k i' k'
      by_cases hs : r.isSweep = true
      · cases r with
        | sweep n t u => exact P1647.all_settled E hr k i' k'
        | _ => cases hs
      exact ⟨(false, []), .of_forall fun j => quiet_read (quiet_port fun r' h => by
        cases hr.symm.trans h; exact ⟨by simpa using hs, by simpa using hc⟩)⟩
  obtain ⟨b, hb⟩ := boundary_fixed hT F.places groups
  obtain ⟨k, hk⟩ := P964.chart_stable C.set.ready.base C.set.ready.conv C.keyed hA
  obtain ⟨j₀, h1, h2⟩ := (hb.and hk).exists
  exact ⟨_, by filter_upwards [hb, hk] with j r1 r2 using P551.code_eq_of_parts (r2.trans h2.symm) (r1.trans h1.symm)⟩

end CriticalFK.P1821
#print axioms CriticalFK.P1821.Core.code
