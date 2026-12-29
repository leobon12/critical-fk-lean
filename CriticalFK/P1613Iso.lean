import CriticalFK.P1158Lift
import CriticalFK.P1158Tree
import CriticalFK.P1742Corner
import CriticalFK.P84Fiber
import CriticalFK.P505

/-! P1613: isomorphisms of the Tutte darts of two samples: they carry located disks, and samples with
isomorphic maps (start to start) have one cut code; one cut code gives such an isomorphism. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1613
open I01 S03 S08 P490 P659 P1158 P84

/-- An isomorphism of the Tutte darts of two decorated maps. -/
abbrev TIso {n m : ℕ+} (M : ST1.Decorated n) (N : ST1.Decorated m) (f : TutteSide M ≃ TutteSide N) : Prop :=
  Iso (tutteFlip M) (tutteNext M) (linkSide M) (tutteFlip N) (tutteNext N) (linkSide N) f

section maps
variable {n m : ℕ+} {M : ST1.Decorated n} {N : ST1.Decorated m} {f : TutteSide M ≃ TutteSide N}

theorem iso_color (hc : Conn (tutteFlip M) (tutteNext M)) (h : TIso M N f) {a : TutteSide M}
    (ha : P70.sideColor N (f a) = P70.sideColor M a) (b : TutteSide M) :
    P70.sideColor N (f b) = P70.sideColor M b :=
  congrFun (col_unique hc ((side_col N).pull h) (side_col M) ha) b

theorem iso_origin (h : TIso M N f) {a b : TutteSide M} (hab : sideOrigin M a = sideOrigin M b) :
    sideOrigin N (f a) = sideOrigin N (f b) :=
  P1742.orbit M (fun a => sideOrigin N (f a)) (fun a => by
    rw [h.face, h.flip]; exact origin_turn N (f a)) hab

/-- The disk carried over by an isomorphism. -/
def carry (f : TutteSide M ≃ TutteSide N) (D : EmbeddedDisk M) (t : ST1.Flag m) : EmbeddedDisk N :=
  ⟨D.filling, fun b => f (D.dart b), t, D.blue⟩

theorem carry_located (h : TIso M N f) (hc : ∀ b, P70.sideColor N (f b) = P70.sideColor M b)
    {D : EmbeddedDisk M} (hD : Located D) (t : ST1.Flag m) : Located (carry f D t) := by
  refine ⟨⟨fun a => ?_, fun a => ?_, fun a => iso_origin h (hD.vertex a), fun a => ?_, fun a ha => ?_⟩,
    fun a ha => ?_⟩
  · exact (congrArg f (hD.flip a)).trans (h.flip _)
  · exact (hD.cross a).trans (h.cross _)
  · exact (hc _).trans ((hD.color a).trans (hc _).symm)
  · exact (hc _).trans (hD.rim a ha)
  · exact (congrArg f (hD.next a ha)).trans (h.face _)

end maps

/-- Any cut at the start is the cut code. -/
theorem readCode_eq {x : PalmSample} (hx : x.2.2.2 = false) {k l : ℕ} {w : RingWord k l} {D : Disk k}
    {E : Disk l} (h : CutAt x.2.1.1.1 x.2.2 w D E) : readCode x = ⟨(k,l),w,D,E⟩ := by
  obtain ⟨q, hq⟩ := P85.selected_exists P505.ring_law (m := markedLoop x) hx rfl rfl
  rw [readCode_of_selected hq]
  have h' := ((ringCut_iff P70.U3_tutte_of (markedLoop x) q.1 q.2.1 q.2.2).1 (P85.selected_spec hq)).2.2
  have key : ∀ {k' l' : ℕ} {w' : RingWord k' l'} {D' : Disk k'} {E' : Disk l'},
      CutAt x.2.1.1.1 x.2.2 w' D' E' → (⟨(k',l'),w',D',E'⟩ : P191.CutCode) = ⟨(k,l),w,D,E⟩ := by
    intro k' l' w' D' E' h'
    obtain ⟨rfl, rfl⟩ := cut_types h' h
    obtain ⟨rfl, rfl, rfl⟩ := cut_unique h' h
    rfl
  exact key h'

/-- Isomorphic samples have one cut code. -/
theorem code_of_iso {x y : PalmSample} (hx : x.2.2.2 = false) (hy : y.2.2.2 = false) {f : Sd x ≃ Sd y}
    (h : TIso (ST1.representative x.2.1.1.1) (ST1.representative y.2.1.1.1) f)
    (h0 : f (.inl x.2.2) = .inl y.2.2) : readCode x = readCode y := by
  obtain ⟨e, he, -⟩ := chosen_cut P505.ring_law x hx
  obtain ⟨-, -, -, -, h1, h2, h3, i, hi, h4⟩ := he
  have hc : CutAt y.2.1.1.1 y.2.2 (readCode x).2.1 (readCode x).2.2.1 (readCode x).2.2.2 := by
    refine ⟨f.symm.trans e, h.symm.trans ⟨h1, h2, h3⟩, i, hi, ?_⟩
    change e (f.symm _) = _
    rw [← h0, Equiv.symm_apply_apply, h4]
  exact (readCode_eq hy hc).symm

theorem conn (x : PalmSample) : Conn (tutteFlip (ST1.representative x.2.1.1.1))
    (tutteNext (ST1.representative x.2.1.1.1)) := (side_facts P70.U3_tutte_of x.2.1.1.1).conn

/-- One cut code: an isomorphism, start to start. -/
theorem iso_of_code {x y : PalmSample} (hx : x.2.2.2 = false) (hy : y.2.2.2 = false)
    (h : readCode x = readCode y) : ∃ f : Sd x ≃ Sd y,
      TIso (ST1.representative x.2.1.1.1) (ST1.representative y.2.1.1.1) f ∧ f (.inl x.2.2) = .inl y.2.2 := by
  obtain ⟨e, he, -⟩ := chosen_cut P505.ring_law x hx
  obtain ⟨e', he', -⟩ := chosen_cut P505.ring_law y hy
  obtain ⟨-, -, -, -, h1, h2, h3, i, hi, h4⟩ := he
  obtain ⟨-, -, -, -, h1', h2', h3', i', hi', h4'⟩ := he'
  generalize readCode x = c at *
  generalize readCode y = c' at *
  subst h
  obtain rfl : i = i' := Fin.ext (hi.trans hi'.symm)
  have g : Iso _ _ (linkSide (ST1.representative x.2.1.1.1)) (ringFlip c.2.2.1 c.2.2.2)
    (ringNext c.2.1 c.2.2.1 c.2.2.2) (ringCrossed c.2.2.1 c.2.2.2) e := ⟨h1, h2, h3⟩
  have g' : Iso _ _ (linkSide (ST1.representative y.2.1.1.1)) (ringFlip c.2.2.1 c.2.2.2)
    (ringNext c.2.1 c.2.2.1 c.2.2.2) (ringCrossed c.2.2.1 c.2.2.2) e' := ⟨h1', h2', h3'⟩
  refine ⟨e.trans e'.symm, g.trans g'.symm, ?_⟩
  change e'.symm (e _) = _
  rw [h4, ← h4', Equiv.symm_apply_apply]

theorem start_color {x : PalmSample} (hx : x.2.2.2 = false) :
    P70.sideColor (ST1.representative x.2.1.1.1) (.inl x.2.2) = true := by
  simp [P70.sideColor, hx]

/-- The start lies outside of every disk of the fan. -/
theorem start_out {x : PalmSample} (hx : x.2.2.2 = false) {l : S12.Address} {d}
    (hd : finiteCaller x l = some d) : (.inl x.2.2 : Sd x) ∉ rg d.disk := by
  obtain ⟨e, ⟨-, -, -, -, -, -, -, i, -, h0⟩, he⟩ := chosen_cut P505.ring_law x hx
  have key : ∀ s a, finiteCaller x (S48.sideAddress s a) = some d → (.inl x.2.2 : Sd x) ∉ rg d.disk := by
    intro s a h h1
    obtain ⟨b, hb⟩ := P913.descend_subset (x := x.2.1) a ((finiteCaller_cut he s a).symm.trans h) h1
    have h2 : e.symm (S48.sideDart (readCode x) s b) = .inl x.2.2 := hb
    rw [Equiv.symm_apply_eq, h0] at h2
    cases s <;> cases h2
  rcases l with _ | ⟨_ | i, a⟩
  · exact key false [] hd
  · exact key true a hd
  · exact key false (i :: a) hd

end CriticalFK.P1613
