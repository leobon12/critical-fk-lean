import CriticalFK.P2000Repair
import CriticalFK.P2000Answer
import CriticalFK.P2000Match
import CriticalFK.P2000Tree
import CriticalFK.P1490Chart
import CriticalFK.P1340Root

/-! P2000: the answers in the capped map of a disk are the answers in the whole map (`Gap2_of`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2000
open I01 S03 S08 S48 P490 P656 P659 P1948

theorem geometry_located {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M} (h : P506.DiskGeometry D) : Located D :=
  ⟨P1284.geometry_placed h,fun a ha => h.next a ((P1284.not_slot_iff a).1 ha)⟩

theorem located_geometry {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M} (h : Located D) (hi : Function.Injective D.dart) :
    P506.DiskGeometry D := by
  refine ⟨hi,h.flip,fun a ha => h.next a ((P1284.not_slot_iff a).2 ha),h.cross,h.vertex,fun i a ha => ?_⟩
  have hs : Slot D.filling.2 a := ⟨i,ha⟩
  cases he : D.dart a with
  | inl t => exact absurd ((h.cross a).2 ⟨t,he⟩) hs.uncrossed
  | inr q =>
    refine ⟨q,rfl,?_⟩
    have hh := h.rim a hs
    rw [he] at hh
    change (!(triangleFlag M q).2) = D.blue at hh
    rw [← hh,Bool.not_not]

/-- The two disks of the cut are faithful. -/
theorem cut_faithful {n : ℕ+} (m : MarkedLoop n) (red : Bool) {q} (hq : embeddedCut m = some q) : Faithful (P579.cutSide red q) :=
  fun _ f hf a _ h => P1490.cut_corner m red hq (f a) f hf h

/-- Every caller of the fan is fit. -/
theorem caller_fit (X : PalmSample) (hb : X.2.2.2 = false) (a : S12.Address) {d} (h : finiteCaller X a = some d) : Fit X.2.1 d := by
  unfold finiteCaller at h
  obtain ⟨q,hq,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨g1,g2⟩ := P1253.embeddedCut_geometry (markedLoop X) hb hq
  have f1 : Fit X.2.1 (freshCaller X.2.1 q.1 true) := ⟨fresh_valid _ g1.injective _,geometry_located g1,cut_faithful (markedLoop X) false hq⟩
  have f2 : Fit X.2.1 (freshCaller X.2.1 q.2 true) := ⟨fresh_valid _ g2.injective _,geometry_located g2,cut_faithful (markedLoop X) true hq⟩
  rcases a with _ | ⟨_ | i,a⟩
  · cases Option.some.inj h; exact f1
  · exact fit_descend a f2 h
  · exact fit_descend (i :: a) f1 h

/-- `P1340.capped_marked` with the relation written out. -/
theorem capped {k : ℕ} (x : FiniteSample k) {D : EmbeddedDisk (ST1.representative x.1.1)}
    (hD : Located D) (hi : Function.Injective D.dart) {J : JoinedDisk D.filling.1 D.filling.2} (hJ : joinedDisk D.filling.2 = some J) :
    ∃ S : Across x (J.sample,localizedDiskSeeds x D J), Marked S (!D.blue) ∧ DiskRel S.rel D J.interior ∧
      S.rel = fun s t => ∃ a, D.dart a = s ∧ J.interior.dart a = t := by
  have hJ' := P1118.joined_exact hJ
  have hfit : P1118.Fit D := ⟨P1118.located_exact hD,hi⟩
  obtain ⟨φ,hφ⟩ := hfit.names (J := J)
  let A : SideData D := ⟨J,hJ',hD,hi,φ,hφ,
    P1118.exact_loopMatch (D := J.interior) (E := D) rfl
      (P1118.located_exact (cap_located hJ')) hfit.exact (P1118.joined_injective J) hi⟩
  have hu : ∀ q v, localKeys A.loopsMap A.births q = some v → localizedDiskSeeds x D J q = x.2 v := by
    intro q v h
    rcases localKeys_cases h with ⟨i,j,rfl,rfl,hl⟩ | ⟨c,a,b,j,hc,rfl,rfl,hb⟩
    · have hl : translatedLoop D J i = some j := hl
      obtain ⟨a,t,u,ha,rfl,-,-⟩ := translatedLoop_some hl
      exact P563.localizedDiskSeeds_physical x D J _ _ (P1291.cap_off hJ ha) hl
    · have hb : translatedBirth D J a = some b := P1340.birth_get hφ hb
      rcases hc with rfl | rfl <;> simp [localizedDiskSeeds,hb]
  exact ⟨A.across _ hu,A.marked _ hu,⟨rfl,fun a => ⟨a,rfl,rfl⟩⟩,rfl⟩

/-- **The answers in the capped map are the answers in the whole map.** -/
theorem Gap2_of : Gap2 := by
  intro X a d J hb ha hd hp hJ T
  have fd := caller_fit X hb a ha
  have hE : J.Exact := P1118.joined_exact hJ
  have gJ : P506.DiskGeometry J.interior := P1742.geo (red := false) hE
  have fJ : Faithful J.interior := fun β f hf a c h => P1742.corner_eq_of (red := false) hE f hf h
  have gd : P506.DiskGeometry d.disk := located_geometry fd.loc fd.valid.1
  obtain ⟨S,hM,hS,hR⟩ := capped X.2.1 fd.loc fd.valid.1 hJ
  obtain ⟨t,L⟩ := match_disks (y := (J.sample,localizedDiskSeeds X.2.1 d.disk J)) gd fd.faith hp J.interior J.interior.dart J.interior.anchor rfl gJ fJ
  rw [← hR] at L
  have hbl : J.interior.blue = ((!d.disk.blue) ^^ d.disk.blue) := by
    change true = _
    cases d.disk.blue <;> rfl
  have hrel := fresh_related hM hS hbl true
  rw [← hd] at hrel
  have P : Pal S (!d.disk.blue) t.φ d (freshCaller (J.sample,localizedDiskSeeds X.2.1 d.disk J) J.interior true) :=
    ⟨hrel,fd,⟨fresh_valid _ (P1118.joined_injective J) _,cap_located hE,fJ⟩,fun h => absurd h hp.ne'⟩
  exact Cast.reading_eq ⟨t,hbl,piece_sub fd,piece_match hM L P,member_match hM L P⟩ T

end CriticalFK.P2000
#print axioms CriticalFK.P2000.Gap2_of
