import CriticalFK.P659Caps

/-! P804: loop components of an injectively located disk are intrinsic. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P804
open I01 S03 S08 S48 ST1 P490 P656 P659 P84

def diskSeam {p : ℕ} (D : Disk p) (a : DiskDart D) : DiskDart D :=
  if diskCrossed D (diskNext D a) then diskNext D a
  else diskNext D (diskNext D a)

theorem located_seam {n : ℕ+} {M : Decorated n} {D : EmbeddedDisk M}
    (hD : Located D) {a : DiskDart D.filling.2} {t : Flag n}
    (ha : D.dart a = .inl t) :
    D.dart (diskSeam D.filling.2 a) = .inl (seam M t) := by
  have hc : diskCrossed D.filling.2 a := (hD.cross a).2 ⟨t,ha⟩
  have hn : ¬ Slot D.filling.2 a := fun hs => hs.uncrossed hc
  have hn' : ¬ Slot D.filling.2 (diskNext D.filling.2 a) :=
    fun hs => hn (slot_of_next hs)
  have h1 := hD.next a hn
  rw [ha] at h1
  rcases next_cases M t with ⟨ht,hs⟩ | ⟨ht,hs⟩
  · have hcross : diskCrossed D.filling.2 (diskNext D.filling.2 a) :=
      (hD.cross _).2 ⟨_,h1.trans ht⟩
    simpa only [diskSeam,ite_eq_left hcross] using h1.trans ht
  · have hcross : ¬ diskCrossed D.filling.2 (diskNext D.filling.2 a) := by
      intro hh
      obtain ⟨v,hv⟩ := (hD.cross _).1 hh
      rw [h1,ht] at hv
      cases hv
    rw [diskSeam,ite_eq_right hcross,hD.next _ hn',h1,ht,hs]

theorem component_invariant {n : ℕ+} (M : Decorated n) (Q : Flag n → Prop)
    (hl : ∀ t, Q t → Q (across M.1.val 1 t))
    (hs : ∀ t, Q t → Q (seam M t)) {t u : Flag n}
    (he : comp M t = comp M u) : Q t ↔ Q u := by
  have hl' : ∀ t, Q (across M.1.val 1 t) = Q t := fun t => propext
    ⟨fun h => by have hh := hl _ h; rwa [P70.across_involutive] at hh,hl t⟩
  have hs' : ∀ t, Q (seam M t) = Q t := fun t => propext
    ⟨fun h => by have hh := hs _ h; rwa [P70.seam_involutive] at hh,hs t⟩
  apply iff_of_eq
  apply P70.reachable_invariant (interfaceGraph M.1.val M.2) Q _
    (SimpleGraph.ConnectedComponent.exact he)
  intro a b hab
  rcases hab.2 with (h | h) | (h | h)
  · rw [← h,hl']
  · rw [← h]; exact (hs' a).symm
  · rw [← h,hl']
  · rw [← h]; exact hs' b

theorem located_whole {n : ℕ+} {M : Decorated n} {D : EmbeddedDisk M}
    (hD : Located D) {a : DiskDart D.filling.2} {t u : Flag n}
    (ha : D.dart a = .inl t) (he : physicalLoopKey M t = physicalLoopKey M u) :
    ∃ b, D.dart b = .inl u := by
  apply (component_invariant M (fun v => ∃ b, D.dart b = .inl v) ?_ ?_
    ((loopKey_iff M t u).1 he)).mp ⟨a,ha⟩
  · rintro v ⟨b,hb⟩
    exact ⟨diskFlip _ b,by rw [hD.flip,hb]; rfl⟩
  · rintro v ⟨b,hb⟩
    exact ⟨diskSeam _ b,located_seam hD hb⟩

theorem located_transfer {n m : ℕ+} {M : Decorated n} {N : Decorated m}
    {D : EmbeddedDisk M} {E : EmbeddedDisk N}
    (h : D.filling = E.filling) (hD : Located D) (hE : Located E)
    {a : DiskDart D.filling.2} {t u : Flag n} {v : Flag m}
    (ha : D.dart a = .inl t) (hb : E.dart (h ▸ a) = .inl v)
    (he : comp M t = comp M u) :
    ∃ b w, D.dart b = .inl u ∧ E.dart (h ▸ b) = .inl w ∧ comp N v = comp N w := by
  rcases D with ⟨F,f,s,c⟩; rcases E with ⟨G,g,s',c'⟩
  dsimp only at h
  subst G
  let Q : Flag n → Prop := fun u =>
    ∃ b w, f b = .inl u ∧ g b = .inl w ∧ comp N v = comp N w
  apply (component_invariant M Q ?_ ?_ he).mp ⟨a,v,ha,hb,rfl⟩
  · rintro u ⟨b,w,hf,hg,hw⟩
    refine ⟨diskFlip F.2 b,across N.1.val 1 w,?_,?_,?_⟩
    · exact (hD.flip b).trans (congrArg (tutteFlip M) hf)
    · exact (hE.flip b).trans (congrArg (tutteFlip N) hg)
    · exact hw.trans (P70.link_component N w).symm
  · rintro u ⟨b,w,hf,hg,hw⟩
    exact ⟨diskSeam F.2 b,seam N w,located_seam hD hf,located_seam hE hg,
      hw.trans (P70.seam_component N w).symm⟩

theorem located_loopMatch {n m : ℕ+} {M : Decorated n} {N : Decorated m}
    {D : EmbeddedDisk M} {E : EmbeddedDisk N}
    (h : D.filling = E.filling) (hD : Located D) (hE : Located E)
    (hiD : Function.Injective D.dart) (hiE : Function.Injective E.dart) :
    LoopMatch D E h := by
  rcases D with ⟨F,f,s,c⟩; rcases E with ⟨G,g,s',c'⟩
  dsimp only at h
  subst G
  intro a b t u v w ha hb hc hd
  rw [loopKey_iff,loopKey_iff]
  constructor
  · intro he
    obtain ⟨b',w',hb',hd',he'⟩ := located_transfer
      (D := ⟨F,f,s,c⟩) (E := ⟨F,g,s',c'⟩) rfl hD hE ha hc he
    obtain rfl := hiD (hb'.trans hb.symm)
    obtain rfl := Sum.inl.inj (hd'.symm.trans hd)
    exact he'
  · intro he
    obtain ⟨b',u',hb',hd',he'⟩ := located_transfer
      (D := ⟨F,g,s',c'⟩) (E := ⟨F,f,s,c⟩) rfl hE hD hc ha he
    obtain rfl := hiE (hb'.trans hd.symm)
    obtain rfl := Sum.inl.inj (hd'.symm.trans hb)
    exact he'

theorem located_cap {n : ℕ+} {M : Decorated n} {D : EmbeddedDisk M}
    (hD : Located D) (hiD : Function.Injective D.dart) (hp : 0 < D.filling.1) :
    ∃ A : SideData D, joinedDisk D.filling.2 = some A.cap := by
  obtain ⟨J,hJ,hE⟩ := joinedDisk_spec D.filling.2 (P481.CapSphere_of D.filling hp).1
  have hiJ : Function.Injective J.interior.dart :=
    J.darts.symm.injective.comp (Sum.inl_injective.comp Sum.inl_injective)
  obtain ⟨φ,hφ⟩ := occurrence_permutation J.interior.dart D.dart hiJ hiD
  exact ⟨⟨J,hE,hD,hiD,φ,hφ,
    located_loopMatch (D := J.interior) (E := D) rfl (cap_located hE) hD hiJ hiD⟩,hJ⟩

end CriticalFK.P804

#print axioms CriticalFK.P804.located_cap
#print axioms CriticalFK.P804.located_whole
