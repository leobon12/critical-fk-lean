import CriticalFK.P659Birth
import CriticalFK.P486Loops
import CriticalFK.P486Setup
import CriticalFK.I01DefsDiskQueries

/-! Physical loop coordinates agree under a change of the outside filling. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P659
open I01 S03 ST1 P486 P84 P84.RingData

theorem loopKey_iff {n : ℕ+} (M : Decorated n) (t u : Flag n) :
    physicalLoopKey M t = physicalLoopKey M u ↔ comp M t = comp M u := by
  refine ⟨fun he => ?_,fun h => physicalLoopKey_eq M t u h⟩
  have ht : {i : ℕ | ∃ a : Flag n, flagNumber a = i ∧ comp M a = comp M t}.Nonempty :=
    ⟨flagNumber t,t,rfl,rfl⟩
  have hu : {i : ℕ | ∃ a : Flag n, flagNumber a = i ∧ comp M a = comp M u}.Nonempty :=
    ⟨flagNumber u,u,rfl,rfl⟩
  obtain ⟨a,ha,hac⟩ := Nat.sInf_mem ht
  obtain ⟨b,hb,hbc⟩ := Nat.sInf_mem hu
  have hab : flagNumber a = flagNumber b := ha.trans (he.trans hb.symm)
  obtain rfl := P656.flagNumber_injective hab
  exact hac.symm.trans hbc

section
variable {n n' : ℕ+} {s s' : Bool} {M : Decorated n} {M' : Decorated n'}
  {p : ℕ} {D : Disk p} {R I R' I' : Type} {G : RingData R I} {G' : RingData R' I'}
  (C : CutOn s M D G) (C' : CutOn s' M' D G')

theorem cut_key_same (a b : KD D) :
    physicalLoopKey M (C.fl (.inl a)) = physicalLoopKey M (C.fl (.inl b)) ↔
      physicalLoopKey M' (C'.fl (.inl a)) = physicalLoopKey M' (C'.fl (.inl b)) := by
  rw [loopKey_iff,loopKey_iff]
  exact C.comp_same C' a b

theorem cut_key_not_ring (a : KD D) {t : Flag n} (ht : C.Ring t) :
    physicalLoopKey M (C.fl (.inl a)) ≠ physicalLoopKey M t := by
  intro he
  obtain ⟨b,hb,hb'⟩ := (C.comp_iff a t).mp ((loopKey_iff M _ _).mp he).symm
  rw [hb'] at ht
  exact C.inn_not ⟨b,rfl⟩ ht

theorem link_same {u : Flag n} {a : DiskDart D}
    (h : C.e (.inl u) = .inl (C.emb a)) :
    ∃ q : KD D, u = C.fl (.inl q) ∧
      C'.e (.inl (C'.fl (.inl q))) = .inl (C'.emb a) := by
  obtain ⟨h1,h2,h3⟩ := C.link_isFl h
  obtain ⟨u',hu'⟩ := (C'.cross a).2 ((C.cross a).1 ⟨u,h⟩)
  obtain ⟨h1',-, -⟩ := C'.link_isFl hu'
  refine ⟨(⟨bas D a,h3,h2⟩,cD D a),C.fl_eq h1,?_⟩
  rw [← C'.fl_eq (q := .inl (⟨bas D a,h3,h2⟩,cD D a)) h1']
  exact hu'

theorem cut_key_darts {a b : DiskDart D} {t u : Flag n} {t' u' : Flag n'}
    (ht : C.e (.inl t) = .inl (C.emb a)) (hu : C.e (.inl u) = .inl (C.emb b))
    (ht' : C'.e (.inl t') = .inl (C'.emb a)) (hu' : C'.e (.inl u') = .inl (C'.emb b)) :
    physicalLoopKey M t = physicalLoopKey M u ↔ physicalLoopKey M' t' = physicalLoopKey M' u' := by
  obtain ⟨q,rfl,hq⟩ := link_same C C' ht
  obtain ⟨r,rfl,hr⟩ := link_same C C' hu
  obtain rfl : t' = C'.fl (.inl q) := Sum.inl.inj (C'.e.injective (ht'.trans hq.symm))
  obtain rfl : u' = C'.fl (.inl r) := Sum.inl.inj (C'.e.injective (hu'.trans hr.symm))
  exact cut_key_same C C' q r

end

def castDart {F G : Σ p, Disk p} (h : F = G) (a : DiskDart F.2) : DiskDart G.2 := h ▸ a

/-- A single source tape is transported by the identity of its physical interface. -/
def LoopMatch {n n' : ℕ+} {M : Decorated n} {M' : Decorated n'}
    (D : EmbeddedDisk M) (E : EmbeddedDisk M') (h : D.filling = E.filling) : Prop :=
  ∀ a b t u t' u', D.dart a = .inl t → D.dart b = .inl u →
    E.dart (h ▸ a) = .inl t' → E.dart (h ▸ b) = .inl u' →
    (physicalLoopKey M t = physicalLoopKey M u ↔ physicalLoopKey M' t' = physicalLoopKey M' u')

theorem loopMatch_cut {n n' : ℕ+} {s s' : Bool} {M : Decorated n} {M' : Decorated n'}
    {p : ℕ} {D : Disk p} {R I R' I' : Type} {G : RingData R I} {G' : RingData R' I'}
    (C : CutOn s M D G) (C' : CutOn s' M' D G')
    (T : EmbeddedDisk M) (U : EmbeddedDisk M') (hT : T.filling = ⟨p,D⟩) (hU : U.filling = ⟨p,D⟩)
    (ht : ∀ a, C.e (T.dart a) = .inl (C.emb (castDart hT a)))
    (hu : ∀ a, C'.e (U.dart a) = .inl (C'.emb (castDart hU a))) :
    LoopMatch T U (hT.trans hU.symm) := by
  rcases T with ⟨T,f,t,b⟩
  rcases U with ⟨U,g,u,c⟩
  dsimp only at hT hU
  subst T U
  intro a d t v t' v' hat had hat' had'
  dsimp [castDart] at ht hu hat had hat' had'
  apply cut_key_darts C C' (a := a) (b := d)
  · simpa only [hat] using ht a
  · simpa only [had] using ht d
  · simpa only [hat'] using hu a
  · simpa only [had'] using hu d

theorem translatedLoop_eq {n : ℕ+} {M : Decorated n}
    (D : EmbeddedDisk M) (J : JoinedDisk D.filling.1 D.filling.2)
    (h : LoopMatch J.interior D rfl) {a : DiskDart D.filling.2} {t v}
    (ht : J.interior.dart a = .inl t) (hv : D.dart a = .inl v) :
    translatedLoop D J (physicalLoopKey (representative J.sample.1) t) = some (physicalLoopKey M v) := by
  have hex : ∃ a t' v', J.interior.dart a = .inl t' ∧
      physicalLoopKey (representative J.sample.1) t' = physicalLoopKey (representative J.sample.1) t ∧
      D.dart a = .inl v' := ⟨a,t,v,ht,rfl,hv⟩
  simp only [translatedLoop,dif_pos hex]
  congr 1
  exact (h hex.choose a _ _ _ _ hex.choose_spec.choose_spec.choose_spec.1 ht
    hex.choose_spec.choose_spec.choose_spec.2.2 hv).mp hex.choose_spec.choose_spec.choose_spec.2.1

theorem translatedLoop_injective {n : ℕ+} {M : Decorated n}
    (D : EmbeddedDisk M) (J : JoinedDisk D.filling.1 D.filling.2)
    (h : LoopMatch J.interior D rfl) {i j v : ℕ}
    (hi : translatedLoop D J i = some v) (hj : translatedLoop D J j = some v) : i = j := by
  unfold translatedLoop at hi hj
  split at hi
  · rename_i hi'
    split at hj
    · rename_i hj'
      have he := (Option.some.inj hi).trans (Option.some.inj hj).symm
      have he' := (h hi'.choose hj'.choose _ _ _ _
        hi'.choose_spec.choose_spec.choose_spec.1 hj'.choose_spec.choose_spec.choose_spec.1
        hi'.choose_spec.choose_spec.choose_spec.2.2 hj'.choose_spec.choose_spec.choose_spec.2.2).mpr he
      exact hi'.choose_spec.choose_spec.choose_spec.2.1.symm.trans
        (he'.trans hj'.choose_spec.choose_spec.choose_spec.2.1)
    · contradiction
  · contradiction

end CriticalFK.P659

#print axioms CriticalFK.P659.translatedLoop_eq
#print axioms CriticalFK.P659.translatedLoop_injective
