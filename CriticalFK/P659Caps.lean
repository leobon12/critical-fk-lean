import CriticalFK.P659SideSeeds
import CriticalFK.P659Components
import CriticalFK.P481Cap
import CriticalFK.P486Inst

/-! P659: the two chosen fillings and their canonical caps. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P659
open I01 S03 S08 S48 ST1 P486 P84 P84.RingData

theorem cut_sideData {n : ℕ+} {p : ℕ} {M : Decorated n} {D : Disk p}
    {R I : Type} [Finite I] {G : RingData R I} {s : Bool}
    (C : CutOn s M D G) (t : Flag n) (hp : 0<p) :
    ∃ A : SideData (cutEmbedded C t), joinedDisk D=some A.cap := by
  obtain ⟨J,hJ,hE⟩ := joinedDisk_spec D (P481.CapSphere_of ⟨p,D⟩ hp).1
  obtain ⟨hb,hf,hn,hc,i,hi,h0⟩ := hE
  obtain ⟨G',hw',hs',hbase',⟨C',he',hm'⟩,_⟩ := P486.cut_on
    (M:=representative J.sample.1) (w:=capWord p) (D:=D) (E:=pointDisk)
    (by omega) J.darts hb hf hn hc h0
  have hE : J.Exact := ⟨hb,hf,hn,hc,i,hi,h0⟩
  obtain ⟨φ,hφ⟩ := occurrence_permutation J.interior.dart (cutEmbedded C t).dart
    (J.darts.symm.injective.comp (Sum.inl_injective.comp Sum.inl_injective)) (cutEmbedded_injective C t)
  refine ⟨⟨J,hE,cut_located C t,cutEmbedded_injective C t,φ,hφ,?_⟩,hJ⟩
  apply loopMatch_cut C' C J.interior (cutEmbedded C t) rfl rfl
  · intro a
    simp only [castDart,he',hm',JoinedDisk.interior,Equiv.apply_symm_apply]
  · intro a
    exact C.e.apply_symm_apply _

def ringDisk {n : ℕ+} {M : Decorated n} {c : P191.CutCode}
    (e : TutteSide M ≃ RingDart c.2.2.1 c.2.2.2) (t : Flag n) (s : Bool) : EmbeddedDisk M :=
  ⟨codeDisk c s,fun a => e.symm (sideDart c s a),t,!s⟩

structure RingSides {n : ℕ+} {M : Decorated n} {c : P191.CutCode}
    (e : TutteSide M ≃ RingDart c.2.2.1 c.2.2.2) (t : Flag n) : Prop where
  located : ∀ s, Located (ringDisk e t s)
  inside : ∀ s a u v, (ringDisk e t s).dart a=.inl u →
    physicalLoopKey M u=physicalLoopKey M v → ∃ b, (ringDisk e t s).dart b=.inl v
  central : ∀ s a u, (ringDisk e t s).dart a=.inl u →
    physicalLoopKey M u≠physicalLoopKey M t
  caps : ∀ s, 0<(codeDisk c s).1 →
    ∃ A : SideData (ringDisk e t s), joinedDisk (codeDisk c s).2=some A.cap

theorem ringSides_of_cut {n : ℕ+} {M : Decorated n} {c : P191.CutCode}
    (e : TutteSide M ≃ RingDart c.2.2.1 c.2.2.2) {t : Flag n}
    (hp : 0<c.1.1+c.1.2) (ht : t.2=false)
    (hf : ∀ a,e (tutteFlip M a)=ringFlip c.2.2.1 c.2.2.2 (e a))
    (hn : ∀ a,e (tutteNext M a)=ringNext c.2.1 c.2.2.1 c.2.2.2 (e a))
    (hc : ∀ a,(∃ u,a=.inl u) ↔ ringCrossed c.2.2.1 c.2.2.2 (e a))
    {i} (h0 : e (.inl t)=.inr (i,true)) : RingSides e t := by
  obtain ⟨G,hw,hs,hbase,⟨C,hCe,hCm⟩,C',hCe',hCm'⟩ := cut_on hp e ht hf hn hc h0
  have hD : cutEmbedded C t=ringDisk e t false := by
    simp [cutEmbedded,ringDisk,codeDisk,sideDart,hCe,hCm]
  have hE : cutEmbedded C' t=ringDisk e t true := by
    simp [cutEmbedded,ringDisk,codeDisk,sideDart,hCe',hCm',P486.turn]
  have hiC : C.Ring t := ⟨(i,true),by rw [hCe]; exact h0⟩
  have hiC' : C'.Ring t := ⟨(i,false),by rw [hCe',Equiv.trans_apply,h0]; rfl⟩
  have hin {s : Bool} {D : Filling} {R I : Type} {G : RingData R I}
      (K : CutOn s M D.2 G) (a : DiskDart D.2) (u v : Flag n)
      (ha : (cutEmbedded K t).dart a=.inl u)
      (he : physicalLoopKey M u=physicalLoopKey M v) :
      ∃ b, (cutEmbedded K t).dart b=.inl v := by
    have hka : K.e (.inl u)=.inl (K.emb a) := by rw [← ha]; exact K.e.apply_symm_apply _
    obtain ⟨b,hb⟩ := cut_component_inside K hka he
    exact ⟨b,by change K.e.symm (.inl (K.emb b))=.inl v; rw [← hb,Equiv.symm_apply_apply]⟩
  have hcent {s : Bool} {D : Filling} {R I : Type} {G : RingData R I}
      (K : CutOn s M D.2 G) (hK : K.Ring t) (a : DiskDart D.2) (u : Flag n)
      (ha : (cutEmbedded K t).dart a=.inl u) : physicalLoopKey M u≠physicalLoopKey M t := by
    have hka : K.e (.inl u)=.inl (K.emb a) := by rw [← ha]; exact K.e.apply_symm_apply _
    obtain ⟨q,rfl,_⟩ := link_same K K hka
    exact cut_key_not_ring K q hK
  constructor
  · intro s; cases s
    · rw [← hD]; exact cut_located C t
    · rw [← hE]; exact cut_located C' t
  · intro s; cases s
    · rw [← hD]; exact hin (D:=⟨c.1.1,c.2.2.1⟩) C
    · rw [← hE]; exact hin (D:=⟨c.1.2,c.2.2.2⟩) C'
  · intro s; cases s
    · rw [← hD]; exact hcent (D:=⟨c.1.1,c.2.2.1⟩) C hiC
    · rw [← hE]; exact hcent (D:=⟨c.1.2,c.2.2.2⟩) C' hiC'
  · intro s hpos; cases s
    · change ∃ A : SideData (ringDisk e t false), joinedDisk (ringDisk e t false).filling.2=some A.cap
      rw [← hD]; exact cut_sideData C t hpos
    · change ∃ A : SideData (ringDisk e t true), joinedDisk (ringDisk e t true).filling.2=some A.cap
      rw [← hE]; exact cut_sideData C' t hpos

#print axioms ringSides_of_cut
end CriticalFK.P659
