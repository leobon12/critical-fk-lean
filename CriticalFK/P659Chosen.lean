import CriticalFK.P659Caps
import CriticalFK.P659ReadCode
import CriticalFK.P505Incidence

/-! P659: the cut witness chosen by the actual finite fan interpreter. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P659
open I01 S03 S48

theorem chosen_cut (hr : S03.U3_ring) (x : PalmSample) (ht : x.2.2.2=false) :
    ∃ e, CutDarts ⟨⟨ST4.size x.1,x.2.1.1⟩,(markedLoop x).loop,false⟩ x.2.2 (readCode x) e ∧
      embeddedCut (markedLoop x)=some (ringDisk e x.2.2 false,ringDisk e x.2.2 true) := by
  obtain ⟨q,hq⟩ := P85.selected_exists hr (m:=markedLoop x) ht rfl rfl
  have hcut := P85.selected_spec hq
  have hex := P505.ringInOriginal_of_cut hcut
  rw [readCode_of_selected hq]
  refine ⟨hex.choose,?_,?_⟩
  · have hp : 0<palmBlue x+palmRed x := by
      have hi := hex.choose_spec.2.2.2.choose.isLt
      change _ < palmBlue x+palmRed x at hi
      omega
    exact ⟨ht,hp,rfl,rfl,hex.choose_spec⟩
  · unfold embeddedCut
    dsimp only
    rw [hq]
    simp only [bind,Option.bind,dif_pos hex]
    rfl

theorem finiteCaller_cut {x : PalmSample} {c : P191.CutCode}
    {e : TutteSide (ST1.representative x.2.1.1.1) ≃ RingDart c.2.2.1 c.2.2.2}
    (h : embeddedCut (markedLoop x)=some (ringDisk e x.2.2 false,ringDisk e x.2.2 true))
    (s : Bool) (a : List ℕ) :
    finiteCaller x (sideAddress s a)=descendCaller x.2.1 (freshCaller x.2.1 (ringDisk e x.2.2 s) true) a := by
  cases s <;> cases a <;> simp [sideAddress,finiteCaller,h,descendCaller,bind,Option.bind]

theorem side_fans {x : PalmSample} {c : P191.CutCode}
    {e : TutteSide (ST1.representative x.2.1.1.1) ≃ RingDart c.2.2.1 c.2.2.2}
    (hcut : embeddedCut (markedLoop x)=some (ringDisk e x.2.2 false,ringDisk e x.2.2 true))
    (s : Bool) (A : SideData (ringDisk e x.2.2 s)) (u : Seeds)
    (hu : ∀ q v, localKeys A.loopsMap A.births q=some v → u q=x.2.1.2 v)
    (a : List ℕ) (c' : FanCaller (ST1.representative A.cap.sample.1))
    (hc' : capFan A.cap u a=some c') (hp : 0<c'.disk.filling.1) :
    ∃ c₀, finiteCaller x (sideAddress s a)=some c₀ ∧
      (a≠[] → callerDirection x.2.1 c₀=callerDirection (seeded A.cap u) c') ∧
      SameCaller x.2.1 (seeded A.cap u) c₀ c' fun r r' =>
        ∃ d, e r=sideDart c s d ∧ A.cap.darts r'=.inl (.inl d) := by
  let S := A.across u hu
  have hM := A.marked u hu
  have hr : DiskRel S.rel (ringDisk e x.2.2 s) A.cap.interior :=
    ⟨rfl,fun b => ⟨b,rfl,rfl⟩⟩
  have hb : A.cap.interior.blue=((!(ringDisk e x.2.2 s).blue) ^^ (ringDisk e x.2.2 s).blue) := by
    cases s <;> rfl
  have hroot := fresh_related hM hr hb true
  obtain ⟨c₀,hc₀,hrel,hv,hl,hv',hl',hdir⟩ := descend_related hM a hroot
    (P656.fresh_valid _ A.injective true)
    (P656.fresh_valid _ (A.cap.darts.symm.injective.comp (Sum.inl_injective.comp Sum.inl_injective)) true)
    A.located (cap_located A.exact) hc'
  have hpos : 0<c₀.disk.filling.1 := by rw [← hrel.per]; exact hp
  refine ⟨c₀,(finiteCaller_cut hcut s a).trans hc₀,fun ha => hdir ha hpos,?_⟩
  have hh := sameCaller_of_related hM hrel hv hv' hl hl' hpos
  refine ⟨?_,hh.2⟩
  obtain ⟨heq,hcorr⟩ := hh.1
  refine ⟨heq,fun b => ?_⟩
  obtain ⟨d,hd,hd'⟩ := hcorr b
  refine ⟨d,?_,?_⟩
  · rw [← hd]; exact e.apply_symm_apply _
  · rw [← hd']; exact A.cap.darts.apply_symm_apply _

#print axioms side_fans
end CriticalFK.P659
