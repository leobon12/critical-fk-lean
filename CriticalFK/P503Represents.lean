import CriticalFK.P503Assemblies

noncomputable section
open scoped Classical
namespace CriticalFK.P503
open S03 I01 F14

theorem represents_perimeter {c : DiskCode} {T : S08.Filling} (h : Represents c T) :
    c.perimeter = T.1 := by
  cases c with
  | point => obtain ⟨he,-⟩ := h; exact he.symm
  | bridge a b => obtain ⟨D,D',E,hr,ha,hb,he,h⟩ := h; exact he.symm
  | ring p s rs a b => obtain ⟨D,E,E',hr,ha,hb,he,h⟩ := h; exact he.symm

theorem represents_unique (c : DiskCode) {T U : S08.Filling}
    (hT : Represents c T) (hU : Represents c U) : T = U := by
  induction c generalizing T U with
  | point =>
    rcases T with ⟨p,T⟩
    rcases U with ⟨q,U⟩
    dsimp only [Represents] at hT hU
    obtain ⟨rfl,hT⟩ := hT
    obtain ⟨rfl,hU⟩ := hU
    exact congrArg (Sigma.mk 0) (hT.trans hU.symm)
  | bridge a b ia ib =>
    rcases T with ⟨p,T⟩
    rcases U with ⟨q,U⟩
    dsimp only [Represents] at hT hU
    obtain ⟨D,D',E,hr,ha,hb,rfl,hT⟩ := hT
    change BridgeAssembly D E T at hT
    obtain ⟨F,F',G,hs,hc,hd,rfl,hU⟩ := hU
    have hD : D' = F' := eq_of_heq (Sigma.mk.inj (ia ha hc)).2
    have hE : E = G := eq_of_heq (Sigma.mk.inj (ib hb hd)).2
    subst F'; subst G
    have hF : D = F := reroot_source_unique hr hs
    subst F
    exact congrArg (Sigma.mk _) (isom_unique hT hU)
  | ring p s rs a b ia ib =>
    rcases T with ⟨q,T⟩
    rcases U with ⟨r,U⟩
    dsimp only [Represents] at hT hU
    obtain ⟨D,E,E',hr,ha,hb,rfl,hT⟩ := hT
    change FaceAssembly s rs D E T at hT
    obtain ⟨F,G,G',hs,hc,hd,rfl,hU⟩ := hU
    have hD : D = F := eq_of_heq (Sigma.mk.inj (ia ha hc)).2
    have hE : E' = G' := eq_of_heq (Sigma.mk.inj (ib hb hd)).2
    subst F; subst G'
    have hG : E = G := reroot_source_unique hr hs
    subst G
    exact congrArg (Sigma.mk _) (isom_unique hT.2.2.2 hU.2.2.2)

theorem ringRoot_le (s : Side) {k q : ℕ} (hk : k ≤ q+1) : ringRoot s k q ≤ q := by
  unfold ringRoot
  split_ifs
  · omega
  · by_cases hq : q = 0
    · subst q; simp; omega
    · exact Nat.le_of_lt (Nat.mod_lt _ (by omega))

theorem represents_exists (c : DiskCode) (hc : c.WellFormed) :
    ∃ T : S08.Filling, Represents c T := by
  induction c with
  | point => exact ⟨⟨0,pointDisk⟩,rfl,rfl⟩
  | bridge a b ia ib =>
    obtain ⟨⟨p,A⟩,ha⟩ := ia hc.1
    obtain ⟨⟨q,B⟩,hb⟩ := ib hc.2
    have hp : a.perimeter = p := represents_perimeter ha
    have hq : b.perimeter = q := represents_perimeter hb
    subst p; subst q
    obtain ⟨D,hr⟩ := reroot_preimage A
      (if a.perimeter ≤ b.perimeter then 0 else a.perimeter-1) (by split_ifs <;> omega)
    obtain ⟨T,hT⟩ := bridgeAssembly_exists D B
    exact ⟨⟨_,T⟩,D,A,B,hr,ha,hb,rfl,hT⟩
  | ring p s rs a b ia ib =>
    obtain ⟨hp,hk,hl,hq,hA,hB⟩ := hc
    obtain ⟨⟨r,A⟩,ha⟩ := ia hA
    obtain ⟨⟨t,B⟩,hb⟩ := ib hB
    have hr : a.perimeter = r := represents_perimeter ha
    have ht : b.perimeter = t := represents_perimeter hb
    subst r; subst t
    obtain ⟨E,he⟩ := reroot_preimage B (ringRoot s rs.length b.perimeter)
      (ringRoot_le s (by omega))
    obtain ⟨T,hT⟩ := faceAssembly_exists s rs A E hp hk hl.symm hq
    exact ⟨⟨_,T⟩,A,E,B,he,ha,hb,rfl,hT⟩

theorem represents_stats (c : DiskCode) {T : S08.Filling} (hT : Represents c T) :
    c.volume = diskVolume T.2 ∧ (S19.ringSides c).length = diskLoops T.2 := by
  induction c generalizing T with
  | point =>
    rcases T with ⟨p,T⟩
    dsimp only [Represents] at hT
    obtain ⟨rfl,rfl⟩ := hT
    exact ⟨rfl,rfl⟩
  | bridge a b ia ib =>
    rcases T with ⟨p,T⟩
    dsimp only [Represents] at hT
    obtain ⟨D,D',E,hr,ha,hb,rfl,hT⟩ := hT
    obtain ⟨hav,hal⟩ := ia ha
    change BridgeAssembly D E T at hT
    obtain ⟨hbv,hbl⟩ := ib hb
    dsimp only at hav hal hbv hbl
    obtain ⟨hv,hl⟩ := bridgeAssembly_stats hT
    obtain ⟨hrv,hrl,-⟩ := reroot_stats hr
    simp only [DiskCode.volume,S19.ringSides,List.length_append]
    constructor <;> omega
  | ring p s rs a b ia ib =>
    rcases T with ⟨q,T⟩
    dsimp only [Represents] at hT
    obtain ⟨D,E,E',hr,ha,hb,rfl,hT⟩ := hT
    obtain ⟨hav,hal⟩ := ia ha
    change FaceAssembly s rs D E T at hT
    obtain ⟨hbv,hbl⟩ := ib hb
    dsimp only at hav hal hbv hbl
    obtain ⟨hv,hl⟩ := faceAssembly_stats hT
    have hs := hT.2.1
    obtain ⟨hrv,hrl,-⟩ := reroot_stats hr
    simp only [DiskCode.volume,S19.ringSides,List.length_cons,List.length_append]
    constructor <;> omega

end CriticalFK.P503
