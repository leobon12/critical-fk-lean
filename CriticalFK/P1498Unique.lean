import CriticalFK.P504CodeLaw
import CriticalFK.P503DiskEncoding
import CriticalFK.I01DefsActual10Ordinary

/-! One step of the targeted exploration is determined by the disk, the coin and the target.
The code of a disk with given directions is unique (`P504.code_law`: the law of the reader is
the law of the codes, so no code is missed); a splitting extends to a code. -/
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace CriticalFK.P1498
open CriticalFK.I01 F14 S19 S03 P503 P504

theorem code_unique {p : ℕ} {D : Disk p} {u : ℕ → Bool} {c : DiskCode} (h : Encodes D u c) :
    c = diskCode D u := by
  by_contra hne
  have hs := DiskEncoding_of.2.2 c ⟨p,D⟩ h.2.1
  have hz : {x : Disk p × (ℕ → Bool) | diskCode x.1 x.2 = c} = ∅ := by
    ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro hx
    have hxc := DiskEncoding_of.1 p x.1 x.2
    rw [hx] at hxc
    have hd : x.1 = D := eq_of_heq (Sigma.mk.inj ((DiskEncoding_of.2.1 c h.1).unique hxc.2.1 h.2.1)).2
    obtain ⟨E,v⟩ := x
    dsimp only at hd hx hxc
    subst hd
    refine hne (hx.symm.trans (code_prefix DiskEncoding_of E v u fun i hi => ?_))
    let j : Fin (ringSides c).length := ⟨i,by rw [hs.2.2]; exact hi⟩
    have hh := (hxc.2.2 j).symm.trans (h.2.2 j)
    change (if v i then Side.right else Side.left) = (if u i then Side.right else Side.left) at hh
    cases h1 : v i <;> cases h2 : u i <;> simp [h1,h2] at hh ⊢
  have hm := congrArg (fun μ => μ {c}) (code_law DiskEncoding_of p)
  rw [Measure.map_apply (code_measurable DiskEncoding_of p) (measurableSet_singleton c),
    codeLaw_atom] at hm
  have hz' : (fun x : Disk p × (ℕ → Bool) => diskCode x.1 x.2) ⁻¹' {c} = ∅ := hz
  rw [hz', measure_empty] at hm
  have hx : ENNReal.ofReal criticalX ≠ 0 := by
    refine (ENNReal.ofReal_pos.2 ?_).ne'
    unfold criticalX; positivity
  have : diskMass p c ≠ 0 := by
    simp only [diskMass, hs.1, F14.diskWeight, h.1, ite_true]
    exact ENNReal.div_ne_zero.2 ⟨pow_ne_zero _ hx, (partition_finite p).ne⟩
  exact this hm.symm

theorem sigma_cast {a b : ℕ} (e : a = b) (T : Disk a) :
    (⟨a,T⟩ : S08.Filling) = ⟨b,e ▸ T⟩ := by subst e; rfl

theorem codes_eq {T T' : S08.Filling} (hT : T = T') {u : ℕ → Bool} {c c' : DiskCode}
    (h : Encodes T.2 u c) (h' : Encodes T'.2 u c') : c = c' := by
  subst hT; rw [code_unique h, code_unique h']

theorem bridge_code {p q : ℕ} {D : Disk p} {E : Disk q} {T : Disk (p+q+2)}
    (h : BridgeAssembly D E T) (u : ℕ → Bool) : ∃ a b D', Encodes T u (.bridge a b) ∧
      IsReroot D D' (if p ≤ q then 0 else p-1) ∧ Represents a ⟨p,D'⟩ ∧ Represents b ⟨q,E⟩ := by
  obtain ⟨D',hr⟩ := isReroot_exists D (if p ≤ q then 0 else p-1)
  obtain ⟨a,ha⟩ := encodes_exists D' u
  obtain ⟨b,hb⟩ := encodes_exists E (fun n => u (n+(ringSides a).length))
  exact ⟨a,b,D',encodes_bridge ha hb hr h,hr,ha.2.1,hb.2.1⟩

theorem face_code {l q p : ℕ} {side : Side} {runs : List ℕ} {D : Disk l} {E : Disk q}
    {T : Disk p} (h : FaceAssembly side runs D E T) (hp : 0 < p) (u : ℕ → Bool)
    (hs : side = if u 0 then .right else .left) : ∃ a b E', Encodes T u (.ring p side runs a b) ∧
      IsReroot E E' (ringRoot side runs.length q) ∧ Represents a ⟨l,D⟩ ∧ Represents b ⟨q,E'⟩ := by
  obtain ⟨E',hr⟩ := isReroot_exists E (ringRoot side runs.length q)
  obtain ⟨a,ha⟩ := encodes_exists D (fun n => u (n+1))
  obtain ⟨b,hb⟩ := encodes_exists E' (fun n => u (n+(ringSides a).length+1))
  exact ⟨a,b,E',encodes_ring hp hs ha hb hr h,hr,ha.2.1,hb.2.1⟩

theorem bridge_unique {p q p' q' : ℕ} {D : Disk p} {E : Disk q} {T : Disk (p+q+2)}
    {D' : Disk p'} {E' : Disk q'} {T' : Disk (p'+q'+2)} (h : BridgeAssembly D E T)
    (h' : BridgeAssembly D' E' T') (hT : (⟨_,T⟩ : S08.Filling) = ⟨_,T'⟩) :
    (⟨p,D⟩ : S08.Filling) = ⟨p',D'⟩ ∧ (⟨q,E⟩ : S08.Filling) = ⟨q',E'⟩ := by
  obtain ⟨a,b,F,h1,h2,h3,h4⟩ := bridge_code h fun _ => false
  obtain ⟨a',b',F',h1',h2',h3',h4'⟩ := bridge_code h' fun _ => false
  have hc := codes_eq hT h1 h1'
  injection hc with ha hb
  subst ha; subst hb
  have e1 := represents_unique _ h3 h3'
  have e2 := represents_unique _ h4 h4'
  cases e1; cases e2
  exact ⟨by rw [reroot_source_unique h2 h2'], rfl⟩

theorem bridge_not_face {p q l r t : ℕ} {D : Disk p} {E : Disk q} {T : Disk (p+q+2)}
    {side : Side} {runs : List ℕ} {D' : Disk l} {E' : Disk r} {T' : Disk t}
    (h : BridgeAssembly D E T) (h' : FaceAssembly side runs D' E' T')
    (hT : (⟨_,T⟩ : S08.Filling) = ⟨_,T'⟩) : False := by
  have ht : 0 < t := by have := congrArg Sigma.fst hT; dsimp only at this; omega
  have hs : side = if (side = .right : Bool) then .right else .left := by cases side <;> simp
  obtain ⟨a,b,F,h1,-⟩ := bridge_code h fun _ => (side = .right : Bool)
  obtain ⟨a',b',F',h1',-⟩ := face_code h' ht (fun _ => (side = .right : Bool)) hs
  have hc := codes_eq hT h1 h1'
  cases hc

theorem face_unique {p l q l' q' : ℕ} {side : Side} {runs runs' : List ℕ} {D : Disk l}
    {E : Disk q} {T : Disk p} {D' : Disk l'} {E' : Disk q'} (hp : 0 < p)
    (h : FaceAssembly side runs D E T) (h' : FaceAssembly side runs' D' E' T) :
    runs = runs' ∧ (⟨l,D⟩ : S08.Filling) = ⟨l',D'⟩ ∧ (⟨q,E⟩ : S08.Filling) = ⟨q',E'⟩ := by
  have hs : side = if (side = .right : Bool) then .right else .left := by cases side <;> simp
  obtain ⟨a,b,F,h1,h2,h3,h4⟩ := face_code h hp (fun _ => (side = .right : Bool)) hs
  obtain ⟨a',b',F',h1',h2',h3',h4'⟩ := face_code h' hp (fun _ => (side = .right : Bool)) hs
  have hc := (code_unique h1).trans (code_unique h1').symm
  injection hc with _ _ hr ha hb
  subst ha; subst hb; subst hr
  have e1 := represents_unique _ h3 h3'
  have e2 := represents_unique _ h4 h4'
  cases e1; cases e2
  exact ⟨rfl, rfl, by rw [reroot_source_unique h2 h2']⟩

/-- The step, the child and the next polygon are determined. -/
theorem split_unique {T : S08.Filling} {coin : Bool} {x : ℕ} {g g' : Step}
    {C N C' N' : S08.Filling} (h : TargetSplit T coin x g C N)
    (h' : TargetSplit T coin x g' C' N') : g = g' ∧ C = C' ∧ N = N' := by
  obtain ⟨t,T⟩ := T
  obtain ⟨c,C⟩ := C
  obtain ⟨n,N⟩ := N
  obtain ⟨c',C'⟩ := C'
  obtain ⟨n',N'⟩ := N'
  rcases g with ⟨_ | _, j⟩ | ⟨s, runs⟩ <;> rcases g' with ⟨_ | _, j'⟩ | ⟨s', runs'⟩ <;>
    dsimp only [TargetSplit] at h h'
  · obtain ⟨rfl,h1,h2,h3,-⟩ := h
    obtain ⟨e,h1',h2',h3',-⟩ := h'
    obtain ⟨e1,e2⟩ := bridge_unique h1 h1' (sigma_cast e T)
    cases e1; cases e2
    exact ⟨h2.trans h2'.symm, rfl, rfl⟩
  · obtain ⟨rfl,h1,h2,h3,-⟩ := h
    obtain ⟨F,e,h1',hr,h2',h3',h4'⟩ := h'
    obtain ⟨e1,e2⟩ := bridge_unique h1 h1' (sigma_cast e T)
    have := congrArg Sigma.fst e1
    dsimp only at this; omega
  · obtain ⟨rfl,h1,-⟩ := h
    obtain ⟨-,-,-,F,h1',-⟩ := h'
    exact (bridge_not_face h1 h1' rfl).elim
  · obtain ⟨F,rfl,h1,hr,h2,h3,h4⟩ := h
    obtain ⟨e,h1',h2',h3',-⟩ := h'
    obtain ⟨e1,e2⟩ := bridge_unique h1 h1' (sigma_cast e T)
    have := congrArg Sigma.fst e1
    dsimp only at this; omega
  · obtain ⟨F,rfl,h1,hr,h2,-⟩ := h
    obtain ⟨F',e,h1',hr',h2',-⟩ := h'
    obtain ⟨e1,e2⟩ := bridge_unique h1 h1' (sigma_cast e T)
    cases e1; cases e2
    exact ⟨h2.trans h2'.symm, rfl, by rw [isReroot_unique hr hr']⟩
  · obtain ⟨F,rfl,h1,-⟩ := h
    obtain ⟨-,-,-,F',h1',-⟩ := h'
    exact (bridge_not_face h1 h1' rfl).elim
  · obtain ⟨-,-,-,F,h1,-⟩ := h
    obtain ⟨rfl,h1',-⟩ := h'
    exact (bridge_not_face h1' h1 rfl).elim
  · obtain ⟨-,-,-,F,h1,-⟩ := h
    obtain ⟨F',rfl,h1',-⟩ := h'
    exact (bridge_not_face h1' h1 rfl).elim
  · obtain ⟨hs,h2,h3,F,h1,hr⟩ := h
    obtain ⟨hs',-,-,F',h1',hr'⟩ := h'
    obtain rfl : s = s' := hs.trans hs'.symm
    obtain ⟨rfl,e1,e2⟩ := face_unique (by omega) h1 h1'
    cases e1; cases e2
    exact ⟨rfl, rfl, by rw [isReroot_unique hr hr']⟩

end CriticalFK.P1498
