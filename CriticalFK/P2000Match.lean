import CriticalFK.P2000Half
import CriticalFK.P2000Twin
import CriticalFK.P2000Link

/-! P2000: two disks with the same filling, one of them blue, in two maps. Their flags match (`Twin`), and the map of the points carries the
related darts (`Link`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2000
open ST1 S03 I01 P490 P1490 P1948

section pair
variable {m n : ℕ+} {M : Decorated m} {N : Decorated n} {F : S08.Filling}
  {u : DiskDart F.2 → TutteSide M} {v : DiskDart F.2 → TutteSide N} {s : ST1.Flag m} {s' : ST1.Flag n} {b : Bool}

/-- The twin of a flag. -/
def mate (u : DiskDart F.2 → TutteSide M) (v : DiskDart F.2 → TutteSide N) (s' : ST1.Flag n) (t : ST1.Flag m) : ST1.Flag n :=
  if h : ∃ t', Near u v t t' then h.choose else s'

theorem mate_eq (K : Pair F u v s s' b) {t t'} (h : Near u v t t') (r : ST1.Flag n) : mate u v r t = t' := by
  have hx : ∃ t', Near u v t t' := ⟨t',h⟩
  unfold mate
  rw [dite_eq_left hx]
  exact K.unique hx.choose_spec h

theorem near_across (K : Pair F u v s s' b) {a t t'} (ha : u a = .inl t) (h : Near u v t t') (i : Fin 3) :
    Near u v (across M.1.val i t) (across N.1.val i t') := by
  by_cases hi : i = 1
  · subst hi
    have h1 : u (diskFlip F.2 a) = .inl (across M.1.val 1 t) := (K.left.flip a).trans (by change tutteFlip M (u a) = _; rw [ha]; rfl)
    have h2 : v (diskFlip F.2 a) = .inl (across N.1.val 1 t') := (K.right.flip a).trans (by change tutteFlip N (v a) = _; rw [K.dart ha h]; rfl)
    obtain ⟨t'',h3,h4⟩ := K.twin h1
    rw [h2] at h3
    rwa [Sum.inl.inj h3]
  · exact K.across h hi

theorem pair_org (K : Pair F u v s s' b) (a : DiskDart F.2) : phi F u v s' (sideOrigin M (u a)) = sideOrigin N (v a) := by
  cases hu : u a with
  | inl t =>
    obtain ⟨t',h1,h2⟩ := K.twin hu
    rw [h1]
    refine (K.phi_eq h2 (.inl ⟨a,hu⟩)).trans ?_
    rw [(K.kind h2).1]; rfl
  | inr q =>
    have hv : ∃ q', v a = .inr q' := by
      cases hv : v a with
      | inr q' => exact ⟨q',rfl⟩
      | inl t' =>
        obtain ⟨w,hw,-⟩ := K.symm.twin hv
        rw [hu] at hw; cases hw
    obtain ⟨q',hv⟩ := hv
    rw [hv]
    have e1 : Near u v (triangleFlag M q) (triangleFlag N q') := ⟨a,q,q',hu,hv,.inl ⟨rfl,rfl⟩⟩
    have hz : barycentric (triangleCorner (if (triangleFlag M q).2 then 2 else 0)) (baseAt M (seam M (triangleFlag M q))) = 0 := by
      rw [base_seam]
      have h1 := (first_iff M _).1 (P70.triangleFlag_first M q)
      unfold baseAt
      by_cases h2 : (triangleFlag M q).1.1 ∈ M.2
      · rw [ite_eq_left h2,h1.2 h2]; simp [barycentric,triangleCorner]
      · have h3 : (triangleFlag M q).2 = true := by
          cases h4 : (triangleFlag M q).2
          · exact absurd (h1.1 h4) h2
          · rfl
        rw [ite_eq_right h2,h3]; simp [barycentric,triangleCorner]
    refine (K.phi_eq e1.seam (.inr hz)).trans ?_
    rw [(K.kind e1).1]; rfl

end pair

section map
variable {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l} {D : EmbeddedDisk (representative x.1.1)}

/-- D and the disk E of the map y have the same filling; E is blue. -/
theorem match_disks (hD : P506.DiskGeometry D) (fD : Faithful D) (hp : 0 < D.filling.1) (E : EmbeddedDisk (representative y.1.1))
    (v : DiskDart D.filling.2 → TutteSide (representative y.1.1)) (s' : ST1.Flag (ST4.size l)) (hE' : E = ⟨D.filling,v,s',true⟩)
    (hE : P506.DiskGeometry E) (fE : Faithful E) :
    ∃ T : Twin x y (!D.blue) D E, Link (fun s t => ∃ a, D.dart a = s ∧ v a = t) D T.φ := by
  subst hE'
  obtain ⟨H⟩ := exists_half hD
  have K : Pair D.filling H.dart v H.anchor s' true := by
    refine ⟨H.geo,hE,fun a c => ?_,hp⟩
    rw [← H.org a,← H.org c,H.h.injective.eq_iff]
    exact ⟨fun h => fD _ (fun a => sideOrigin _ (v a)) (fun a => hE.turn a) a c h,fun h => fE _ (fun a => sideOrigin _ (D.dart a)) (fun a => hD.turn a) a c h⟩
  have gD := P1487.good hD
  have gE := P1487.good hE
  have hcell : ∀ a, a ∈ D.cell ↔ H.h a ∈ cellL D.filling H.dart H.anchor true := by
    have gH := P1487.good H.geo
    have hf : ∀ t p, flagInclusion _ (H.Q t) p ∈ range (H.h ∘ flagInclusion (representative x.1.1).1.val t) := fun t p =>
      ⟨gt (!D.blue) p,by rw [Function.comp_apply,H.map]; exact congrArg _ (gt_gt _ p)⟩
    intro a
    unfold cellL EmbeddedDisk.cell
    refine or_congr (or_congr ?_ ?_) (iff_of_false (fun h => hp.ne' h.1) (fun h => hp.ne' h.1))
    · constructor
      · intro h
        obtain ⟨t,ht,p,rfl⟩ := mem_iUnion₂.1 h
        obtain ⟨c,hc⟩ := (gD.flags_iff t).1 ht
        rw [H.map]
        exact mem_biUnion ((gH.flags_iff _).2 ⟨c,H.flag c t hc⟩) (mem_range_self _)
      · intro h
        obtain ⟨t,ht,p,he⟩ := mem_iUnion₂.1 h
        obtain ⟨c,hc⟩ := (gH.flags_iff t).1 ht
        have hc : H.dart c = .inl t := hc
        cases hd : D.dart c with
        | inr q => obtain ⟨r,hr⟩ := H.tri c q hd; rw [hc] at hr; cases hr
        | inl t₀ =>
          have h1 := H.flag c t₀ hd
          rw [hc] at h1
          obtain rfl := Sum.inl.inj h1
          obtain ⟨p',hp'⟩ := hf t₀ p
          exact mem_biUnion ((gD.flags_iff _).2 ⟨c,hd⟩) ⟨p',H.h.injective (hp'.trans he)⟩
    · refine mem_iUnion.trans (Iff.trans ?_ mem_iUnion.symm)
      refine exists_congr fun c => ?_
      change _ ↔ H.h a ∈ tutteSideTrace H.N (H.dart c)
      rw [← H.side c,H.h.injective.mem_set_image]
  have near : ∀ t ∈ D.flags, ∃ a t', D.dart a = .inl t ∧ H.dart a = .inl (H.Q t) ∧ v a = .inl t' ∧ Near H.dart v (H.Q t) t' := by
    intro t ht
    obtain ⟨a,ha⟩ := (gD.flags_iff t).1 ht
    obtain ⟨t',h1,h2⟩ := K.twin (H.flag a t ha)
    exact ⟨a,t',ha,H.flag a t ha,h1,h2⟩
  have near' : ∀ t' ∈ (⟨D.filling,v,s',true⟩ : EmbeddedDisk (representative y.1.1)).flags, ∃ a t, D.dart a = .inl t ∧ H.dart a = .inl (H.Q t) ∧
      v a = .inl t' ∧ Near H.dart v (H.Q t) t' := by
    intro t' ht'
    obtain ⟨a,ha⟩ := (gE.flags_iff t').1 ht'
    have ha : v a = .inl t' := ha
    obtain ⟨w,h1,h2⟩ := K.symm.twin ha
    cases hd : D.dart a with
    | inr q => obtain ⟨r,hr⟩ := H.tri a q hd; rw [h1] at hr; cases hr
    | inl t₀ =>
      have h3 := H.flag a t₀ hd
      rw [h1] at h3
      obtain rfl := Sum.inl.inj h3
      exact ⟨a,t₀,hd,h1,ha,h2.symm⟩
  have hQ : ∀ i t, H.Q (across _ (sw (!D.blue) i) t) = across _ i (H.Q t) := fun i t => by
    have h1 := H.turn (sw (!D.blue) i) t
    rwa [show (if (!D.blue) = true then Fin.rev (sw (!D.blue) i) else sw (!D.blue) i) = i from sw_sw _ i] at h1
  let Q : ST1.Flag (ST4.size k) → ST1.Flag (ST4.size l) := fun t => mate H.dart v s' (H.Q t)
  let R : ST1.Flag (ST4.size l) → ST1.Flag (ST4.size k) := fun t => H.Q.symm (mate v H.dart H.anchor t)
  let T : Twin x y (!D.blue) D ⟨D.filling,v,s',true⟩ := {
    Q := Q
    R := R
    φ := fun a => phi D.filling H.dart v s' (H.h a)
    ψ := fun a => H.h.symm (phi D.filling v H.dart H.anchor a)
    flag := fun t ht => by
      obtain ⟨a,t',h1,h2,h3,h4⟩ := near t ht
      have e : Q t = t' := mate_eq K h4 _
      rw [e]
      refine ⟨(gE.flags_iff _).2 ⟨a,h3⟩,?_⟩
      change H.Q.symm (mate v H.dart H.anchor t') = t
      rw [mate_eq K.symm h4.symm,Equiv.symm_apply_apply]
    flag' := fun t' ht' => by
      obtain ⟨a,t,h1,h2,h3,h4⟩ := near' t' ht'
      have e : R t' = t := by
        change H.Q.symm (mate v H.dart H.anchor t') = t
        rw [mate_eq K.symm h4.symm,Equiv.symm_apply_apply]
      rw [e]
      exact ⟨(gD.flags_iff _).2 ⟨a,h1⟩,mate_eq K h4 _⟩
    nb := fun t ht i _ => by
      obtain ⟨a,t',h1,h2,h3,h4⟩ := near t ht
      have e : Q t = t' := mate_eq K h4 _
      rw [e]
      change mate H.dart v s' (H.Q (across _ i t)) = _
      rw [H.turn i t]
      exact mate_eq K (near_across K h2 h4 (sw (!D.blue) i)) _
    nb' := fun t' ht' i _ => by
      obtain ⟨a,t,h1,h2,h3,h4⟩ := near' t' ht'
      have e : R t' = t := by
        change H.Q.symm (mate v H.dart H.anchor t') = t
        rw [mate_eq K.symm h4.symm,Equiv.symm_apply_apply]
      rw [e]
      change H.Q.symm (mate v H.dart H.anchor (across _ i t')) = _
      rw [mate_eq K.symm (near_across K.symm h3 h4.symm i),← hQ,Equiv.symm_apply_apply]
    map := fun t ht p => by
      obtain ⟨a,t',h1,h2,h3,h4⟩ := near t ht
      have e : Q t = t' := mate_eq K h4 _
      rw [e]
      change phi D.filling H.dart v s' (H.h _) = _
      rw [H.map]
      exact K.phi_eq h4 (.inl ⟨a,h2⟩)
    back := fun a ha => by
      obtain ⟨h1,h2⟩ := K.back ((hcell a).1 ha)
      exact ⟨h1,by rw [h2,Homeomorph.symm_apply_apply]⟩
    back' := fun a ha => by
      obtain ⟨h1,h2⟩ := K.symm.back ha
      exact ⟨(hcell _).2 (by rwa [Homeomorph.apply_symm_apply]),by rw [Homeomorph.apply_symm_apply,h2]⟩
    sub := iUnion₂_subset fun t ht => P1487.flag_cell ht
    sub' := iUnion₂_subset fun t ht => P1487.flag_cell ht }
  refine ⟨T,⟨T.inj,?_,?_,?_,?_,?_,?_⟩⟩
  · rintro s t t' ⟨a,h1,h2⟩ ⟨c,h3,h4⟩
    obtain rfl := hD.injective (h1.trans h3.symm); exact h2.symm.trans h4
  · rintro s t t' ⟨a,h1,h2⟩ ⟨c,h3,h4⟩
    have : a = c := hE.injective (h2.trans h4.symm)
    subst this; exact h1.symm.trans h3
  · rintro _ _ ⟨a,rfl,rfl⟩; exact (hD.crossed a).symm.trans (hE.crossed a)
  · rintro _ _ ⟨a,rfl,rfl⟩
    change (fun a => phi D.filling H.dart v s' (H.h a)) '' _ = _
    rw [← image_image (phi D.filling H.dart v s') H.h,H.side,K.image_side]
  · rintro _ _ ⟨a,rfl,rfl⟩
    change phi D.filling H.dart v s' (H.h _) = _
    rw [H.org,pair_org K]
  · rintro t t' ⟨a,h1,h2⟩
    have ht : t ∈ D.flags := (gD.flags_iff t).2 ⟨a,h1⟩
    have e : T.Q t = t' := by
      obtain ⟨w,h3,h4⟩ := K.twin (H.flag a t h1)
      rw [h2] at h3
      obtain rfl := Sum.inl.inj h3
      exact mate_eq K h4 _
    rw [← range_comp]
    have h3 : T.φ ∘ flagInclusion _ t = flagInclusion _ t' ∘ gt (!D.blue) := funext fun p => by rw [← e]; exact T.map t ht p
    rw [h3]
    exact (Function.LeftInverse.surjective (gt_gt _)).range_comp _

end map
end CriticalFK.P2000
