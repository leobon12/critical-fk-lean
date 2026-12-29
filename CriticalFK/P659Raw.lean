import CriticalFK.P659FaceCoins
import CriticalFK.P489Only

/-! P659: uniqueness of the raw pieces of one physical peeling step. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P659
open I01 S03 S08 S48 P490 P656 F14

def Raw (D : Filling) : Step → Piece D → Piece D → Prop
  | .bridge .left j,C,R => C.filling.1=j ∧ C.filling.1+R.filling.1+2=D.1 ∧
      ∃ e, BJoin C.filling.2 R.filling.2 D e ∧
        (∀ a, C.dart a=e (.inl (.inl a))) ∧ ∀ a, R.dart a=e (.inl (.inr a))
  | .bridge .right j,C,R => C.filling.1=j ∧ R.filling.1+C.filling.1+2=D.1 ∧
      ∃ e, BJoin R.filling.2 C.filling.2 D e ∧
        (∀ a, C.dart a=e (.inl (.inr a))) ∧ ∀ a, R.dart a=e (.inl (.inl a))
  | .face s runs,C,R => 0<runs.length ∧ C.filling.1=runs.sum ∧
      R.filling.1+2=D.1+runs.length ∧
      ∃ e, FJoin C.filling.2 R.filling.2 (runWord s runs) D e ∧
        (∀ a, C.dart a=e (.inl (.inl (.inl a)))) ∧
        ∀ a, R.dart a=e (.inl (.inl (.inr a)))

theorem Raw.attach {D : Filling} {a : Step} {C R : Piece D} (h : Raw D a C R) :
    ∃ E : Piece D, Attach D a C E := by
  obtain ⟨F,r,hr⟩ := P480.rer_exists (newRoot R.filling.1 a) R.filling
  refine ⟨⟨F,R.dart ∘ r⟩,?_⟩
  rcases a with ⟨_ | _,j⟩ | ⟨s,runs⟩
  · obtain ⟨hj,hp,e,he,hC,hR⟩ := h
    exact ⟨hj,R.filling,r,e,hr,hp,he,hC,fun b => hR (r b)⟩
  · obtain ⟨hj,hp,e,he,hC,hR⟩ := h
    exact ⟨hj,R.filling,r,e,hr,hp,he,hC,fun b => hR (r b)⟩
  · obtain ⟨hk,hj,hp,e,he,hC,hR⟩ := h
    exact ⟨hk,hj,R.filling,r,e,hr,hp,he,hC,fun b => hR (r b)⟩

theorem Raw.unique {D : Filling} {a : Step} {C R C' R' : Piece D}
    (h : Raw D a C R) (h' : Raw D a C' R') : C=C' ∧ R=R' := by
  rcases C with ⟨C,f⟩; rcases R with ⟨R,g⟩
  rcases C' with ⟨C',f'⟩; rcases R' with ⟨R',g'⟩
  rcases a with ⟨_ | _,j⟩ | ⟨s,runs⟩
  · obtain ⟨hj,hp,e,he,hf,hg⟩ := h
    obtain ⟨hj',hp',e',he',hf',hg'⟩ := h'
    obtain ⟨rfl,rfl⟩ := P480.BrJ.pieces_unique ⟨e,he⟩ ⟨e',he'⟩
    obtain rfl := P489.join_unique he he'
    have h1 : f=f' := funext fun b => (hf b).trans (hf' b).symm
    have h2 : g=g' := funext fun b => (hg b).trans (hg' b).symm
    subst f' g'; exact ⟨rfl,rfl⟩
  · obtain ⟨hj,hp,e,he,hf,hg⟩ := h
    obtain ⟨hj',hp',e',he',hf',hg'⟩ := h'
    obtain ⟨rfl,rfl⟩ := P480.BrJ.pieces_unique ⟨e,he⟩ ⟨e',he'⟩
    obtain rfl := P489.join_unique he he'
    have h1 : f=f' := funext fun b => (hf b).trans (hf' b).symm
    have h2 : g=g' := funext fun b => (hg b).trans (hg' b).symm
    subst f' g'; exact ⟨rfl,rfl⟩
  · obtain ⟨hk,hj,hp,e,he,hf,hg⟩ := h
    obtain ⟨hk',hj',hp',e',he',hf',hg'⟩ := h'
    obtain ⟨w,hw⟩ := P480.reads_runs s runs hk _ hj
    obtain ⟨w',hw'⟩ := P480.reads_runs s runs hk' _ hj'
    have hJ : P480.FcJ D C R (runWord s runs) := ⟨e,he⟩
    have hJ' : P480.FcJ D C' R' (runWord s runs) := ⟨e',he'⟩
    obtain ⟨_,rfl,rfl⟩ := hJ.pieces_unique hJ' hk (hJ.bound hp) hw hk' (hJ'.bound hp') hw'
    obtain rfl := P489.join_unique he he'
    have h1 : f=f' := funext fun b => (hf b).trans (hf' b).symm
    have h2 : g=g' := funext fun b => (hg b).trans (hg' b).symm
    subst f' g'; exact ⟨rfl,rfl⟩

theorem Raw.step_unique {D : Filling} {a a' : Step} {C R C' R' : Piece D}
    {b : SideLengths} {s : Side} (hp : D.1=b.perimeter)
    (h : Raw D a C R) (h' : Raw D a' C' R')
    (hs : P480.Fits s a) (hs' : P480.Fits s a')
    (hl : lengthStep b a ≠ none) (hl' : lengthStep b a' ≠ none) :
    a=a' ∧ C=C' ∧ R=R' := by
  obtain ⟨E,hE⟩ := h.attach
  obtain ⟨E',hE'⟩ := h'.attach
  obtain ⟨rfl,_,_⟩ := P480.FAttach.unique hp ⟨C,E,rfl,rfl,hE⟩
    ⟨C',E',rfl,rfl,hE'⟩ hs hs' hl hl'
  exact ⟨rfl,h.unique h'⟩

theorem event_raw {k : ℕ} {x : FiniteSample k}
    {z : PeelState (ST1.representative x.1.1)} {D : Filling} {r}
    (hr : Rooted z D r) {a : PeelEvent (ST1.representative x.1.1)}
    (ha : IsPeelEvent x z a) :
    ∃ (f : DiskDart a.child.filling.2 → DiskDart D.2)
      (g : DiskDart a.after.disk.filling.2 → DiskDart D.2),
      Raw D a.step ⟨a.child.filling,f⟩ ⟨a.after.disk.filling,g⟩ ∧
      (∀ b, z.disk.dart (r (f b))=a.child.dart b) ∧
      ∀ b, z.disk.dart (r (g b))=a.after.disk.dart b := by
  rcases a with ⟨step,inst,C,Z⟩
  obtain ⟨hz,hZ,hs,hl,hm⟩ := ha
  dsimp only at hz hZ hs hl hm ⊢
  have hp : D.1=z.frame.lengths.perimeter := hr.per.trans (valid_perimeter hz)
  have hq := valid_perimeter hZ
  cases step with
  | bridge s j =>
    cases inst with
    | face => cases hm
    | bridge s' j' p =>
      obtain ⟨rfl,rfl,hj,hm,_⟩ := hm
      have hh := P480.step_perimeter hl
      have hper : C.filling.1+Z.disk.filling.1+2=D.1 := by
        dsimp only at hj hh hq
        rw [← hj,hq,hp]; omega
      cases s with
      | left =>
        obtain ⟨e,he,hC,hR,_⟩ := hm
        refine ⟨fun b => r.symm (e (.inl (.inl b))),
          fun b => r.symm (e (.inl (.inr b))),?_,?_,?_⟩
        · exact ⟨hj.symm,hper,e.trans r.symm,hr.join hz.1 he,fun _ => rfl,fun _ => rfl⟩
        · intro b; simpa only [Equiv.apply_symm_apply] using (hC b).symm
        · intro b; simpa only [Equiv.apply_symm_apply] using (hR b).symm
      | right =>
        obtain ⟨e,he,hR,hC,_⟩ := hm
        refine ⟨fun b => r.symm (e (.inl (.inr b))),
          fun b => r.symm (e (.inl (.inl b))),?_,?_,?_⟩
        · exact ⟨hj.symm,by dsimp only; omega,e.trans r.symm,hr.join hz.1 he,fun _ => rfl,fun _ => rfl⟩
        · intro b; simpa only [Equiv.apply_symm_apply] using (hC b).symm
        · intro b; simpa only [Equiv.apply_symm_apply] using (hR b).symm
  | face s runs =>
    cases inst with
    | bridge => cases hm
    | face s' degree replacement coincide =>
      obtain ⟨rfl,rfl,hm,_⟩ := hm
      obtain ⟨hk,hsum,hper,e,he,hC,hR,_⟩ := hm
      refine ⟨fun b => r.symm (e (.inl (.inl (.inl b)))),
        fun b => r.symm (e (.inl (.inl (.inr b)))),?_,?_,?_⟩
      · exact ⟨hk,hsum.symm,by change Z.disk.filling.1+2=D.1+runs.length; rw [hr.per]; exact hper,
          e.trans r.symm,hr.join hz.1 he,fun _ => rfl,fun _ => rfl⟩
      · intro b; simpa only [Equiv.apply_symm_apply] using (hC b).symm
      · intro b; simpa only [Equiv.apply_symm_apply] using (hR b).symm

#print axioms event_raw
#print axioms Raw.step_unique
end CriticalFK.P659
