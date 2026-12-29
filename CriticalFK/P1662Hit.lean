import CriticalFK.P843
import CriticalFK.P910Sort
import CriticalFK.P910Trace
import CriticalFK.P967Plan

/-! P1662: the event of one address, with the children in the order of the trace. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1662
open I01 S03 S08 S48 P656 P659 P657 F14 P843

section
variable {k : ℕ}

/-- The children in the order of the trace, the survivor last. -/
def kids (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) : List (FanCaller (ST1.representative x.1.1)) :=
  (callerTrace x c).map (detachedCaller x c) ++ (terminalCaller x c).toList

def pers {n : ℕ+} {M : ST1.Decorated n} (l : List (FanCaller M)) : List ℕ := l.map (·.disk.filling.1)

/-- The node `a` below `c` has a target and a record in `A`; survivors on the way have perimeter at most `M`. -/
def Hit (M : ℕ) (A : Set (SideLengths × List Step)) (x : FiniteSample k) :
    FanCaller (ST1.representative x.1.1) → List ℕ → Prop
  | c, [] => (c.target x).isSome ∧ (callerSplit x c,callerSteps x c) ∈ A
  | c, i :: a => ∃ d, (kids x c)[P910.sel (pers (kids x c)) i]? = some d ∧
      (P910.sel (pers (kids x c)) i = (callerTrace x c).length → d.disk.filling.1 ≤ M) ∧ Hit M A x d a

theorem kid_of_child {x : FiniteSample k} {c d : FanCaller (ST1.representative x.1.1)} {i : ℕ}
    (h : (callerChildren x c)[i]? = some d) : (kids x c)[P910.sel (pers (kids x c)) i]? = some d :=
  P910.sort_sel (fun c : FanCaller (ST1.representative x.1.1) => c.disk.filling.1) (kids x c) h

theorem hit_of_path {M : ℕ} {A : Set (SideLengths × List Step)} {x : FiniteSample k} : ∀ (a : List ℕ)
    (c e : FanCaller (ST1.representative x.1.1)), descendCaller x c a = some e →
    (∀ (a' : List ℕ) (i : ℕ) (r : List ℕ), a = a' ++ i :: r → ∀ d e, descendCaller x c a' = some d →
      terminalCaller x d = some e → (callerChildren x d)[i]? = some e → e.disk.filling.1 ≤ M) →
    (e.target x).isSome → (callerSplit x e,callerSteps x e) ∈ A → Hit M A x c a
  | [], c, e, h, _, h1, h2 => by cases h; exact ⟨h1,h2⟩
  | i :: a, c, e, h, hs, h1, h2 => by
    simp only [descendCaller,Option.bind_eq_some_iff] at h
    obtain ⟨d,hd,he⟩ := h
    refine ⟨d,kid_of_child hd,fun hi => ?_,hit_of_path a d e he (fun a' j r ha f g hf hg hj => ?_) h1 h2⟩
    · have hk := kid_of_child hd
      rw [hi,kids,List.getElem?_append_right (by simp)] at hk
      simp only [List.length_map,Nat.sub_self] at hk
      refine hs [] i a rfl c d rfl ?_ hd
      cases ht : terminalCaller x c with
      | none => rw [ht] at hk; simp at hk
      | some t => rw [ht] at hk; simpa using hk
    · refine hs (i :: a') j r (by rw [ha]; rfl) f g ?_ hg hj
      simp only [descendCaller,hd,Option.bind_some]
      exact hf

end

/-- The target event is a hit of the start caller. -/
theorem hit_of_record {x : FanInput} {j : ℕ} {a : S12.Address} {M : ℕ} {A : Set (SideLengths × List Step)}
    (h1 : ¬ P967.SurvivorAbove x j a M) (h2 : ∃ r ∈ A, P967.nodeRecord x j a = some (true,r)) :
    ∃ J, joinedDisk x.1.2 = some J ∧ Hit M A (seeded J x.2) (P967.queryStart J x.2 j) a := by
  obtain ⟨r,hr,h2⟩ := h2
  unfold P967.nodeRecord at h2
  cases hJ : joinedDisk x.1.2 with
  | none => simp [hJ] at h2
  | some J =>
    simp only [hJ,Option.map_eq_some_iff,Prod.mk.injEq] at h2
    obtain ⟨c,hc,h3,h4⟩ := h2
    refine ⟨J,rfl,hit_of_path a _ c hc (fun a' i r ha d e hd he hi => ?_) h3 (h4 ▸ hr)⟩
    by_contra hM
    exact h1 ⟨J,hJ,a',i,r,ha,d,e,hd,he,hi,not_le.1 hM⟩

section transfer
variable {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l}

theorem rel_get {α β : Type*} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') {i : ℕ} {a : α}
    (ha : l[i]? = some a) : ∃ b, l'[i]? = some b ∧ R a b := by
  induction h generalizing i with
  | nil => simp at ha
  | cons hab _ ih =>
    cases i with
    | zero => simp only [List.getElem?_cons_zero,Option.some.injEq] at ha; subst ha; exact ⟨_,rfl,hab⟩
    | succ i => simpa using ih (by simpa using ha)

theorem kids_related {S : Across x y} {twist : Bool} {c : FanCaller (ST1.representative x.1.1)}
    {d : FanCaller (ST1.representative y.1.1)} (hx : DenseSeeds x.2) (hy : DenseSeeds y.2) (h : Replay S twist c d)
    (hs : ∀ ev ∈ callerTrace x c, ∀ F, DiskRel S.rel ev.child F → F.blue = (twist ^^ ev.child.blue) →
      0 < ev.child.filling.1 → sourceSeed x.2 ev.child.key = sourceSeed y.2 F.key ∧
        ∀ j, targetSeed x.2 ev.child.key j = targetSeed y.2 F.key j) (hp : 0 < c.disk.filling.1) :
    List.Forall₂ (Replay S twist) (kids x c) (kids y d) := by
  refine forall₂_append ?_ (option_rel_list (terminal_replay h Gap1_of hx hy))
  apply forall₂_map (forall₂_members (h.trace Gap1_of hx hy))
  intro a b he
  exact detached_replay h Gap1_of hx hy hp he.1 he.2.1 he.2.2 (hs a he.1 b.child he.2.2.2.1 he.2.2.2.2.2.1)

theorem hit_perimeter {M A} {c : FanCaller (ST1.representative x.1.1)} (hc : CallerValid c) {a : List ℕ}
    (h : Hit M A x c a) : 0 < c.disk.filling.1 := by
  by_contra hp
  have hp : c.disk.filling.1 = 0 := by omega
  have ht := target_zero hc hp
  cases a with
  | nil => rw [Hit,ht] at h; simp at h
  | cons i a =>
    obtain ⟨d,hd,-⟩ := h
    simp [kids,callerTrace,terminalCaller,ht] at hd

/-- **Transfer.** -/
theorem hit_transfer {c : FanCaller (ST1.representative x.1.1)} {d : FanCaller (ST1.representative y.1.1)} {φ : ℕ → ℕ}
    (hm : SeedMatch x y c d φ) {M A} {a : List ℕ} (h : Hit M A x c a) : Hit M A y d a := by
  obtain ⟨hx,hy,hc,hd,hcl,hdl,hcn,hdn,hcs,hds,S,twist,hφ,hdis,hblue,hsource,hfresh,hel,hentry,hseed,hbirth⟩ := hm
  have hφ' : (S.names.symm : ℕ → ℕ) = φ := funext hφ
  have hr : Replay S twist c d := ⟨hc,hd,hcl,hdl,hcs,hds,fun _ => hcn,fun _ => hdn,hdis,hblue,hsource,hfresh,
    by simpa only [hφ'] using hel,fun _ => by simpa only [hφ'] using hentry,fun _ => hseed⟩
  have run : ∀ a e f, (e.disk = c.disk ∨ Lost c.disk e.disk) → Replay S twist e f → Hit M A x e a → Hit M A y f a := by
    intro a
    induction a with
    | nil =>
      intro e f _ hef he
      have hp := hit_perimeter hef.validLeft he
      have hs := hef.sameRun Gap1_of hx hy hp
      refine ⟨?_,?_⟩
      · rw [hef.target Gap1_of hx hy,Option.isSome_map]; exact he.1
      · rw [← hs.2.2.2.1,← hs.2.2.2.2.1]; exact he.2
    | cons i a ih =>
      intro e f hl hef he
      have hp := hit_perimeter hef.validLeft he
      have hlost : ∀ ev ∈ callerTrace x e, Lost c.disk ev.child := by
        intro ev hev
        exact (caller_trace_lost hl hev).1
      have hkids := kids_related hx hy hef (fun ev hev F hF hB hP =>
        hbirth ev.child F hF hB hP (hlost ev hev).key_ne) hp
      have hlen : (callerTrace x e).length = (callerTrace y f).length := (hef.trace Gap1_of hx hy).length_eq
      have hper : pers (kids x e) = pers (kids y f) := by
        unfold pers
        generalize kids x e = l1 at hkids
        generalize kids y f = l2 at hkids
        induction hkids with
        | nil => rfl
        | cons h1 _ ih => simp only [List.map_cons,h1.per,ih]
      obtain ⟨g,hg,hM,hh⟩ := he
      obtain ⟨g',hg',hgg⟩ := rel_get hkids hg
      refine ⟨g',hper ▸ hg',fun hi => ?_,ih g g' ?_ hgg hh⟩
      · rw [← hgg.per]; exact hM (by rw [hper,hi,hlen])
      · refine child_lost hl ?_
        have hm := List.mem_of_getElem? hg
        simpa only [callerChildren,List.mem_mergeSort,kids] using hm
  exact run a c d (.inl rfl) hr h

end transfer
end CriticalFK.P1662
