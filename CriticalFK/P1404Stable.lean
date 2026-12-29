import CriticalFK.P1404Marks
import CriticalFK.P1404Law

/-! P1404: new private seeds change neither the chart nor its raw key nor its retained disks. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1404
open I01 S03 P873 P872 P865 P564

variable {k : ℕ} {M : ST1.F (ST4.size k)} {t : ST1.Flag (ST4.size k)} {w v : Tape M} {P : ℝ} {h : ℕ} {m : MosaicMarks}

theorem rel_mem {A B : Type*} {R : A → B → Prop} {l : List A} {l' : List B} (h : List.Forall₂ R l l') {b} (hb : b ∈ l') :
    ∃ a ∈ l, R a b := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hb
  rcases rel_get h i with ⟨-, h1⟩ | ⟨a, b', h1, h2, h3⟩
  · rw [h1] at hi; cases hi
  · obtain rfl := Option.some.inj (h2.symm.trans hi)
    exact ⟨a, List.mem_of_getElem? h1, h3⟩

theorem rel_mem' {A B : Type*} {R : A → B → Prop} {l : List A} {l' : List B} (h : List.Forall₂ R l l') {a} (ha : a ∈ l) :
    ∃ b ∈ l', R a b := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
  rcases rel_get h i with ⟨h1, -⟩ | ⟨a', b, h1, h2, h3⟩
  · rw [h1] at hi; cases hi
  · obtain rfl := Option.some.inj (h1.symm.trans hi)
    exact ⟨b, List.mem_of_getElem? h2, h3⟩

section
variable {l : List (MosaicPiece (tapeAt M t w))} {l' : List (MosaicPiece (tapeAt M t v))} (R : List.Forall₂ Soft l l')
include R

theorem soft_pred (i : ℕ) : piecePredecessor l' i = piecePredecessor l i := by
  unfold piecePredecessor
  refine congrArg List.getLast? (List.filter_congr fun j _ => ?_)
  rcases rel_get R j with ⟨h1, h2⟩ | ⟨p, p', h1, h2, hp⟩
  · rw [h1, h2]
  · rcases rel_get R i with ⟨h3, h4⟩ | ⟨q, q', h3, h4, hq⟩
    · rw [h1, h2, h3, h4]
    · rw [h1, h2, h3, h4]
      have key : ∀ (x : PalmSample) (p q : MosaicPiece x), (match q.before with
          | none => false
          | some z => decide ((p.after.map (fun w => w.disk.key = z.disk.key)).getD False ∨
              ∃ e ∈ p.events, e.child.key = z.disk.key)) =
          ((diskOf q.before).map fun D => decide (((diskOf p.after).map (fun E => E.key = D.key)).getD False ∨
              ∃ e ∈ p.events, e.child.key = D.key)).getD false := by
        intro x p q
        cases q.before with
        | none => rfl
        | some z => cases p.after <;> rfl
      have := (key _ p' q').trans (Eq.trans (by rw [hq.before, hp.after, hp.events]) (key _ p q).symm)
      have := Bool.eq_iff_iff.1 this
      refine Bool.eq_iff_iff.2 ?_
      dsimp only
      cases hz : q.before <;> cases hz' : q'.before <;> rw [hz, hz'] at this <;> simpa using this

theorem soft_port (q : BoundaryPort) : ((l'[q.1]?).map (P536.port q)).getD [] = ((l[q.1]?).map (P536.port q)).getD [] :=
  congrArg (·.getD []) (soft_get R _ _ (fun _ _ hp => congrArg₂ (fun a c : List (List (ℕ × ℕ)) =>
    ((if q.2.1 then a else c)[q.2.2]?).getD []) hp.outputs hp.inputs) q.1)

end

section
variable (A : Alive (tapeAt M t w) P (mosaicRequests h) m) (H : Hidden (tapeAt M t w) P (mosaicRequests h) m v.2)
include A H

theorem all_soft : List.Forall₂ (Soft (u := w) (v := (w.1, v.2))) (finiteMosaicPieces (tapeAt M t w) P h m)
    (finiteMosaicPieces (tapeAt M t (w.1, v.2)) P h m) := by
  unfold finiteMosaicPieces
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  rintro ⟨r, i⟩ hr
  exact soft_piece A H (List.mem_zipIdx_iff_getElem?.1 hr)

theorem fresh_seed {a : S12.Address} (hr : MosaicRequest.fresh a ∈ mosaicRequests h) {c} (hc : mosaicCaller (tapeAt M t w) a = some c) :
    mosaicCaller (tapeAt M t (w.1, v.2)) a = some c ∧ sourceSeed v.2 c.disk.key = sourceSeed w.2 c.disk.key := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
  obtain ⟨l, j, r, hN⟩ := fresh_needs A hi
  exact ⟨(caller_agree A H a hN).trans hc, H.slot hN hc 1 (.inl rfl) 0⟩

theorem schedule_new (hv : ∀ p ∈ finiteMosaicPieces (tapeAt M t w) P h m, p.Valid P (mosaicRequests h) m) :
    (finiteMosaic (tapeAt M t (w.1, v.2)) P h m).schedule = (finiteMosaic (tapeAt M t w) P h m).schedule := by
  change List.map (fun q : MosaicPiece (tapeAt M t (w.1, v.2)) × ℕ => q.1.instruction P m q.2) (List.zipIdx _) =
    List.map (fun q : MosaicPiece (tapeAt M t w) × ℕ => q.1.instruction P m q.2) (List.zipIdx _)
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_zipIdx, List.getElem?_zipIdx]
  rcases rel_get (all_soft A H) i with ⟨h1, h2⟩ | ⟨p, p', h1, h2, hp⟩
  · rw [h1, h2]; rfl
  · rw [h1, h2]
    refine congrArg some (hp.instruction _ fun a ha => ?_)
    have hm := List.mem_of_getElem? h1
    have h3 := hv p hm
    have h4 := P1115.piece_request hm
    rw [ha] at h4
    unfold MosaicPiece.Valid at h3
    rw [ha] at h3
    obtain ⟨-, -, -, c, hc, -⟩ := h3
    exact ⟨c, hc, fresh_seed A H h4 hc⟩

theorem admissible_new (hu : finiteMosaicAdmissible (tapeAt M t w) P h m) :
    finiteMosaicAdmissible (tapeAt M t (w.1, v.2)) P h m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, ⟨d1, d2, d3⟩, h10⟩ := hu
  have R := all_soft A H
  have hs := schedule_new A H h2
  have hp : (finiteMosaic (tapeAt M t (w.1, v.2)) P h m).predecessor = (finiteMosaic (tapeAt M t w) P h m).predecessor :=
    funext fun i => soft_pred R i
  refine ⟨h1, fun p' hp' => ?_, rel_pairwise (fun a b => a.separate b) R h3, ?_, ?_, ?_, ?_, h8, ⟨?_, ?_, ?_⟩, oneName_new A H h10⟩
  · obtain ⟨p, hp, hs⟩ := rel_mem R hp'
    refine hs.valid (fun s hs => (time_need A H hs).1) (fun a ha c hc => ?_) (h2 p hp)
    have := P1115.piece_request hp
    rw [ha] at this
    exact fresh_seed A H this hc
  · refine eq_univ_of_forall fun y => ?_
    have hy : y ∈ ⋃ p ∈ finiteMosaicPieces (tapeAt M t w) P h m, p.cell := h4 ▸ mem_univ y
    obtain ⟨p, hm, hy⟩ := mem_iUnion₂.1 hy
    obtain ⟨p', hm', hs⟩ := rel_mem' R hm
    exact mem_iUnion₂.2 ⟨p', hm', hs.cell.symm ▸ hy⟩
  · unfold S12.Mosaic.Interior; rw [hs]; exact h5
  · unfold S12.Mosaic.Ordered; rw [hs, hp]; exact h6
  · revert h7; unfold S12.Mosaic.NoTerminalReuse; rw [hs]; exact id
  · exact rel_pairwise (fun a b h => by rw [a.owned, b.owned]; exact h) R d1
  · intro p' hp' a s hr
    obtain ⟨p, hp, hs⟩ := rel_mem R hp'
    obtain ⟨z, hz, hz'⟩ := d2 p hp a s (hs.request.symm.trans hr)
    have h3 := hs.after
    rw [hz] at h3
    obtain ⟨z', h4, h5⟩ := Option.map_eq_some_iff.1 h3
    exact ⟨z', h4, by rw [h5]; exact hz'⟩
  · exact rel_pairwise (fun a b => a.apart b) R d3

end

section
variable {c : FiniteChartCode} (hG : Good c P (tapeAt M t w) m) (H : Hidden (tapeAt M t w) P (mosaicRequests c.key.requests) m v.2)
include hG H

theorem code_new : finiteChartCode (tapeAt M t (w.1, v.2)) P c.key.requests m c.groups =
    finiteChartCode (tapeAt M t w) P c.key.requests m c.groups := by
  have A := alive_of hG
  have hi : chartInterface (tapeAt M t (w.1, v.2)) P c.key.requests m = chartInterface (tapeAt M t w) P c.key.requests m := by
    funext q
    have key : ∀ x : PalmSample, chartInterface x P c.key.requests m q =
        (((finiteMosaicPieces x P c.key.requests m)[q.1]?).map (P536.port q)).getD [] := by
      intro x
      unfold chartInterface
      cases (finiteMosaicPieces x P c.key.requests m)[q.1]? <;> rfl
    rw [key, key]
    exact soft_port (all_soft A H) q
  have hk : chartMarkKeys (tapeAt M t (w.1, v.2)) c.key.requests = chartMarkKeys (tapeAt M t w) c.key.requests := chartMarks_same A H
  unfold finiteChartCode transportRows chartKey
  simp only [hi, hk]

theorem same_new : Same c P m w (w.1, v.2) t := by
  have A := alive_of hG
  refine ⟨all_soft A H, fun i => ?_⟩
  unfold birthValue
  split
  · rename_i birth j hq
    have hm : S12.CoordinateKey.freshMark birth j ∈ c.key.schema.first := hq ▸ List.getElem_mem _
    have hk : c.key.marks = chartMarkKeys (tapeAt M t w) c.key.requests :=
      (congrArg (fun c : FiniteChartCode => c.key.marks) hG.1.2).symm
    rcases List.mem_append.1 hm with hm | hm
    · have := (List.mem_filter.1 hm).2
      cases this
    · obtain ⟨b, hb, he⟩ := List.mem_map.1 hm
      rw [hk] at hb
      obtain ⟨a, l, i', r, hN, hb'⟩ := marks_needs A hb
      obtain ⟨l', hN'⟩ := birth_needs A hG.1.1.2.2.2.2.2.2.2.2.2 hN
      cases he
      rw [Encodable.encodek, Option.getD_some, hb']
      exact value_same A H hN' b.2
  · rfl

theorem good_new : Good c P (tapeAt M t (w.1, v.2)) m := by
  have A := alive_of hG
  refine ⟨⟨admissible_new A H hG.1.1, (code_new hG H).trans hG.1.2⟩, fun p' hp' hs => ?_, hG.2.2⟩
  obtain ⟨p, hp, hS⟩ := rel_mem (all_soft A H) hp'
  rw [hS.request] at hs
  rw [hS.events]
  exact hG.2.1 p hp hs

end

theorem stable_at (c : FiniteChartCode) {w v : Tape M} (hG : Good c P (tapeAt M t w) m)
    (hu : ∀ s ∉ range (P1118.listIndex c (P1118.listsOf c (tapeAt M t w) P m)), v.2 s = P562.palmTape (tapeAt M t w) s) :
    Good c P (tapeAt M t (w.1, v.2)) m ∧ rawChartKey c (tapeAt M t (w.1, v.2)) P m = rawChartKey c (tapeAt M t w) P m ∧
      P1118.listsOf c (tapeAt M t (w.1, v.2)) P m = P1118.listsOf c (tapeAt M t w) P m := by
  have H := hidden_of hG hu
  have S := same_new hG H
  exact ⟨good_new hG H, raw_same S, lists_same S⟩

theorem stable (c : FiniteChartCode) : Stable c := by
  rintro ⟨k, ⟨⟨M, a⟩, w⟩, t⟩ P m hG u hu
  have e : P1302.setTape (tapeAt M t (a, w)) u = tapeAt M t (a, u) := rfl
  rw [e]
  exact stable_at c (M := M) (t := t) (w := (a, w)) (v := (a, u)) hG hu

theorem stableAll : StableAll := fun c _ => stable c

end CriticalFK.P1404
