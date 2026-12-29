import CriticalFK.P2140Fork

/-! P2140: a table reads an exploration only up to the births of its listed children. So two explorations which agree up to these births give the
same balls, if the listed children do. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2140
open I01 S03 S08 S48 P656 P659 P2046 P1291

variable {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l} {S : Across x y} {tw : Bool}
  {c : FanCaller (ST1.representative x.1.1)} {d : FanCaller (ST1.representative y.1.1)}

/-- **Two callers in one disk with near targets** make the same steps while both sides are long. -/
theorem caller_same (S : Across x y) {t t' : ℕ} (hc : Ready x c t) (hd : Ready y d t') (hD : DiskRel S.rel c.disk d.disk)
    (hb : d.disk.blue = (tw ^^ c.disk.blue)) {N : ℕ} (hh : d.disk.boundary.idxOf t' ≠ c.disk.boundary.idxOf t → ∀ n ≤ N,
      heightOf (c.disk.boundary.idxOf t) (d.disk.boundary.idxOf t') <
        (P661.callerSides x c n).get (sideOf (c.disk.boundary.idxOf t) (d.disk.boundary.idxOf t'))) : ∀ i < N, ∀ a, (callerTrace x c)[i]? = some a →
      ∃ a' z z', (callerTrace y d)[i]? = some a' ∧ stateAt x c i = some z ∧ stateAt y d i = some z' ∧ Same S tw z a z' a' := by
  intro i hi a ha
  have hbd := hD.boundary S.number
  have hlen : d.disk.boundary.length = c.disk.boundary.length := by rw [hbd, List.length_map]
  have i1 := hc.index_lt; have i0 := hc.index_pos
  have m1 := hd.index_lt; have m0 := hd.index_pos
  rw [← boundary_length] at i1
  rw [← boundary_length, hlen] at m1
  have ec : ∀ n, stateAt x c n = P872.before ⟨c.disk, frameAt c.disk.boundary 0 (c.disk.boundary.idxOf t)⟩ (callerTrace x c) n := fun n => by
    unfold stateAt P872.before; rw [hc.target, hc.source]; rfl
  have ed : ∀ n, stateAt y d n = P872.before ⟨d.disk, frameAt d.disk.boundary 0 (d.disk.boundary.idxOf t')⟩ (callerTrace y d) n := fun n => by
    unfold stateAt P872.before; rw [hd.target, hd.source]; rfl
  have hS : StateRel S ⟨c.disk, frameAt c.disk.boundary 0 (d.disk.boundary.idxOf t')⟩
      ⟨d.disk, frameAt d.disk.boundary 0 (d.disk.boundary.idxOf t')⟩ := by
    refine ⟨hD, ?_⟩
    dsimp only
    generalize d.disk.boundary.idxOf t' = m
    rw [hbd, frameAt_map (by omega)]
  by_cases hne : d.disk.boundary.idxOf t' = c.disk.boundary.idxOf t
  · -- the same target
    have hdi := hd.initial
    have hdt := hd.trace
    rw [hne] at hS hdi hdt
    have key := traces_related S _ _ _ _ hc.initial hdi hc.located hd.located hS tw hb hc.card hd.card
    rw [← hc.trace, ← hdt] at key
    have get : ∀ {n} {e}, (callerTrace x c)[n]? = some e → ∃ e', (callerTrace y d)[n]? = some e' ∧ EventRel S tw e e' := fun {n e} he => by
      have h3 := forall₂_get key n
      rw [he] at h3
      cases h4 : (callerTrace y d)[n]? with
      | none => rw [h4] at h3; cases h3
      | some e' => rw [h4] at h3; cases h3 with | some h => exact ⟨e', h4, h⟩
    obtain ⟨a', ha', hr⟩ := get ha
    have st : ∃ z z', stateAt x c i = some z ∧ stateAt y d i = some z' ∧ StateRel S z z' := by
      rw [ec, ed, hne]
      unfold P872.before
      split_ifs with h0
      · exact ⟨_, _, rfl, rfl, hS⟩
      · have h5 := (List.getElem?_eq_some_iff.1 ha).1
        obtain ⟨e', he', hr'⟩ := get (List.getElem?_eq_getElem (show i - 1 < _ by omega))
        exact ⟨_, _, by rw [List.getElem?_eq_getElem (show i - 1 < _ by omega)]; rfl, by rw [he']; rfl, hr'.2.2.1⟩
    obtain ⟨z, z', hz, hz', hzz⟩ := st
    exact ⟨a', z, z', ha', hz, hz', z.frame, a.after.frame, rfl, event_at' hc hz ha, hzz, event_at' hd hz' ha', hr⟩
  · have F := frame_fork i0 i1 m0 m1 hne
    have key := trace_same (tw := tw) S (6 * (k + 1) + 1) (6 * (l + 1) + 1) _
      (frameAt c.disk.boundary 0 (d.disk.boundary.idxOf t')) _ hc.initial hd.initial hc.located hd.located F hS hb hd.card N
      (fun n hn a ha => by
        have h3 := hh hne (n + 1) hn
        rwa [sides_succ c (hc.trace ▸ ha), lengths_side] at h3)
    rw [← hc.trace, ← hd.trace] at key
    obtain ⟨a', z, z', q1, q2, q3, q4⟩ := key i hi a ha
    exact ⟨a', z, z', q1, by rw [ec]; exact q2, by rw [ed]; exact q3, q4⟩
where
  event_at' {k : ℕ} {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)} {t i : ℕ} {z a} (hc : Ready x c t)
      (hz : stateAt x c i = some z) (ha : (callerTrace x c)[i]? = some a) : IsPeelEvent x z a :=
    P2139.event_at ⟨hc.valid, hc.located⟩ ha hz

/-- The two explorations agree at the listed births. -/
structure Along (S : Across x y) (tw : Bool) (T : Table) (a : S12.Address) (c : FanCaller (ST1.representative x.1.1))
    (d : FanCaller (ST1.representative y.1.1)) : Prop where
  disks : DiskRel S.rel c.disk d.disk
  step : ∀ i w Bs, (a ++ [i],w,Bs) ∈ T → stepOf x c w = stepOf y d w
  same : ∀ i ∈ cuts x T c a, ∃ e e' z z', (callerTrace x c)[i]? = some e ∧ (callerTrace y d)[i]? = some e' ∧
    stateAt x c i = some z ∧ stateAt y d i = some z' ∧ Same S tw z e z' e'

section
variable {T : Table} {a : S12.Address} (H : Along S tw T a c d)
include H

theorem Along.cuts : cuts x T c a = cuts y T d a := by
  ext n
  constructor
  · rintro ⟨i, w, Bs, hr, h⟩; exact ⟨i, w, Bs, hr, H.step i w Bs hr ▸ h⟩
  · rintro ⟨i, w, Bs, hr, h⟩; exact ⟨i, w, Bs, hr, (H.step i w Bs hr).trans h⟩

theorem Along.stays (F : P2139.Fair S) (i : ℕ) {s s'} (hs : S.rel s s') : Stays x T c a i s ↔ Stays y T d a i s' := by
  unfold Stays
  rw [← H.cuts, F.sides H.disks hs]
  refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj => forall_congr' fun _ => ?_
  obtain ⟨e, e', z, z', h1, h2, -, -, h3⟩ := H.same j hj
  constructor
  · intro h f hf
    cases h2.symm.trans hf
    exact (F.sides h3.after hs).1 (h e h1)
  · intro h f hf
    cases h1.symm.trans hf
    exact (F.sides h3.after hs).2 (h e' h2)

/-- **One level of the table.** -/
theorem Along.at (F : P2139.Fair S) (n : ℕ)
    (kid : ∀ i w Bs j e e', (a ++ [i],w,Bs) ∈ T → stepOf x c w = some j → (callerTrace x c)[j]? = some e → (callerTrace y d)[j]? = some e' →
      ∀ {s s'}, S.rel s s' → ∀ B, At x T n (detachedCaller x c e) (a ++ [i]) s B ↔ At y T n (detachedCaller y d e') (a ++ [i]) s' B)
    {s s'} (hs : S.rel s s') (B : RationalBall) : At x T (n+1) c a s B ↔ At y T (n+1) d a s' B := by
  unfold At
  rw [← H.cuts]
  simp only [H.stays F _ hs]
  refine exists_congr fun w => exists_congr fun Bs => and_congr_right fun _ => or_congr Iff.rfl (or_congr ?_ ?_)
  · refine exists_congr fun j => and_congr_right fun hj => and_congr_right fun _ => and_congr_right fun _ => ?_
    obtain ⟨e, e', z, z', h1, h2, h3, h4, h5⟩ := H.same j hj
    simp only [h1, h2, h3, h4, Option.some.injEq, forall_eq', exists_eq_left']
    rw [F.sides h5.disk hs, h5.glued F hs]
  refine exists_congr fun i => exists_congr fun w' => exists_congr fun Bs' => exists_congr fun j => ?_
  constructor
  · rintro ⟨z₀, e₀, r, h1, h2, h3, h4, h5, h6⟩
    obtain ⟨e, e', z, z', q1, q2, q3, q4, q5⟩ := H.same j ⟨i, w', Bs', h1, h2⟩
    cases q3.symm.trans h3
    cases q1.symm.trans h4
    have hm : r ∈ e₀.child.sides := by rcases h5 with ⟨rfl, h5⟩ | h5; exacts [h5, h5.1]
    obtain ⟨r', -, hr⟩ := P2139.rel_left q5.child hm
    refine ⟨z', e', r', h1, H.step i w' Bs' h1 ▸ h2, q4, q2, ?_, (kid i w' Bs' j e₀ e' h1 h2 q1 q2 hr B).1 h6⟩
    rcases h5 with ⟨rfl, h5⟩ | h5
    · obtain rfl := F.uniq hr hs
      exact .inl ⟨rfl, (F.sides q5.child hs).1 h5⟩
    · exact .inr ((q5.mate F hs hr).1 h5)
  · rintro ⟨z₀, e₀, r', h1, h2, h3, h4, h5, h6⟩
    rw [← H.step i w' Bs' h1] at h2
    obtain ⟨e, e', z, z', q1, q2, q3, q4, q5⟩ := H.same j ⟨i, w', Bs', h1, h2⟩
    cases q4.symm.trans h3
    cases q2.symm.trans h4
    have hm : r' ∈ e₀.child.sides := by rcases h5 with ⟨rfl, h5⟩ | h5; exacts [h5, h5.1]
    obtain ⟨r, -, hr⟩ := P2139.rel_right q5.child hm
    refine ⟨z, e, r, h1, h2, q3, q1, ?_, (kid i w' Bs' j e e₀ h1 h2 q1 q2 hr B).2 h6⟩
    rcases h5 with ⟨rfl, h5⟩ | h5
    · obtain rfl := F.uniq' hr hs
      exact .inl ⟨rfl, (F.sides q5.child hs).2 h5⟩
    · exact .inr ((q5.mate F hs hr).2 h5)
end

/-- First indices in lists which agree up to an index with the property. -/
theorem findIdx_upto {α β : Type*} {p : α → Bool} {q : β → Bool} {A : List α} {B : List β} {n : ℕ} (hn : A.findIdx? p = some n)
    (h : ∀ i ≤ n, ∀ a, A[i]? = some a → ∃ b, B[i]? = some b ∧ p a = q b) : B.findIdx? q = some n := by
  obtain ⟨h1, h2, h3⟩ := List.findIdx?_eq_some_iff_getElem.1 hn
  obtain ⟨b, hb, hpb⟩ := h n le_rfl _ (List.getElem?_eq_getElem h1)
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hb
  refine List.findIdx?_eq_some_iff_getElem.2 ⟨hlt, hpb ▸ h2, fun j hj => ?_⟩
  obtain ⟨b', hb', hpb'⟩ := h j hj.le _ (List.getElem?_eq_getElem (by omega))
  obtain ⟨hlt', rfl⟩ := List.getElem?_eq_some_iff.1 hb'
  rw [← hpb']; exact h3 j hj

/-- **Near targets and long sides up to the births** give agreement at the births. -/
theorem along_of (S : Across x y) {t t' : ℕ} (hc : Ready x c t) (hd : Ready y d t') (hD : DiskRel S.rel c.disk d.disk)
    (hb : d.disk.blue = (tw ^^ c.disk.blue)) {T : Table} {a : S12.Address}
    (hh : ∀ i w Bs, (a ++ [i],w,Bs) ∈ T → ∃ j, stepOf x c w = some j ∧ (d.disk.boundary.idxOf t' ≠ c.disk.boundary.idxOf t → ∀ n ≤ j + 1,
      heightOf (c.disk.boundary.idxOf t) (d.disk.boundary.idxOf t') <
        (P661.callerSides x c n).get (sideOf (c.disk.boundary.idxOf t) (d.disk.boundary.idxOf t')))) :
    Along S tw T a c d := by
  have key : ∀ i w Bs, (a ++ [i],w,Bs) ∈ T → ∀ j, stepOf x c w = some j → ∀ i ≤ j, ∀ e, (callerTrace x c)[i]? = some e →
      ∃ a' z z', (callerTrace y d)[i]? = some a' ∧ stateAt x c i = some z ∧ stateAt y d i = some z' ∧ Same S tw z e z' a' := by
    intro i w Bs hr j hj
    obtain ⟨j', h3, h4⟩ := hh i w Bs hr
    cases hj.symm.trans h3
    obtain ⟨h5, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hj
    exact fun n hn => caller_same S hc hd hD hb (N := j + 1) h4 n (by omega)
  have hper : d.disk.filling.1 = c.disk.filling.1 := (congrArg Sigma.fst hD.choose).symm
  refine ⟨hD, fun i w Bs hr => ?_, ?_⟩
  · obtain ⟨j, hj, -⟩ := hh i w Bs hr
    rw [hj]
    refine (findIdx_upto (q := fun e : PeelEvent (ST1.representative y.1.1) => decide ((w.1 : ℝ) * d.disk.filling.1 < e.child.filling.1 ∧
      (e.child.filling.1 : ℝ) < w.2 * d.disk.filling.1)) hj fun n hn e he => ?_).symm
    obtain ⟨e', _, _, h3, -, -, h4⟩ := key i w Bs hr j hj n hn e he
    refine ⟨e', h3, ?_⟩
    rw [hper, show e'.child.filling.1 = e.child.filling.1 from (congrArg Sigma.fst h4.child.choose).symm]
  · rintro j ⟨i, w, Bs, hr, hj⟩
    obtain ⟨h5, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hj
    obtain ⟨e', z, z', h3, h4, h5, h6⟩ := key i w Bs hr j hj j le_rfl _ (List.getElem?_eq_getElem h5)
    exact ⟨_, e', z, z', List.getElem?_eq_getElem _, h3, h4, h5, h6⟩

end CriticalFK.P2140
