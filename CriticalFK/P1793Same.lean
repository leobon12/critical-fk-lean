import CriticalFK.P1793Source
import CriticalFK.P1793Rim
import CriticalFK.P1804Wrap

/-! P1793, second half of `Gap10`: the slot of a row which is on no rim at or above its consumer was made by a sweep or by the outer side of a slice
of the same caller. Its distance there and its distance at the consumer differ by the change of the length of the side (`second_half`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1793
open I01 S08 P872 P873 P1649 P1514 P866
open P865 (pieces_get pieceAt request_eq fine_of firstAt firstAt_eq isRing ring_jump adm_of Occurs)
open P1514 (lastAt lastAt_eq)
open P1804 (st sp)

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n : S12.Address} {l u h i v b y : ℕ} {r : MosaicRequest}
  {c : FiniteChartCode} {q : Row}

/-- The slots of a frame which starts at the place 0 of the boundary. -/
theorem frame_zero {B : List ℕ} {S T : ℕ} (hB : 0 < B.length) :
    (∀ w ∈ (frameAt B S T).active :: (frameAt B S T).left.reverse ++ [(frameAt B S T).target], w ∈ B) ∧ ∀ w b, (w, b) ∈ sideLabels (frameAt B S T) .right → w ∈ B := by
  have hx : ∀ w, w ∈ B.rotate (T % B.length) → w ∈ B := fun w h => List.mem_rotate.1 h
  have get : ∀ i, (i < (B.rotate (T % B.length)).length) → (B.rotate (T % B.length))[i]?.getD 0 ∈ B := fun i h => by
    rw [List.getElem?_eq_getElem h]; exact hx _ (List.getElem_mem h)
  have ha : (frameAt B S T).active ∈ B := get _ (by rw [List.length_rotate]; exact Nat.mod_lt _ hB)
  refine ⟨fun w hw => ?_, fun w b hw => ?_⟩
  · simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_reverse, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | hw | rfl
    · exact ha
    · simp only [frameAt, List.mem_reverse] at hw
      exact hx _ (List.mem_of_mem_drop hw)
    · exact get _ (by rw [List.length_rotate]; exact hB)
  · rcases mem_sideLabels.1 hw with ⟨-, rfl⟩ | ⟨g, -, h2⟩
    · exact ha
    · exact hx _ (List.mem_of_mem_take (List.mem_of_mem_drop (List.mem_of_getElem? h2)))

/-- A terminal at `.start` reads slots of the rim. -/
theorem start_rim (hx : c.Realized x P m) (hi : (reqs c)[i]? = some (.terminal n .start)) (hy : y = 0 ∨ y = 1)
    (hv : (v, b) ∈ chartInterface x P c.key.requests m (i, false, y)) : v ∈ rim x n := by
  have hV := (adm_of hx.1).valid i _ hi
  obtain ⟨d, hd⟩ := P865.caller_of hV (by rintro ⟨_, _, h⟩; cases h)
  have hz := P874.requestState_zero hd
  rw [show rim x n = d.disk.boundary from P1804.rim_eq hd]
  rw [stop_ports (x := x) (P := P) hi y hz] at hv
  by_cases hB : 0 < d.disk.boundary.length
  swap
  · obtain ⟨w, hw, hp⟩ := (adm_of hx.1).alive i n .start hi
    cases hz.symm.trans hw
    exact (hB (by rw [P656.boundary_length]; exact hp)).elim
  obtain ⟨h1, h2⟩ := frame_zero (S := d.sourceIndex) (T := d.disk.boundary.idxOf ((d.target x.2.1).getD d.active)) hB
  rcases hy with rfl | rfl
  · split_ifs at hv with h0
    · exact List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.1 hv)
    · exact h1 _ (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.1 hv))
  · split_ifs at hv with h0
    · simp at hv
    · exact h2 _ _ hv

/-- `1` on the left, `-1` on the right. -/
def sn (s : F14.Side) : ℤ := if s = .left then 1 else -1

/-- **One sample: the maker.** -/
theorem source_read (hq : q.In c) (hx : c.Realized x P m) (hoff : ∀ a, a <+: q.address c → OffRim c q a) :
    ∃ rs, (reqs c)[q.source.1]? = some rs ∧ rs.address = q.address c ∧ moves rs = true ∧
      ((reqs c)[q.consumer.1]? ≠ some (.terminal (q.address c) .start)) ∧
      let u := lastAt x P m (reqs c) q.source.1
      let v := slot c q x P m
      u ≤ firstAt x P m (reqs c) q.consumer.1 ∧ (∃ z, mosaicState x (q.address c) u = some z) ∧ ¬ IsT x (q.address c) u v ∧
      ((isRing rs = false ∧ Dep x (q.address c) u (sd q.source.2.2) (sn (sd q.source.2.2) * sourcePos c q x P m) v) ∨
        (isRing rs = true ∧ ∃ e, jumpEvent c x P m q.source.1 = some e ∧ Dep x (q.address c) u e.step.side
          (((if e.step.side = .left then st x P m (reqs c) q.source.1 else sp x P m (reqs c) q.source.1 : ℕ) : ℤ) - 1 + sn e.step.side * sourcePos c q x P m) v)) := by
  have A := adm_of hx.1
  obtain ⟨r, hr, ha, -, hy, hcv⟩ := row_consumer hq hx
  obtain ⟨hsv, -, ho, hy', -⟩ := P1804.row_slot hq hx
  obtain ⟨rs, hrs⟩ := P1804.source_req hq hx
  have hoff : ∀ a, a <+: q.address c → slot c q x P m ∉ rim x a := fun a h => hoff a h x P m hx
  have hstart : (reqs c)[q.consumer.1]? ≠ some (.terminal (q.address c) .start) := fun h =>
    hoff _ List.prefix_rfl (start_rim hx h hy hcv)
  have h0 : ∀ a, r ≠ .terminal a .start := by
    rintro a rfl
    exact hstart (by rw [hr, ← ha]; rfl)
  obtain ⟨H, -, -, hB, -⟩ := consumer_read hq hx hr h0 (hd := _) Iff.rfl
  rw [ha] at H hB
  obtain ⟨r1, hr1, hnc, -⟩ := P1804.consumer_req hq hx
  obtain rfl := Option.some.inj (hr.symm.trans hr1)
  have hocc : Occurs (reqs c) (q.address c) := ha ▸ P1514.occurs_of hr hnc
  have hport : q.source = (q.source.1, true, q.source.2.2) := by rw [← ho]
  rw [hport] at hsv
  -- the order of the two operations
  have order : ∀ {z}, rs.address = q.address c → moves rs = true → ¬ IsCentral rs → (∀ a t, rs ≠ .terminal a t) →
      mosaicState x (q.address c) (firstAt x P m (reqs c) q.source.1) = some z → slot c q x P m ∉ z.disk.boundary →
      Bd x (q.address c) (lastAt x P m (reqs c) q.source.1) (slot c q x P m) →
      firstAt x P m (reqs c) q.source.1 ≤ lastAt x P m (reqs c) q.source.1 → lastAt x P m (reqs c) q.source.1 ≤ firstAt x P m (reqs c) q.consumer.1 := by
    intro z h1 h2 hnc' h2'' hz hnew hu hfu
    by_contra hlt
    have hlt := not_le.1 hlt
    have hf : firstAt x P m (reqs c) q.source.1 < firstAt x P m (reqs c) q.consumer.1 := by
      by_contra h
      obtain ⟨z', hz', hb⟩ := hB.mid H (not_lt.1 h) hfu hu
      cases hz.symm.trans hz'
      exact hnew hb
    have hne : q.source.1 ≠ q.consumer.1 := fun h => by rw [h] at hf; omega
    have hs := A.separate _ rs _ r hrs hr hne
    have hrv := (A.valid _ _ hr)
    have hrlt : firstAt x P m (reqs c) q.consumer.1 ≤ lastAt x P m (reqs c) q.consumer.1 := by
      by_cases hk : r.isSweep = true ∨ r.isJump = true
      · exact (P1803.moves_lt A ⟨hr, rfl, hk⟩).le
      · obtain ⟨a, t, rfl⟩ : ∃ a t, r = .terminal a t := by
          cases r with
          | central t u => exact (hnc ⟨t, u, rfl⟩).elim
          | fresh a => rw [P1647.interface_eq x P hr] at hcv; simp [MosaicPiece.inputs, request_eq] at hcv
          | terminal a t => exact ⟨a, t, rfl⟩
          | _ => simp [MosaicRequest.isSweep, MosaicRequest.isJump] at hk
        rw [firstAt_eq hr, lastAt_eq hr]; exact le_rfl
    rw [firstAt_eq hrs, firstAt_eq hr] at hf
    rw [firstAt_eq hr, lastAt_eq hrs] at hlt
    rw [firstAt_eq hr, lastAt_eq hr] at hrlt
    have hadr := h1.trans ha.symm
    unfold MosaicPiece.Separate at hs
    rw [request_eq, request_eq] at hs
    generalize readMosaicPiece x P (reqs c) m q.source.1 rs = p1 at *
    generalize readMosaicPiece x P (reqs c) m q.consumer.1 r = p2 at *
    have fin : (rs.address = r.address → p1.last ≤ p2.first ∨ p2.last ≤ p1.first ∨ (rs.isJump = true ∧ r.isJump = true ∧ p1.first = p2.first ∧
        (p1.outerStop ≤ p2.outerStart ∨ p2.outerStop ≤ p1.outerStart))) → False := fun h => by
      rcases h hadr with h | h | ⟨-, -, h, -⟩ <;> omega
    cases rs with
    | central t u => exact hnc' ⟨t, u, rfl⟩
    | fresh a => cases h2
    | terminal a t => exact h2'' a t rfl
    | _ =>
      cases r with
      | central t u => exact hnc ⟨t, u, rfl⟩
      | fresh a => rw [P1647.interface_eq x P hr] at hcv; simp [MosaicPiece.inputs, request_eq] at hcv
      | terminal a t => have := hs hadr; omega
      | _ => exact fin hs
  refine ⟨rs, hrs, ?_⟩
  by_cases hring : isRing rs = true
  · have hju := (ring_jump hring).1
    have hnc' := (ring_jump hring).2
    have hocc' : Occurs (reqs c) rs.address := P1514.occurs_of hrs hnc'
    have hmv : moves rs = true := P1803.moves_of (.inr hju)
    obtain ⟨-, -, -, -, -, -, -, -, hl⟩ := P1683.jump_data A hrs rfl hju
    rcases hy' with hy' | hy'
    · rw [hy'] at hsv
      obtain ⟨H', z, e, s, runs, h1, h2, h3, h4, h5, h6, h7, h8⟩ := outer_dep hrs hring (A.valid _ _ hrs) hsv
      have hadr := source_same A hocc hocc' H H' hB hoff h1 h5 h6 (Nat.le_succ _)
      obtain ⟨e', k1, -, k3⟩ := P1804.jump_event hx hrs hju
      cases h2.symm.trans k3
      have hside : e.step.side = s := by rw [h4]; rfl
      refine ⟨hadr, hmv, hstart, ?_, ?_, ?_, .inr ⟨hring, e, k1, ?_⟩⟩
      · exact order hadr hmv hnc' (by rintro a t rfl; cases hring) (hadr ▸ h1) h5 (by rw [hl, ← hadr]; exact h6) (by rw [hl]; exact Nat.le_succ _)
      · rw [hl, ← hadr]; exact ⟨_, h3⟩
      · rw [hl, ← hadr]; exact h7
      · rw [hl, ← hadr, hside]
        refine cast (congrArg (fun t => Dep x rs.address _ s t _) ?_) h8
        have hsp : sourcePos c q x P m = (wit c q x P m).1.2 := by simp [sourcePos, sgn, hy']
        rw [hsp]
        cases s <;> simp only [sn, reduceCtorEq, ite_true, ite_false] <;> ring
    · exfalso
      rw [hy'] at hsv
      obtain ⟨z, e, s, runs, h1, -, h3, h4, h5, -, h7, -⟩ := P1648.face_read hrs hring (A.valid _ _ hrs)
      rw [h7] at hsv
      have hm : slot c q x P m ∈ e.child.boundary := by
        have hR : e.child.boundary.length = runs.sum := by rw [P656.boundary_length, (P865.child_size h1.2).2 s runs h3]
        have hle := (P1648.inner_mono (facePanel x.2.1 z e) h5).trans ((P1646.Gap5_of.2 _ _ _ z e s runs h1.1 h1.2 h3).2.1).le
        exact List.mem_of_getElem? (P1804.arc_entry hsv fun o g1 g2 => by
          rw [hR]; exact Nat.mod_lt _ (by split_ifs at g2 <;> omega)).2
      obtain ⟨c1, hc1⟩ := (alive_step h1.2).1
      obtain ⟨z', hz', hpe, -⟩ := step_data hc1 h1.2
      cases h1.1.symm.trans hz'
      exact inner_no A hocc hocc' H hB hoff h1.1 h1.2 (P961.face_child_new hpe (P799.oldBoundary_of_subset hpe.1.1 fun t ht => ht) h3 _ hm) hm
  · have hring : isRing rs = false := by simpa using hring
    cases rs with
    | bridge a ε => rw [P1647.interface_eq x P hrs] at hsv; simp [MosaicPiece.outputs, request_eq] at hsv
    | fresh a => rw [P1647.interface_eq x P hrs] at hsv; simp [MosaicPiece.outputs, request_eq] at hsv
    | terminal a t => rw [P1647.interface_eq x P hrs] at hsv; simp [MosaicPiece.outputs, request_eq] at hsv
    | face a ε => cases hring
    | chunk a ε t u => cases hring
    | central t u =>
      exfalso
      obtain ⟨g1, g2⟩ := central_no H hB hoff
      obtain ⟨d, hd⟩ := H.1
      obtain ⟨pair, hp⟩ := P865.cut_of hd
      obtain ⟨h1, h2, h3, h4, -⟩ := P1648.central_read hrs (A.valid _ _ hrs) hp
      rw [(P1804.root_caller hp).1] at g1
      rw [(P1804.root_caller hp).2] at g2
      rcases hy' with hy' | hy'
      · rw [hy', h3] at hsv
        exact g1 (List.mem_of_getElem? (P1804.arc_entry hsv fun r _ h => by
          rw [P656.boundary_length, (P874.central_split x hp).2.1]; exact h.trans_le h2).2)
      · rw [hy', h4] at hsv
        have hb := (P1646.Gap5_of.1 x pair hp).2 (by omega)
        have hw := hb ▸ P1648.inner_mono (centralPanel x) h2
        exact g2 (List.mem_of_getElem? (P1804.arc_entry hsv fun r _ h => by
          rw [P656.boundary_length, (P874.central_split x hp).2.2.1]; exact Nat.mod_lt _ (by omega)).2)
    | sweep a t u =>
      obtain ⟨H', z, w, s1, s2, s3, s4, h5, h6, -⟩ := P1804.sweep_slot hrs (A.valid _ _ hrs) hy' hsv
      have hadr : a = q.address c := source_same A hocc (P1514.occurs_of hrs (by rintro ⟨_, _, h⟩; cases h)) H H' hB hoff s1 h5 ⟨_, s2, h6⟩ s4
      rw [← firstAt_eq hrs] at s1 s4
      rw [← lastAt_eq hrs] at s2 s4
      refine ⟨hadr, rfl, hstart, order hadr rfl (by rintro ⟨_, _, h⟩; cases h) (by simp) (hadr ▸ s1) h5 ⟨_, hadr ▸ s2, h6⟩ s4, ⟨_, hadr ▸ s2⟩, ?_⟩
      have hm : (slot c q x P m, (wit c q x P m).1.2) ∈ sideLabels w.frame (sd q.source.2.2) := by
        rw [firstAt_eq hrs] at s1
        rw [P1647.interface_eq x P hrs] at hsv
        have ho : (readMosaicPiece x P (reqs c) m q.source.1 (.sweep a t u)).outputs = w.freshSides z.disk.boundary := by
          simp only [MosaicPiece.outputs, request_eq, show (readMosaicPiece x P (reqs c) m q.source.1 (.sweep a t u)).before = some z from s1, s3]
        rw [ite_eq_left rfl, ho] at hsv
        exact (fresh_mem hy' hsv).1
      refine ⟨labels_target H (hadr ▸ s2) hm, .inl ⟨rfl, ?_⟩⟩
      have := labels_dep (hadr ▸ s2) hm
      refine cast (congrArg (fun t => Dep x (q.address c) _ _ t _) ?_) this
      rcases hy' with h | h <;> simp [sourcePos, sgn, h, sn, sd]

/-- Beginning and end of a slice of a ring are affine. -/
theorem slice_affine (hS : Steady c) (hi : (reqs c)[i]? = some r) (hr : isRing r = true) :
    AffineOn c (fun x P m => (st x P m (reqs c) i : ℤ)) ∧ AffineOn c fun x P m => (sp x P m (reqs c) i : ℤ) := by
  by_cases hex : ∃ x P m, c.Realized x P m
  swap
  · exact ⟨.empty (fun x P m h => hex ⟨x, P, m, h⟩) _, .empty (fun x P m h => hex ⟨x, P, m, h⟩) _⟩
  obtain ⟨x0, P0, m0, hx0⟩ := hex
  have hmem := P865.mem_rings.2 ⟨r, hi, hr, rfl⟩
  obtain ⟨S, _, hSc, -, h⟩ := P1804.ring_place hS hmem hx0
  have data : ∀ x P m, c.Realized x P m → (st x P m (reqs c) i : ℤ) = ∑ j ∈ S, P865.outerAt x P m (reqs c) j ∧ st x P m (reqs c) i < sp x P m (reqs c) i := by
    intro x P m hx
    obtain ⟨-, e, -, s, runs, -, he, -, -, -, hs, hlt, -⟩ := P865.ring_read hr ((adm_of hx.1).valid i r hi)
    rw [← firstAt_eq hi] at he
    exact ⟨(h x P m hx e s runs he hs).1, by rw [P1804.st_eq hi, P1804.sp_eq hi]; exact hlt⟩
  have h1 : AffineOn c (fun x P m => (st x P m (reqs c) i : ℤ)) := (AffineOn.sum S (fun j x P m => P865.outerAt x P m (reqs c) j) fun j hj => by
    obtain ⟨r', h1, h2⟩ := hSc j hj; exact P865.aff_outer h1 h2).congr fun x P m hx => (data x P m hx).1
  refine ⟨h1, (h1.add (P865.aff_outer hi (P865.chunk_of_ring hr))).congr fun x P m hx => ?_⟩
  rw [P1804.outer_diff hi (data x P m hx).2]; ring

/-- **Second half of `Gap10`.** -/
theorem second_half (hS : Steady c) (hLi : Lifts c) (hL : Ledger c) (hq : q.In c) (hoff : ∀ a, a <+: q.address c → OffRim c q a) :
    AffineOn c fun x P m => consumerPos c q x P m - sourcePos c q x P m := by
  by_cases hex : ∃ x P m, c.Realized x P m
  swap
  · exact .empty (fun x P m h => hex ⟨x, P, m, h⟩) _
  obtain ⟨x0, P0, m0, hx0⟩ := hex
  obtain ⟨r, hr, ha, h1, hy, hcv⟩ := row_consumer hq hx0
  obtain ⟨rs, hrs, has, hms, hstart, -, -, -, hkind⟩ := source_read hq hx0 hoff
  have h0 : ∀ a, r ≠ .terminal a .start := by
    rintro a rfl
    exact hstart (by rw [hr, ← ha]; rfl)
  have hmv : moves r = true := by
    cases r with
    | central a b => rw [P1647.interface_eq x0 P0 hr] at hcv; simp [MosaicPiece.inputs, request_eq] at hcv
    | fresh a => rw [P1647.interface_eq x0 P0 hr] at hcv; simp [MosaicPiece.inputs, request_eq] at hcv
    | _ => rfl
  set hd : Prop := ((chartInterface x0 P0 c.key.requests m0 q.consumer).head?).map Prod.fst = some (slot c q x0 P0 m0) with hhd
  -- side and offset of the maker
  obtain ⟨σ, α, hα, hread⟩ : ∃ (σ : F14.Side) (α : Obs), AffineOn c α ∧ ∀ x P m, c.Realized x P m →
      Dep x (q.address c) (lastAt x P m (reqs c) q.source.1) σ (α x P m + sn σ * sourcePos c q x P m) (slot c q x P m) := by
    rcases hkind with ⟨k1, -⟩ | ⟨k1, e0, k2, -⟩
    · refine ⟨sd q.source.2.2, fun _ _ _ => 0, .const 0, fun x P m hx => ?_⟩
      obtain ⟨rs', h1, -, -, -, -, -, -, h2 | h2⟩ := source_read hq hx hoff
      · rw [zero_add]; exact h2.2
      · obtain rfl := Option.some.inj (hrs.symm.trans h1)
        rw [k1] at h2; cases h2.1
    · obtain ⟨g1, g2⟩ := slice_affine hS hrs k1
      refine ⟨e0.step.side, fun x P m => ((if e0.step.side = .left then st x P m (reqs c) q.source.1 else sp x P m (reqs c) q.source.1 : ℕ) : ℤ) - 1,
        AffineOn.sub ?_ (.const 1), fun x P m hx => ?_⟩
      · split_ifs
        · exact g1
        · exact g2
      · obtain ⟨rs', h1, -, -, -, -, -, -, h2 | ⟨-, e, h2, h3⟩⟩ := source_read hq hx hoff
        · obtain rfl := Option.some.inj (hrs.symm.trans h1)
          rw [k1] at h2; cases h2.1
        · have := (hS.1 _ _ _ _ _ _ hx0 hx).side _ _ hrs (ring_jump k1).1
          rw [k2, h2] at this
          have hs : e0.step.side = e.step.side := by simpa using this
          rw [hs]; exact h3
  have hD : AffineOn c fun x P m => (P965.sideLen x (q.address c) (firstAt x P m (reqs c) q.consumer.1) σ : ℤ) -
      P965.sideLen x (q.address c) (lastAt x P m (reqs c) q.source.1) σ := by
    refine ((grow_affine hL hr hmv σ).sub (hL.after _ _ σ hrs hms)).congr fun x P m hx => ?_
    rw [(P1803.ends (adm_of hx.1) hrs hms).2, side_cast, side_cast, has, ← ha]
    simp only [grow]; ring
  have key : ∀ x P m, c.Realized x P m → consumerPos c q x P m - sourcePos c q x P m =
      sn σ * (((P965.sideLen x (q.address c) (firstAt x P m (reqs c) q.consumer.1) σ : ℤ) -
        P965.sideLen x (q.address c) (lastAt x P m (reqs c) q.source.1) σ) + α x P m) - sgn q.consumer.2.2 * lack c q r hd x P m := by
    intro x P m hx
    obtain ⟨-, -, -, -, -, k1, k2, k3, -⟩ := source_read hq hx hoff
    obtain ⟨H, g2, -, g4, g5⟩ := consumer_read hq hx hr h0 (hd := hd) (hLi q hq _ _ _ _ _ _ hx0 hx).head
    rw [ha] at H g2 g4 g5
    have h2 := dep_move H k1 g2 (hread x P m hx) g4
    have hT : ¬ IsT x (q.address c) (firstAt x P m (reqs c) q.consumer.1) (slot c q x P m) := fun h => k3 ((isT_iff H k2 g2).2 h)
    have hcp : consumerPos c q x P m = sgn q.consumer.2.2 * (wit c q x P m).2.2 := rfl
    rw [hcp]
    generalize sourcePos c q x P m = a at *
    generalize lack c q r hd x P m = δ at *
    generalize α x P m = α0 at *
    rcases hy with hy | hy <;> rw [hy] at g5 ⊢ <;> cases σ
    · have := g5.uniq H h2
      simp only [sn, sgn, ite_true] at this ⊢; linarith
    · obtain ⟨h3, h4⟩ := dep_both H g5 h2 hT
      simp only [sn, sgn, ite_true, reduceCtorEq, ite_false] at h4 ⊢; linarith
    · obtain ⟨h3, h4⟩ := dep_both H h2 g5 hT
      simp only [sn, sgn, ite_true, one_ne_zero, ite_false] at h3 ⊢; linarith
    · have := g5.uniq H h2
      simp only [sn, sgn, one_ne_zero, reduceCtorEq, ite_false] at this ⊢; linarith
  exact (((hD.add hα).sgn (if σ = .left then 0 else 1)).sub ((lack_affine hL hr hd).sgn q.consumer.2.2)).congr fun x P m hx => (key x P m hx).trans (by cases σ <;> rfl)

end CriticalFK.P1793
