import CriticalFK.P2200Twin
import CriticalFK.P2221
import CriticalFK.P1997Final

/-! P2200, one surface, one chart, one passage of a block (`pass_of`): the caller and the two times of the passage, its interfaces (`Ports`; the proof of `P2221.sweeps_of` once more, with the caller read from `P1819.sweep_cuts` instead of a part of an exploration, and with
the positions which are taken), its duration and side path in the limit of the chart, and the entries of the block as children cut off in its passages (`Win`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2200
open S08 I01 P2178 P2199 P2221
open P1153 (path G)
open P1311 (fs sd cd)
open P2036 (nd)
open P598 (nodeAt sideOf perimOf lifeOf kid core BornAt below')
open P1996 (Spot)
open P1997 (Placed)
open P2177 (Site start_sides)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

/-- Positions in the list of one side are different. -/
theorem side_nodup (b : SlotFrame) (s : F14.Side) (f : ℕ × ℕ → Bool) : (((sideLabels b s).filter f).map Prod.snd).Nodup := by
  refine ((List.filter_sublist).map Prod.snd).nodup ?_
  unfold sideLabels
  rw [List.zipIdx_map_snd]
  exact List.nodup_range'

/-- `P2221.shown_of` with the positions which are taken: M j is the length of the side, the slots below N j + 1 are there. -/
theorem taken_of {ω : Ω} {F : ℕ → List (ℕ × ℕ)} {S : ℕ → ℕ → ℕ → Prop} {N : ℕ → ℝ} {L : ℝ} (hP : Tendsto x.primary.scale atTop atTop) (hN : Tendsto (fun j => N j / x.primary.scale j) atTop (𝓝 L)) (hF : Shown x F S L)
    (h1 : ∀ᶠ j in atTop, ∀ n : ℕ, (n : ℝ) ≤ N j → ∃ ℓ, S j n ℓ) (h2 : ∀ᶠ j in atTop, ((F j).map Prod.snd).Nodup) : Taken x.primary.scale F L := by
  have := ω
  refine ⟨fun ψ hψ => ?_, h2⟩
  filter_upwards [hF.2 ψ hψ, h1, hN.eventually_const_lt hψ, hP.eventually_gt_atTop 0] with j k1 k2 k3 k4 n h0 hn
  rw [lt_div_iff₀ k4] at k3
  obtain ⟨ℓ, hℓ⟩ := k2 n (hn.trans k3.le)
  exact ⟨_, (k1 n ℓ hn).2 h0 hℓ, rfl⟩

/-- A side of the length M has the slots up to M. -/
theorem slot_ex {ω : Ω} {a : S12.Address} {j K : ℕ} {z} (hz : requestState (x.primary.finite j ω) a K = some z) (k : Fin 2) {n : ℕ} (hn : n ≤ sd (fs (x.primary.finite j ω) a K) k) (hl : (z.frame.sideList (sideName k)).length = sd (fs (x.primary.finite j ω) a K) k) :
    ∃ ℓ, SlotAt x ω j a K k n ℓ := by
  have h : n < (z.frame.active :: (z.frame.sideList (sideName k)).reverse).length := by simp; omega
  exact ⟨_, z, hz, label_iff.2 (List.getElem?_eq_getElem h)⟩

/-- **The interfaces of one passage.** -/
theorem ports_of {ω : Ω} {u : MosaicMarks} (S : Site x ω u) {c : FiniteChartCode} (hc : ∀ᶠ j in atTop, c.Realized (x.primary.finite j ω) (x.primary.scale j) u) {i : ℕ} {A a : S12.Address} {τ τ' : MosaicTime}
    (hr : (mosaicRequests c.key.requests)[i]? = some (.sweep A τ τ')) (hf : P873.Follows x.primary ω A a) {s t : ℝ≥0} (hst : s < t)
    (q1 : P966.StartAt x.primary ω a (nd (surfaceInput x ω) a) (fun j => requestStep (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests c.key.requests) u A τ) s)
    (q2 : P966.StopAt x.primary ω a (nd (surfaceInput x ω) a) (fun j => requestStep (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests c.key.requests) u A τ') t) :
    Ports x ω a s t (nd (surfaceInput x ω) a) fun o k => P2025.face x c (ω,u) (i,o,(k : ℕ)) := by
  have hl : P1311.Legal x.primary ω u c.key.requests := hc.mono fun j hj => hj.1.2.1
  have g := S.mark
  have w := S.node a
  have hP := g.base.scale
  set f := fun j => requestStep (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests c.key.requests) u A τ with hfd
  set h := fun j => requestStep (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests c.key.requests) u A τ' with hhd
  have hV : ∀ᶠ j in atTop, f j < h j ∧ h j ≤ (mosaicTrace (x.primary.finite j ω) A).length := (hl.at hr).mono fun j hj => by
    have h4 : f j < h j := hj.2.2.2.2.2.1
    have h5 : (((mosaicTrace (x.primary.finite j ω) A).drop (f j)).take (h j - f j)).length = h j - f j := hj.2.2.2.2.2.2
    rw [List.length_take, List.length_drop] at h5
    exact ⟨h4, by omega⟩
  refine ⟨f, h, start_stop g.base w q1, stop_stop g.base w q2, fun k => ?_⟩
  obtain ⟨M, M0, hM, lim⟩ := low_limit g.base w q1 q2 hst (hV.mono fun j hj => hj.1.le) k
  have side1 := start_sides S q1 k
  have side2 := stop_sides g w q2 k
  have fin : ∀ᶠ j in atTop, ∃ z z', requestState (x.primary.finite j ω) a (f j) = some z ∧ requestState (x.primary.finite j ω) a (h j) = some z' ∧
      (z.frame.sideList (sideName k)).length = sd (fs (x.primary.finite j ω) a (f j)) k ∧ (z'.frame.sideList (sideName k)).length = sd (fs (x.primary.finite j ω) a (h j)) k ∧
      (∃ T ≤ 1, least (x.primary.finite j ω) a (f j) (h j) k ≤ sd (fs (x.primary.finite j ω) a (f j)) k ∧
        P1649.Reads ((z.frame.active :: (z.frame.sideList (sideName k)).reverse).filter fun a => decide (a ∉ z'.disk.boundary)) (0 : ℕ)
          ((sd (fs (x.primary.finite j ω) a (f j)) k + 1 - (least (x.primary.finite j ω) a (f j) (h j) k + T) : ℕ) : ℤ) (P1649.Dep (x.primary.finite j ω) A (f j) (sideName k))) ∧
      (∃ T ≤ 1, least (x.primary.finite j ω) a (f j) (h j) k ≤ sd (fs (x.primary.finite j ω) a (h j)) k ∧
        P1649.Reads ((z'.frame.active :: (z'.frame.sideList (sideName k)).reverse).filter fun a => decide (a ∉ z.disk.boundary)) (T : ℕ)
          ((sd (fs (x.primary.finite j ω) a (h j)) k + 1 - least (x.primary.finite j ω) a (f j) (h j) k : ℕ) : ℤ) (P1649.Dep (x.primary.finite j ω) A (h j) (sideName k))) ∧
      P2025.face x c (ω,u) (i,false,(k : ℕ)) j = (sideLabels z.frame (sideName k)).filter (fun a => a.1 ∉ z'.disk.boundary) ∧
      P2025.face x c (ω,u) (i,true,(k : ℕ)) j = (sideLabels z'.frame (sideName k)).filter (fun a => a.1 ∉ z.disk.boundary) := by
    filter_upwards [hV, hf, P1374.call_ev g.base w] with j ⟨h1, h2⟩ h3 ⟨d, hd⟩
    have hc' := h3.trans hd
    obtain ⟨z, hz⟩ := state_ex hc' (h1.le.trans h2)
    obtain ⟨z', hz'⟩ := state_ex hc' h2
    have al : P1649.Alive (x.primary.finite j ω) A := ⟨⟨d, hc'⟩, by omega⟩
    have R1 := P1649.lost_reads al h1 (sideName k) hz hz' rfl
    have R2 := P1649.new_reads al h1 (sideName k) hz hz' rfl
    rw [len_eq h3 hz, low_eq h3 hc' h2] at R1
    rw [len_eq h3 hz', low_eq h3 hc' h2] at R2
    refine ⟨z, z', state_same h3 _ ▸ hz, state_same h3 _ ▸ hz', by rw [← len_eq h3 hz, P1649.sideLen_eq hz], by rw [← len_eq h3 hz', P1649.sideLen_eq hz'], ⟨_, ?_, least_le le_rfl h1.le k, R1⟩, ⟨_, ?_, least_le h1.le le_rfl k, R2⟩, ?_, ?_⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
    · have hz1 : mosaicState (x.primary.finite j ω) A (requestStep (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests c.key.requests) u A τ) = some z := hz
      have hz2 : mosaicState (x.primary.finite j ω) A (requestStep (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests c.key.requests) u A τ') = some z' := hz'
      unfold P2025.face chartInterface
      rw [P1179.pieces_get hr]
      simp only [MosaicPiece.inputs, readMosaicPiece, MosaicRequest.address, hz1, hz2, PeelState.freshSides]
      fin_cases k <;> rfl
    · have hz1 : mosaicState (x.primary.finite j ω) A (requestStep (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests c.key.requests) u A τ) = some z := hz
      have hz2 : mosaicState (x.primary.finite j ω) A (requestStep (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests c.key.requests) u A τ') = some z' := hz'
      unfold P2025.face chartInterface
      rw [P1179.pieces_get hr]
      simp only [MosaicPiece.outputs, readMosaicPiece, MosaicRequest.address, hz1, hz2, PeelState.freshSides]
      fin_cases k <;> rfl
  have lim1 : Tendsto (fun j => ((sd (fs (x.primary.finite j ω) a (f j)) k : ℝ) - least (x.primary.finite j ω) a (f j) (h j) k) / x.primary.scale j) atTop (𝓝 (path (nd (surfaceInput x ω) a) s k - M)) :=
    (side1.sub lim).congr fun j => (sub_div _ _ _).symm
  have lim2 : Tendsto (fun j => ((sd (fs (x.primary.finite j ω) a (h j)) k : ℝ) - least (x.primary.finite j ω) a (f j) (h j) k) / x.primary.scale j) atTop (𝓝 (Function.leftLim (cd (path (nd (surfaceInput x ω) a)) k) t - M)) :=
    (side2.sub lim).congr fun j => (sub_div _ _ _).symm
  have sh1 : Shown x (P2025.face x c (ω,u) (i,false,(k : ℕ))) (fun j => SlotAt x ω j a (f j) k) (path (nd (surfaceInput x ω) a) s k - M) := by
    refine P2221.shown_of hP lim1 ?_ ?_ <;>
      filter_upwards [fin, hf] with j ⟨z, z', hz, hz', _, _, ⟨T, T1, le1, R⟩, _, e1, _⟩ h3
    · have := (part_mem (state_same h3 _ ▸ hz) R).1
      rw [e1, this, ← Nat.cast_sub le1]
      exact near_two (by omega) (by omega)
    · intro n ℓ
      obtain ⟨m1, m2⟩ := (part_mem (state_same h3 _ ▸ hz) R).2 n ℓ
      rw [e1]
      refine ⟨fun h => ⟨z, hz, m1 h⟩, fun h0 hn ⟨z₁, hz₁, h⟩ => ?_⟩
      cases Option.some.inj (hz.symm.trans hz₁)
      refine m2 (Nat.zero_le _) ?_ h
      rw [← Nat.cast_sub le1, Nat.cast_lt] at hn
      omega
  have sh2 : Shown x (P2025.face x c (ω,u) (i,true,(k : ℕ))) (fun j => SlotAt x ω j a (h j) k) (Function.leftLim (cd (path (nd (surfaceInput x ω) a)) k) t - M) := by
    refine P2221.shown_of hP lim2 ?_ ?_ <;>
      filter_upwards [fin, hf] with j ⟨z, z', hz, hz', _, _, _, ⟨T, T1, le1, R⟩, _, e1⟩ h3
    · have := (part_mem (state_same h3 _ ▸ hz') R).1
      rw [e1, this, ← Nat.cast_sub le1]
      exact near_two (by omega) (by omega)
    · intro n ℓ
      obtain ⟨m1, m2⟩ := (part_mem (state_same h3 _ ▸ hz') R).2 n ℓ
      rw [e1]
      refine ⟨fun h => ⟨z', hz', m1 h⟩, fun h0 hn ⟨z₁, hz₁, h⟩ => ?_⟩
      cases Option.some.inj (hz'.symm.trans hz₁)
      refine m2 (by omega) ?_ h
      rw [← Nat.cast_sub le1, Nat.cast_lt] at hn
      omega
  have low : ∀ {A B n : ℕ}, (n : ℝ) ≤ (A : ℝ) - B → n ≤ A := fun {A B n} h => by
    have : (0 : ℝ) ≤ B := Nat.cast_nonneg B
    exact_mod_cast (show (n : ℝ) ≤ A by linarith)
  refine ⟨Function.leftLim (cd (path (nd (surfaceInput x ω) a)) k) t, path (nd (surfaceInput x ω) a) s k - M, Function.leftLim (cd (path (nd (surfaceInput x ω) a)) k) t - M,
    ⟨P1311.cd_left _ _ _, ?_, ?_⟩, sub_le_self _ M0, sh1, ?_, sh2, ?_⟩
  · rw [show sideOf (nd (surfaceInput x ω) a) k s - (path (nd (surfaceInput x ω) a) s k - M) = M from sub_sub_cancel _ _]; exact hM
  · rw [sub_sub_cancel]; exact hM
  · refine taken_of (ω := ω) hP lim1 sh1 ?_ ?_ <;> filter_upwards [fin] with j ⟨z, z', hz, hz', l1, l2, _, _, e1, e2⟩
    · exact fun n hn => slot_ex hz k (low hn) l1
    · rw [e1]; exact side_nodup _ _ _
  · refine taken_of (ω := ω) hP lim2 sh2 ?_ ?_ <;> filter_upwards [fin] with j ⟨z, z', hz, hz', l1, l2, _, _, e1, e2⟩
    · exact fun n hn => slot_ex hz' k (low hn) l2
    · rw [e2]; exact side_nodup _ _ _

variable {c : FiniteChartCode} {b : Fin c.blocks} {z : Ω × MosaicMarks} {C : ChartCut c} {N : ℕ} {l : ℕ → Spot}

/-- An entry which stands at the address d is the caller d. -/
theorem stands_entry (S : P1860.Fit x z.1) (R : P1997.Ready x c z C N) {ι : ℕ} {d : S12.Address} (st : P1772.Stands (surfaceInput x z.1).1 C b ι d) (m : EntryMode) :
    EntryAt (surfaceInput x z.1) (normalTree m (C.2.2 (some b) ι)) (cellsOf x c b z ι) d := by
  intro e
  refine ⟨by rw [normal_bare, st.tree R.run, sub_bare], ?_⟩
  refine P2079.entry_limit S (q := []) (d := d) ?_ e
  exact (unshift N (st.at_ R.run)).mono fun j hj => by
    rw [show blockEntry c b (x.primary.finite j z.1) (x.primary.scale j) z.2 ι = finiteCaller (x.primary.finite j z.1) d from hj]; exact P2079.option_self _

/-- **One passage of a block.** -/
theorem pass_of (S : Site x z.1 z.2) (R : P1997.Ready x c z C N) (H : Placed x c b z l) {n i : ℕ} {A : S12.Address} {τ τ' : MosaicTime} (e1 : (c.groups.getD b.val [])[n]? = some i)
    (e2 : (mosaicRequests c.key.requests)[i]? = some (.sweep A τ τ')) (md : ℕ → EntryMode) :
    ∃ a p, ∃ s r : ℝ≥0, 0 < r ∧ Win (surfaceInput x z.1) a s r p (compiledLayout c b).terminals.length (fun ι => normalTree (md ι) (C.2.2 (some b) ι)) (cellsOf x c b z) ∧
      C.1.2.1 (sweepRank (mosaicRequests c.key.requests) i) = (r : ℝ) ∧ (∀ k, ∀ u < r, C.1.2.2 (sweepRank (mosaicRequests c.key.requests) i) u k = sideOf p k (s + u) - sideOf p k s) ∧
      Ports x z.1 a s (s + r) p fun o k => P2025.face x c z (i,o,(k : ℕ)) := by
  have hc : ∀ᶠ j in atTop, c.Realized (x.primary.finite j z.1) (x.primary.scale j) z.2 := unshift N (.of_forall R.run.real)
  have B := R.sane
  have F := B.facts
  have own := P1997.own_kids R H e1 e2
  obtain ⟨⟨p, n1, hst, al⟩, h1, h2, -⟩ := H.sweep n i A τ τ' e1 e2
  obtain ⟨a₁, v₁, s₁, t₁, hv₁, -, -, d1, d2, hf₁, t1, t2⟩ := P1997.window_at R.track R.run e2
  obtain ⟨a₂, v₂, s₂, t₂, hv₂, hf₂, q1, q2⟩ := P1819.sweep_cuts S.mark (hc.mono fun j hj => hj.1) e2
  set a := (l n).1
  obtain ⟨u1, u2⟩ := h1.shift N
  obtain ⟨-, u3⟩ := h2.shift N
  obtain rfl : p = nd (surfaceInput x z.1) a := Option.some.inj (n1.symm.trans (F.node_at a))
  -- the three descriptions of the passage are the same
  obtain rfl : a₁ = a := P1772.same R.run (((hf₁.and u1).mono fun j hj => hj.1.symm.trans hj.2).frequently)
  obtain rfl : a₂ = a := P1772.same R.run ((((tendsto_add_atTop_nat N).eventually hf₂).and hf₁).mono fun j hj => hj.1.symm.trans hj.2).frequently
  obtain rfl : v₁ = nd (surfaceInput x z.1) a := Sum.inr.inj (hv₁.symm.trans (F.tree.node _))
  obtain rfl : v₂ = nd (surfaceInput x z.1) a := Sum.inr.inj (hv₂.symm.trans (F.tree.node _))
  obtain rfl : s₁ = (l n).2.1 := NNReal.eq (tendsto_nhds_unique t1 u2)
  obtain rfl : t₁ = (l n).2.2 := NNReal.eq (tendsto_nhds_unique t2 u3)
  obtain rfl : s₂ = (l n).2.1 := NNReal.eq (tendsto_nhds_unique (q1.tendsto S.mark.base hv₂) h1.2)
  obtain rfl : t₂ = (l n).2.2 := NNReal.eq (tendsto_nhds_unique (q2.tendsto S.mark.base hv₂) h2.2)
  have et : (l n).2.1 + ((l n).2.2 - (l n).2.1) = (l n).2.2 := add_tsub_cancel_of_le hst.le
  have ne : (compiledLayout c b).sweeps ≠ [] := List.ne_nil_of_mem (P1997.row_of_group (R.run.real 0) (List.mem_of_getElem? e1) e2 rfl)
  refine ⟨a, _, (l n).2.1, (l n).2.2 - (l n).2.1, tsub_pos_of_lt hst, ⟨n1, by rw [et]; exact al, fun j k u h0 hu hb => ?_, fun ι hι => ?_, fun k u w h0 hu hw hl => ?_, fun j d q q' g1 g2 g3 => ?_⟩, d1, fun k u hu => ?_, ?_⟩
  · have hu' : (l n).2.1 + u < (l n).2.2 := by rw [← et]; gcongr
    have : kid a j ∈ P1693.Own (surfaceInput x z.1).1 (C.1.2.2 (sweepRank (mosaicRequests c.key.requests) i)) := by
      rw [own]; exact ⟨j, k, _, rfl, hb, lt_add_of_pos_right _ h0, hu'⟩
    obtain ⟨ι, st⟩ := P1772.own_stands R.run (P1997.row_of_group (R.run.real 0) (List.mem_of_getElem? e1) e2 rfl) this
    exact ⟨ι, st.1, stands_entry S.fit R st _⟩
  · obtain ⟨κ, d, hκ, hd⟩ := P1693.ranks_long R.run (P1772.run_ranks R.run b) ne (ι - (compiledLayout c b).terminals.length)
    exact ⟨d, stands_entry S.fit R ⟨hι, κ, hκ, hd⟩ _⟩
  · -- a jump of one side is a jump of the sum
    have pos : 0 < (l n).2.1 + u := lt_of_lt_of_le h0 le_add_self
    have : (𝓝[<] ((l n).2.1 + u)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos⟩
    have h7 := tendsto_nhds_unique hl (P1311.cd_left (path (nd (surfaceInput x z.1) a)) k _)
    have hj : P2036.jmp (path (nd (surfaceInput x z.1) a)) k ((l n).2.1 + u) = -w := by
      unfold P2036.jmp
      rw [← h7, show cd (path (nd (surfaceInput x z.1) a)) k ((l n).2.1 + u) = sideOf (nd (surfaceInput x z.1) a) k ((l n).2.1 + u) from rfl]; ring
    have hlife : (((l n).2.1 + u : ℝ≥0) : ℝ≥0∞) < P1153.life (nd (surfaceInput x z.1) a) := lt_trans (ENNReal.coe_lt_coe.2 (by rw [← et]; gcongr)) al
    have hG : G (path (nd (surfaceInput x z.1) a)) ((l n).2.1 + u) = -w := by
      have hw' : -w ≠ 0 := neg_ne_zero.2 hw
      rw [P2066.G_sum _ pos]
      rcases F.one a _ hlife with h | h <;> fin_cases k <;> simp_all
    obtain ⟨q, hq⟩ := F.tree.jump a _ (by rw [hG]; exact neg_ne_zero.2 hw)
    refine ⟨q, _, F.node_at _, ?_⟩
    rw [F.perim, P2066.kid_child]
    exact hq.trans (by rw [hG, abs_neg])
  · rw [P2066.kid_child] at g1 ⊢
    exact P2079.child_alone S.fit ((P2079.per_node S.fit g1).symm.trans (g3.trans (P2079.per_node S.fit g2)))
  · rw [d2, P1772.cut_in (by rw [← et]; gcongr)]; rfl
  · rw [et]; exact ports_of S hc e2 hf₂ hst q1 q2

end CriticalFK.P2200
