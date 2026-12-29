import CriticalFK.P2203Port
import CriticalFK.P2147Read
import CriticalFK.P2248
import CriticalFK.P1345Consume

/-! P2203, part 5: every interface of a chart at one good sample: `created_all`, `eaten_all`. Each piece is taken alone, as a block with one request, so that the finished theorems about good blocks (P2221, P2222, P2248, P2249, P2250, P2253) can be used; what they say of an interface does not depend on the block. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2203
open I01 S08 S03 P1514 P1548 P2153 P2179 P2253
open P965 (innerBefore)
open P865 (isRing)
open P2036 (nd)
open P598 (kid)
open P1995 (TreeName Picks)
open P1481 (FaceLike)
open P2177 (Site)

/-! ### One size -/

section finite
variable {x : PalmSample} {P : ℝ} {h i k : ℕ} {m : MosaicMarks} {a A : S12.Address} {t t' : MosaicTime}

theorem sweep_on (hr : (mosaicRequests h)[i]? = some (.sweep A t t')) (hf : mosaicCaller x A = finiteCaller x a) (N : Nice x 0 a) (hv : (readMosaicPiece x P (mosaicRequests h) m i (.sweep A t t')).Valid P (mosaicRequests h) m)
    {o : Bool} : ∀ e ∈ chartInterface x P h m (i,o,k), On x a e.1 := by
  intro e he
  obtain ⟨-, h1, h2, -⟩ := hv
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 h1
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h2
  have hz1 : mosaicState x A (requestStep x P (mosaicRequests h) m A t) = some z := hz
  have hw1 : mosaicState x A (requestStep x P (mosaicRequests h) m A t') = some w := hw
  rw [P1648.port_read hr] at he
  cases o
  · simp only [Bool.false_eq_true, ite_false, MosaicPiece.inputs, readMosaicPiece, MosaicRequest.address, hz1, hw1] at he
    exact fresh_on (k := k) (m := e.2) N (P873.state_same hf _ ▸ hz1) he
  · simp only [ite_true, MosaicPiece.outputs, readMosaicPiece, MosaicRequest.address, hz1, hw1] at he
    exact fresh_on (k := k) (m := e.2) N (P873.state_same hf _ ▸ hw1) he

/-- What a terminal consumes is a numbered list of labels of the rim. -/
theorem rest_zip (hr : (mosaicRequests h)[i]? = some (.terminal A t)) (hf : mosaicCaller x A = finiteCaller x a) (N : Nice x 0 a) (hv : (readMosaicPiece x P (mosaicRequests h) m i (.terminal A t)).Valid P (mosaicRequests h) m) :
    ∃ l : List ℕ, chartInterface x P h m (i,false,k) = l.zipIdx ∧ ∀ v ∈ l, On x a v := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hv.2.1
  have hw1 : mosaicState x A (requestStep x P (mosaicRequests h) m A t) = some w := hw
  have hw2 := P873.state_same hf _ ▸ hw1
  have hV := state_valid N hw2
  have on : ∀ v ∈ w.disk.boundary, On x a v := fun v hv => ⟨_, w, hw2, hv⟩
  have side : ∀ (s : F14.Side), ∀ v ∈ w.frame.sideList s, v ∈ w.disk.boundary := fun s v hv => by
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hv
    exact (P1647.mem_boundary hV).2 (.inr (.inr ⟨s, n, hn⟩))
  rw [P1345.read_terminal hr k hw1]
  split_ifs
  · rcases k with _ | k
    · exact ⟨_, rfl, on⟩
    · exact ⟨[], by simp, by simp⟩
  · rcases k with _ | _ | k
    · refine ⟨_, rfl, fun v hv => on v ?_⟩
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_reverse, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | hv | rfl
      · exact (P1647.mem_boundary hV).2 (.inl rfl)
      · exact side .left v hv
      · exact (P1647.mem_boundary hV).2 (.inr (.inl rfl))
    · refine ⟨w.frame.active :: (w.frame.sideList .right).reverse, rfl, fun v hv => on v ?_⟩
      rcases List.mem_cons.1 hv with rfl | hv
      · exact (P1647.mem_boundary hV).2 (.inl rfl)
      · exact side .right v (List.mem_reverse.1 hv)
    · exact ⟨[], by simp, by simp⟩

theorem outer_label {n : ℕ+} {M : ST1.Decorated n} {r : RingPanel M} {K l : ℕ} {g : ℕ → ℕ} {C : List ℕ} {v m : ℕ} (H : P1646.Ring r false K l (fun s => C[s]?.getD 0) g) (hC : C.length = K) {lo hi : ℕ} (h1 : lo ≤ hi) (h2 : hi ≤ K)
    (h : (v, m) ∈ r.interface lo hi true) : v ∈ C := by
  have h3 := List.mem_map_of_mem (f := Prod.fst) h
  rw [H.outer h1 h2] at h3
  simp only [Bool.false_eq_true, ite_false] at h3
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h3
  rw [List.mem_range'_1] at hs
  have : s < C.length := by omega
  rw [List.getElem?_eq_getElem this, Option.getD_some]
  exact List.getElem_mem this
end finite

/-! ### In the limit -/

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {u : MosaicMarks} {c : FiniteChartCode} {r : Full} {β : Fin c.blocks} {i k : ℕ} {A : S12.Address} {t t' : MosaicTime}

abbrev blk (ω : Ω) (r : Full) (u : MosaicMarks) (c : FiniteChartCode) (β : Fin c.blocks) (J : List ℕ) (π : List Part) : Block Ω := ⟨ω, r, u, ⟨c, β⟩, J, π⟩

/-- What is said of an interface does not depend on the other pieces of the block. -/
theorem runs_move {J J' : List ℕ} {π π' : List Part} {q : BoundaryPort} {d : S12.Address} (h : Runs y (blk ω r u c β J π) q d) : Runs y (blk ω r u c β J' π') q d := fun L hL s t h1 h2 h3 => by
  obtain ⟨s', t', g, rev, κ, a1, a2, a3, F⟩ := h L hL s t h1 h2 h3
  exact ⟨s', t', g, rev, κ, a1, a2, a3, ⟨F.side, F.pos, F.lt, F.sound, F.full⟩⟩

def Made (y : RawSurfaceData Ω) (b : Block Ω) (q : BoundaryPort) : Prop :=
  (∃ a, Stands y b q a) ∧ ∃ g, ∀ L α β, b.Reach y q L → 0 < α → β < L → ∀ᶠ j in atTop, Sits (y.primary.finite j b.ω) g (b.face y q j) (α * y.primary.scale j) (β * y.primary.scale j)
def Eaten (y : RawSurfaceData Ω) (b : Block Ω) (q : BoundaryPort) : Prop :=
  (∃ a, Stands y b q a) ∧ (∀ᶠ j in atTop, ((b.face y q j).map Prod.snd).Nodup) ∧ ∃ g, ∀ L α β, b.Reach y q L → 0 < α → β < L → ∀ᶠ j in atTop, Fills (y.primary.finite j b.ω) g (b.face y q j) (α * y.primary.scale j) (β * y.primary.scale j)

/-- The part which a passage asks for, and the lengths of its interfaces. -/
theorem sweep_part (C : Ctx y ω u c) (e : surfaceInput y ω = r.1.1) (hr : (mosaicRequests c.key.requests)[i]? = some (.sweep A t t')) :
    ∃ a e₁ f₁, P873.Follows y.primary ω A a ∧ ReadsAll r.1.1 c.key.requests u [i] [.sweep a e₁ f₁] ∧ Proper r.1.1 (.sweep a e₁ f₁) ∧
      ∀ (o : Bool) (k : Fin 2), ∃ L, Tendsto (fun j => ((P2025.face y c (ω,u) (i,o,(k : ℕ)) j).length : ℝ) / y.primary.scale j) atTop (𝓝 L) ∧ P2200.Taken y.primary.scale (P2025.face y c (ω,u) (i,o,(k : ℕ))) L := by
  obtain ⟨a, ha⟩ := C.name hr
  have ha : TreeName (surfaceInput y ω) A a := ha
  have hl := C.legal
  obtain ⟨j₀, hj⟩ := (hl.at hr).exists
  have hf : P873.Follows y.primary ω A a := P2135.follows_of C.site.fit hl hr ha
  obtain ⟨s, s', h1, h2, h3, p, h4, h5⟩ := P2135.sweep_shape C.site.fit hl C.sep C.site.quiet hr ha
  obtain ⟨F, H, -, -, f3⟩ := P2200.ports_of C.site C.real hr hf h3 (P2177.start_at C.site hf h1) (P2177.stop_at C.site hf h2)
  obtain ⟨e₁, e2, e3⟩ := P2147.from_cut h1 hj.2.2.2.1.1
  obtain ⟨f₁, f2, f4⟩ := P2147.to_cut h2 hj.2.2.2.2.1.1
  refine ⟨a, e₁, f₁, hf, .cons (e ▸ ⟨A, t, t', hr, ha, e2, f2⟩) .nil, e ▸ ⟨s, s', p, h4, e3, f4, h3, h5⟩, fun o k => ?_⟩
  obtain ⟨E, L, L', -, -, g1, g2, g3, g4⟩ := f3 k
  cases o
  · exact ⟨L, g1.1, g2⟩
  · exact ⟨L', g3.1, g4⟩

/-- An interface of a passage, from its run along rings. -/
theorem sweep_stands (C : Ctx y ω u c) (hr : (mosaicRequests c.key.requests)[i]? = some (.sweep A t t')) {a : S12.Address} (hf : P873.Follows y.primary ω A a) {o : Bool} {L : ℝ}
    (h1 : Tendsto (fun j => ((P2025.face y c (ω,u) (i,o,k) j).length : ℝ) / y.primary.scale j) atTop (𝓝 L)) (h2 : P2200.Taken y.primary.scale (P2025.face y c (ω,u) (i,o,k)) L)
    (R : Runs y (blk ω r u c β [] []) (i,o,k) (roof (surfaceInput y ω) a)) : Stands y (blk ω r u c β [] []) (i,o,k) a := by
  refine ⟨?_, R, L, h1, fun α β a0 a1 hc => (P2200.covers_of C.scale h1 h2 a0 a1).1 hc⟩
  filter_upwards [C.legal.at hr, hf, nice_zero C.site.fit C.typ a] with j j1 j2 j3
  exact sweep_on hr j2 j3 j1

theorem sweep_runs (C : Ctx y ω u c) (e : surfaceInput y ω = r.1.1) (hk : k < 2) {a : S12.Address} {e₁ f₁ : Stop} (hR : ReadsAll r.1.1 c.key.requests u [i] [.sweep a e₁ f₁]) (pr : Proper r.1.1 (.sweep a e₁ f₁)) :
    Runs y (blk ω r u c β [i] [.sweep a e₁ f₁]) (i,true,k) (roof r.1.1 a) :=
  P2248.runs_of (b := blk ω r u c β [i] [.sweep a e₁ f₁]) C.site.fit C.calm.fine C.calm.ready e (P2221.sweeps_of (b := blk ω r u c β [i] [.sweep a e₁ f₁]) C.site C.real e hR) (p := 0) ⟨rfl, rfl⟩ pr hk

theorem sweep_sits (C : Ctx y ω u c) (e : surfaceInput y ω = r.1.1) (hk : k < 2) {a : S12.Address} {e₁ f₁ : Stop} (hR : ReadsAll r.1.1 c.key.requests u [i] [.sweep a e₁ f₁]) (pr : Proper r.1.1 (.sweep a e₁ f₁)) :
    ∃ g, ∀ L α β', (blk ω r u c β [i] [.sweep a e₁ f₁]).Reach y (i,true,k) L → 0 < α → β' < L → ∀ᶠ j in atTop, Sits (y.primary.finite j ω) g ((blk ω r u c β [i] [.sweep a e₁ f₁]).face y (i,true,k) j) (α * y.primary.scale j) (β' * y.primary.scale j) :=
  created (b := blk ω r u c β [i] [.sweep a e₁ f₁]) C.site C.legal e hR (P2221.sweeps_of (b := blk ω r u c β [i] [.sweep a e₁ f₁]) C.site C.real e hR)
    (P2222.lasts_of (b := blk ω r u c β [i] [.sweep a e₁ f₁]) C.site C.legal C.sep e hR) (p := 0) ⟨rfl, rfl⟩ pr hk

theorem sweep_made (C : Ctx y ω u c) (e : surfaceInput y ω = r.1.1) (hr : (mosaicRequests c.key.requests)[i]? = some (.sweep A t t')) (hk : k < 2) : Made y (blk ω r u c β [] []) (i,true,k) := by
  obtain ⟨a, e₁, f₁, hf, hR, pr, f3⟩ := sweep_part C e hr
  obtain ⟨L, g1, g2⟩ := f3 true ⟨k, hk⟩
  have R := sweep_runs (β := β) C e hk hR pr
  rw [← e] at R
  exact ⟨⟨a, sweep_stands C hr hf g1 g2 (runs_move R)⟩, sweep_sits (β := β) C e hk hR pr⟩

theorem sweep_eaten (C : Ctx y ω u c) (e : surfaceInput y ω = r.1.1) (hr : (mosaicRequests c.key.requests)[i]? = some (.sweep A t t')) (hk : k < 2) : Eaten y (blk ω r u c β [] []) (i,false,k) := by
  obtain ⟨a, e₁, f₁, hf, hR, pr, f3⟩ := sweep_part C e hr
  obtain ⟨L, g1, g2⟩ := f3 false ⟨k, hk⟩
  have W := P2221.sweeps_of (b := blk ω r u c β [i] [.sweep a e₁ f₁]) C.site C.real e hR
  have T := P2222.lasts_of (b := blk ω r u c β [i] [.sweep a e₁ f₁]) C.site C.legal C.sep e hR
  have sp : (blk ω r u c β [i] [.sweep a e₁ f₁]).Spot 0 i (.sweep a e₁ f₁) := ⟨rfl, rfl⟩
  have R : Runs y (blk ω r u c β [i] [.sweep a e₁ f₁]) (i,false,k) (roof r.1.1 a) := P2250.runs_block C.calm e W T sp pr rfl hk
  rw [← e] at R
  exact ⟨⟨a, sweep_stands C hr hf g1 g2 (runs_move R)⟩, g2.2, eaten (b := blk ω r u c β [i] [.sweep a e₁ f₁]) C.scale W T sp pr hk⟩

theorem rest_all (C : Ctx y ω u c) (e : surfaceInput y ω = r.1.1) (hr : (mosaicRequests c.key.requests)[i]? = some (.terminal A t)) (hk : k < 2) : Eaten y (blk ω r u c β [] []) (i,false,k) := by
  obtain ⟨a, ha⟩ := C.name hr
  have ha : TreeName (surfaceInput y ω) A a := ha
  have hl := C.legal
  have hP := C.scale
  obtain ⟨j₀, hj⟩ := (hl.at hr).exists
  have hf : P873.Follows y.primary ω A a := P2135.follows_of C.site.fit hl hr ha
  obtain ⟨s, h1, p, h4, h5⟩ := P2135.terminal_shape C.site.fit hl C.sep C.site.quiet hr ha
  obtain ⟨e₁, e2, e3⟩ := P2147.from_cut h1 hj.2.2.2.1.1
  obtain ⟨p', h6, -, h7⟩ := (P2135.tree_fine C.site.fit).live a
  cases Option.some.inj (h4.symm.trans h6)
  have hR : ReadsAll r.1.1 c.key.requests u [i] [.rest a e₁] := .cons (e ▸ ⟨A, t, hr, ha, e2⟩) .nil
  have pr : Proper r.1.1 (.rest a e₁) := e ▸ ⟨s, p, h4, e3, h5, h7⟩
  have W := P2221.sweeps_of (b := blk ω r u c β [i] [.rest a e₁]) C.site C.real e hR
  have T := P2222.lasts_of (b := blk ω r u c β [i] [.rest a e₁]) C.site hl C.sep e hR
  have sp : (blk ω r u c β [i] [.rest a e₁]).Spot 0 i (.rest a e₁) := ⟨rfl, rfl⟩
  have zip : ∀ᶠ j in atTop, ∃ l : List ℕ, chartInterface (y.primary.finite j ω) (y.primary.scale j) c.key.requests u (i,false,k) = l.zipIdx ∧ ∀ v ∈ l, On (y.primary.finite j ω) a v := by
    filter_upwards [hl.at hr, hf, nice_zero C.site.fit C.typ a] with j j1 j2 j3
    exact rest_zip hr j2 j3 j1
  have R2 : Runs y (blk ω r u c β [i] [.rest a e₁]) (i,false,k) (roof r.1.1 a) := P2250.runs_block C.calm e W T sp pr rfl hk
  rw [← e] at R2
  obtain ⟨L, hL⟩ : ∃ L, (blk ω r u c β [i] [.rest a e₁]).Reach y (i,false,k) L := by
    rcases consumed W T sp pr hk with h | ⟨a, nd, -, ⟨N, h⟩ | ⟨s, F, k, N, -, -, h⟩⟩
    exacts [⟨0, h⟩, ⟨N, h.1⟩, ⟨N, h.1⟩]
  refine ⟨⟨a, zip.mono fun j ⟨l, h1, h2⟩ q hq => ?_, runs_move R2, L, hL, cap_of hP hL (zip.mono fun j ⟨l, h1, _⟩ q hq => ?_)⟩, zip.mono fun j ⟨l, h1, _⟩ => ?_, eaten (b := blk ω r u c β [i] [.rest a e₁]) hP W T sp pr hk⟩
  · change q ∈ chartInterface (y.primary.finite j ω) (y.primary.scale j) c.key.requests u (i,false,k) at hq
    rw [h1] at hq
    exact h2 _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hq))
  · change q ∈ chartInterface (y.primary.finite j ω) (y.primary.scale j) c.key.requests u (i,false,k) at hq
    change q.2 ≤ (chartInterface (y.primary.finite j ω) (y.primary.scale j) c.key.requests u (i,false,k)).length
    rw [h1] at hq ⊢
    exact snd_lt hq
  · change ((chartInterface (y.primary.finite j ω) (y.primary.scale j) c.key.requests u (i,false,k)).map Prod.snd).Nodup
    rw [h1, List.zipIdx_map_snd]
    exact List.nodup_range'

theorem ring_all (C : Ctx y ω u c) {r₀ : MosaicRequest} {ε : ℚ} (hr : (mosaicRequests c.key.requests)[i]? = some r₀) (hF : FaceLike r₀ A ε) (hk : k < 2) : Made y (blk ω r u c β [] []) (i,true,k) := by
  have hring : isRing r₀ = true := by rcases hF with rfl | ⟨t, t', rfl⟩ <;> rfl
  have hjmp : P1995.jumpOf r₀ = some (true, ε) := by rcases hF with rfl | ⟨t, t', rfl⟩ <;> rfl
  obtain rfl : r₀.address = A := by rcases hF with rfl | ⟨t, t', rfl⟩ <;> rfl
  obtain ⟨a, ha⟩ := C.name hr
  have hl := C.legal
  have hP := C.scale
  obtain ⟨n, k', τ, r', f', ε', g1, -, g3, -, hn, -⟩ := P2135.jump_request C.site.fit hl hr ha hjmp
  cases hr.symm.trans g1
  cases hjmp.symm.trans g3
  obtain ⟨j₀, h0⟩ := (hl.at hr).exists
  obtain ⟨h1, h2⟩ := P1514.cuts_nonneg (.inl hring) h0
  have h3 : (P1514.cuts u r₀).2 ≤ 1 := by
    rcases hF with e | ⟨t, t', e⟩
    · rw [e]; exact le_rfl
    · rw [e] at h0 ⊢; exact (P2135.chunk_cuts h0).2.2.2.2.1
  obtain ⟨⟨L, hL⟩, R0, R1⟩ := chunk_runs (b := blk ω r u c β [] []) C.site hl hr hF ha hn h1 h2 h3
  obtain ⟨l, d, RA⟩ := P2201.face_at C.site.fit C.site.seen hl hr hF
  refine ⟨?_, chunk_sits (b := blk ω r u c β [] []) C.site hl hr hF ha hn h2 h3 k hk⟩
  have cap := cap_long hP (hL k hk) (RA.ports k hk).covers
  obtain ⟨run, I, st⟩ := chunk_ring C.site hl hr hF ha hn
  have le1 : ∀ R : ℕ, ⌊(R : ℝ) * (P1514.cuts u r₀).2⌋₊ ≤ R := fun R => Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg _) h3)
  interval_cases k
  · refine ⟨a, ?_, R0, L, hL 0 hk, cap⟩
    filter_upwards [st 1 one_pos] with j ⟨z, e, s, runs, c', X⟩ q hq
    have hq : q ∈ chartInterface (y.primary.finite j ω) (y.primary.scale j) c.key.requests u (i,true,0) := hq
    rw [X.outer, List.mem_filter] at hq
    exact ⟨_, _, X.state, of_decide_eq_true hq.2⟩
  · have hs := (P2249.picks_sign hn).1
    refine ⟨kid a n, ?_, by rw [P2250.roof_self (.inr (.inr hs))]; exact R1, L, hL 1 hk, cap⟩
    filter_upwards [st 1 one_pos, run.outer_top.eventually_gt_atTop 0, nice_zero C.site.fit C.typ (kid a n)] with j ⟨z, e, s, runs, c', X⟩ k1 N q hq
    have hq : q ∈ chartInterface (y.primary.finite j ω) (y.primary.scale j) c.key.requests u (i,true,1) := hq
    have ho : (P1867.panelAt y.primary ω u c.key.requests i r₀ j).outer = runs.length := by rw [X.panel]; exact P1481.panel_outer X.event X.step
    rw [ho] at k1
    have k1 : 0 < runs.length := by exact_mod_cast k1
    have hE := P1172.event_face X.event X.step
    obtain ⟨ρ', -, H⟩ := P1646.face_ring X.event.1.1 X.step hE (P874.valid_pos X.event.1)
    rw [X.inner] at hq
    refine rim_mem N X.child ?_
    rw [P505.detachedCaller_disk]
    exact inner_label (v := q.1) (m := q.2) H ((P656.boundary_length _).trans hE.2.1.symm) k1 (le1 _) hq

theorem central_all (C : Ctx y ω u c) (hr : (mosaicRequests c.key.requests)[i]? = some (.central t t')) (hk : k < 2) : Made y (blk ω r u c β [] []) (i,true,k) := by
  have hl := C.legal
  have hP := C.scale
  obtain ⟨j₀, h0⟩ := (hl.at hr).exists
  obtain ⟨-, -, -, -, h3, h2⟩ := P2135.central_cuts h0
  have h1 : 0 ≤ mosaicTime u t := (P1514.cuts_nonneg (.inr ⟨t, t', rfl⟩) h0).1
  obtain ⟨R0, R1⟩ := P2249.central_runs (b := blk ω r u c β [] []) C.site hr h1 h2 h3
  obtain ⟨R, lo, hi, run, l1, l2, K⟩ := P2223.central_seated C.site hl hr
  have hL := (K k hk).reach run l1 l2 h2
  obtain ⟨l, d, RA⟩ := P2201.central_at C.site.seen hl hr
  refine ⟨?_, central_sits (b := blk ω r u c β [] []) C.site hr h2 h3 k hk⟩
  have cap := cap_long hP hL (RA.ports k hk).covers
  obtain ⟨run', hB⟩ := P2137.central_run C.site.seen
  have big : ∀ᶠ j in atTop, 0 < palmBlue (y.primary.finite j ω) := by
    filter_upwards [hB, run'.outer_top.eventually_gt_atTop 0] with j h1 h2
    rw [h1] at h2; exact_mod_cast h2
  have le1 : ∀ R : ℕ, ⌊(R : ℝ) * mosaicTime u t'⌋₊ ≤ R := fun R => Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg _) h3)
  have le2 : ∀ R : ℕ, ⌊(R : ℝ) * mosaicTime u t⌋₊ ≤ ⌊(R : ℝ) * mosaicTime u t'⌋₊ := fun R => Nat.floor_mono (mul_le_mul_of_nonneg_left h2.le (Nat.cast_nonneg _))
  have face : ∀ {j : ℕ}, ∀ k < 2, chartInterface (y.primary.finite j ω) (y.primary.scale j) c.key.requests u (i,true,k) = (centralPanel (y.primary.finite j ω)).interface ⌊(palmBlue (y.primary.finite j ω) : ℝ) * mosaicTime u t⌋₊ ⌊(palmBlue (y.primary.finite j ω) : ℝ) * mosaicTime u t'⌋₊ (decide (k = 0)) := by
    intro j k hk
    rw [P1648.port_read hr]
    interval_cases k <;> rfl
  interval_cases k
  · refine ⟨[], ?_, by rw [P2250.roof_self (.inl rfl)]; exact R0, _, hL, cap⟩
    filter_upwards [P2232.roots C.site.seen, nice_zero C.site.fit C.typ []] with j ⟨pair, p1, p2, _⟩ N q hq
    have hq : q ∈ chartInterface (y.primary.finite j ω) (y.primary.scale j) c.key.requests u (i,true,0) := hq
    rw [face 0 (by omega)] at hq
    simp only [decide_true] at hq
    exact rim_mem N p2 (outer_label (v := q.1) (m := q.2) (P1646.central_ring p1) ((P656.boundary_length _).trans (P1178.blue_perimeter p2)) (le2 _) (le1 _) hq)
  · refine ⟨[0], ?_, by rw [P2250.roof_self (.inr (.inl rfl))]; exact R1, _, hL, cap⟩
    filter_upwards [P2232.roots C.site.seen, nice_zero C.site.fit C.typ [0], big] with j ⟨pair, p1, _, p2⟩ N j4 q hq
    have hq : q ∈ chartInterface (y.primary.finite j ω) (y.primary.scale j) c.key.requests u (i,true,1) := hq
    have red : pair.2.filling.1 = palmRed (y.primary.finite j ω) := by
      have h1 := p1
      unfold embeddedCut at h1
      obtain ⟨q, -, h1⟩ := Option.bind_eq_some_iff.mp h1
      split_ifs at h1 with h
      cases Option.some.inj h1
      rfl
    rw [face 1 (by omega)] at hq
    simp only [one_ne_zero, decide_false] at hq
    exact rim_mem N p2 (inner_label (v := q.1) (m := q.2) (P1646.central_ring p1) ((P656.boundary_length _).trans red) j4 (le1 _) hq)

/-- **What a piece creates.** -/
theorem created_all (C : Ctx y ω u c) (e : surfaceInput y ω = r.1.1) (i : ℕ) (hk : k < 2) : Dead y.primary.scale ((blk ω r u c β [] []).face y (i,true,k)) ∨ Made y (blk ω r u c β [] []) (i,true,k) := by
  have nil : (∀ j, chartInterface (y.primary.finite j ω) (y.primary.scale j) c.key.requests u (i,true,k) = []) → Dead y.primary.scale ((blk ω r u c β [] []).face y (i,true,k)) := fun h => by
    refine dead_zero C.scale (.of_forall fun j a ha => ?_)
    have ha : a ∈ chartInterface (y.primary.finite j ω) (y.primary.scale j) c.key.requests u (i,true,k) := ha
    rw [h j] at ha; cases ha
  cases hr : (mosaicRequests c.key.requests)[i]? with
  | none => exact .inl (nil fun j => by simp [chartInterface, finiteMosaicPieces, List.getElem?_map, List.getElem?_zipIdx, hr])
  | some r₀ =>
    cases r₀ with
    | fresh A => exact .inl (nil fun j => by rw [P1648.port_read hr]; rfl)
    | bridge A ε => exact .inl (nil fun j => by
        rw [P1648.port_read hr, ite_eq_left rfl]
        unfold MosaicPiece.outputs
        rw [P562.readMosaicPiece_request]
        rfl)
    | terminal A t => exact .inl (nil fun j => by rw [P1648.port_read hr]; rfl)
    | sweep A t t' => exact .inr (sweep_made C e hr hk)
    | face A ε => exact .inr (ring_all C hr (.inl rfl) hk)
    | chunk A ε t t' => exact .inr (ring_all C hr (.inr ⟨t, t', rfl⟩) hk)
    | central t t' => exact .inr (central_all C hr hk)

/-- **What a piece consumes.** -/
theorem eaten_all (C : Ctx y ω u c) (e : surfaceInput y ω = r.1.1) (i : ℕ) (hk : k < 2) : Dead y.primary.scale ((blk ω r u c β [] []).face y (i,false,k)) ∨ Eaten y (blk ω r u c β [] []) (i,false,k) := by
  have nil : (∀ j, chartInterface (y.primary.finite j ω) (y.primary.scale j) c.key.requests u (i,false,k) = []) → Dead y.primary.scale ((blk ω r u c β [] []).face y (i,false,k)) := fun h => by
    refine dead_zero C.scale (.of_forall fun j a ha => ?_)
    have ha : a ∈ chartInterface (y.primary.finite j ω) (y.primary.scale j) c.key.requests u (i,false,k) := ha
    rw [h j] at ha; cases ha
  cases hr : (mosaicRequests c.key.requests)[i]? with
  | none => exact .inl (nil fun j => by simp [chartInterface, finiteMosaicPieces, List.getElem?_map, List.getElem?_zipIdx, hr])
  | some r₀ =>
    have quiet : ∀ f ε, r₀.isJump = true → P1995.jumpOf r₀ = some (f, ε) → Dead y.primary.scale ((blk ω r u c β [] []).face y (i,false,k)) := fun f ε h1 h2 => by
      obtain ⟨a, ha⟩ := C.name hr
      exact dead_quiet C.scale (P2222.jump_quiet (b := blk ω r u c β [] []) C.site C.legal hr h1 h2 ha k hk)
    cases r₀ with
    | fresh A => exact .inl (nil fun j => by rw [P1648.port_read hr]; rfl)
    | central t t' => exact .inl (nil fun j => by rw [P1648.port_read hr]; rfl)
    | bridge A ε => exact .inl (quiet _ _ rfl rfl)
    | face A ε => exact .inl (quiet _ _ rfl rfl)
    | chunk A ε t t' => exact .inl (quiet _ _ rfl rfl)
    | sweep A t t' => exact .inr (sweep_eaten C e hr hk)
    | terminal A t => exact .inr (rest_all C e hr hk)

end CriticalFK.P2203
