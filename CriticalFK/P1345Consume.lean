import CriticalFK.P1345Port

/-! P1345: the cover of every creating and every consuming port. -/
noncomputable section
open Set MeasureTheory Filter Topology CriticalFK.F07
open scoped Classical BigOperators
namespace CriticalFK.P1345
open I01 S08 P881 P799 P965 P1645 P1647 P1514
open P873 (IsCentral)
open P865 (isRing pieceAt pieces_get request_eq)
open P872 (step_data)
open P1648 (Eater port_read)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {c : FiniteChartCode} {z : Ω × MosaicMarks}
  {δ : IntVec c.key.schema.chunks} {y : IntVec c.key.schema.first.length} {n n' : S12.Address} {S T : ℕ → List (ℕ × ℕ)} {B : ℤ}

section read
variable {x : PalmSample} {P : ℝ} {h i : ℕ} {m : MosaicMarks}

theorem read_sweep {t u : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.sweep n t u)) (k : ℕ) {v w}
    (hz : mosaicState x n (requestStep x P (mosaicRequests h) m n t) = some v) (hw : mosaicState x n (requestStep x P (mosaicRequests h) m n u) = some w) :
    chartInterface x P h m (i, false, k) = ((v.freshSides w.disk.boundary)[k]?).getD [] := by
  rw [interface_eq x P hi]
  change ((match mosaicState x n (requestStep x P (mosaicRequests h) m n t), mosaicState x n (requestStep x P (mosaicRequests h) m n u) with
    | some z, some w => z.freshSides w.disk.boundary
    | _, _ => [])[k]?).getD [] = _
  rw [hz, hw]

theorem read_terminal {t : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.terminal n t)) (k : ℕ) {w}
    (hz : mosaicState x n (requestStep x P (mosaicRequests h) m n t) = some w) : chartInterface x P h m (i, false, k) =
      ((if requestStep x P (mosaicRequests h) m n t = 0 ∧ ((mosaicCaller x n).map fun c : FanCaller (ST1.representative x.2.1.1.1) => c.fresh).getD false = true then [w.disk.boundary.zipIdx] else
        [(w.frame.active :: w.frame.left.reverse ++ [w.frame.target]).zipIdx, sideLabels w.frame .right])[k]?).getD [] := by
  rw [interface_eq x P hi]
  change ((match mosaicState x n (requestStep x P (mosaicRequests h) m n t) with
    | some w => if requestStep x P (mosaicRequests h) m n t = 0 ∧ ((mosaicCaller x n).map fun c : FanCaller (ST1.representative x.2.1.1.1) => c.fresh).getD false = true then [w.disk.boundary.zipIdx] else
      [(w.frame.active :: w.frame.left.reverse ++ [w.frame.target]).zipIdx, sideLabels w.frame .right]
    | none => [])[k]?).getD [] = _
  rw [hz]
end read

/-- The size of a terminal at the start is the length of the rim. -/
theorem terminal_rim {i : ℕ} (h : (reqs c)[i]? = some (.terminal n .start)) {j : ℕ} {d} (hd : mosaicCaller (p.finite j z.1) n = some d) :
    obsAt p z (terminalSize c i) j = rimLen (p.finite j z.1) n := by
  have size : ∀ {N : ℕ+} {M : ST1.Decorated N} (D : EmbeddedDisk M) (k : ℕ), (D.rerootAt k).filling.1 = D.filling.1 := by
    intro N M D k; unfold EmbeddedDisk.rerootAt; split <;> rfl
  rw [rimLen_eq hd]
  simp only [obsAt, terminalSize, slotRowValue, pieces_get, pieceAt, h, Option.map_some, Option.bind_some, MosaicPiece.terminalDisk, MosaicPiece.terminalCell,
    readMosaicPiece, MosaicRequest.address, requestStep, P874.requestState_zero hd]
  split <;> simp [PeelState.pointedDisk, size, P874.start]

/-- **A terminal at the start** reads the rim. -/
theorem start_port (H : Ctx p c z δ y) {i : ℕ} (hi : (mosaicRequests c.key.requests)[i]? = some (.terminal n .start)) (k : ℕ)
    (A : RimC p c z δ y 40 S n) : CovP p c z δ y n S fun j => chartInterface (p.finite j z.1) (p.scale j) c.key.requests z.2 (i, false, k) := by
  have E := H.env
  have hnm : Named (mosaicRequests c.key.requests) n := named_of_occurs (occurs_of hi (by rintro ⟨_, _, h⟩; cases h))
  obtain ⟨g, hg⟩ := fresh_fixed E hnm
  obtain ⟨ρ, hρ, L, hL, hc⟩ := A.rim
  have hh : Here p z.1 n := A.live.mono fun _ ⟨d, h, _⟩ => ⟨d, h⟩
  obtain ⟨N, hN, vN⟩ := H.point.terminal i n .start hi
  have vN : VOn p c z δ y (fun j => rimLen (p.finite j z.1) n) N := VOn.congr vN (A.live.mono fun j ⟨d, h, _⟩ => terminal_rim hi h)
  have kN := seen_rim E.set hh
  have C := cls E.set n
  have hn4 : ∀ {a}, a ∈ L false ++ L true → a.2 = ρ ∧ Gd p c z δ y n 70 a.1 ∧ Gd p c z δ y n 70 fun j => a.1 j + ρ * rimLen (p.finite j z.1) n := by
    intro a ha
    have hb : a.2 = ρ ∧ ElR p c z δ y n 50 a := by
      rcases List.mem_append.1 ha with h | h
      all_goals
        obtain ⟨g0, g1, g2, v, g3, g4⟩ := hL _ _ h
        exact ⟨g0, g1, g2, v, g3.trans (by simp [bd]), g4⟩
    obtain ⟨g0, -, g2, v, g3, g4⟩ := hb
    refine ⟨g0, ⟨g2, v, g3.trans (by norm_num), g4⟩, C.add g2 (C.sgn kN hρ), v + ρ * N, ?_, g4.add (vN.sgn hρ)⟩
    have h1 : |ρ * N| ≤ 10 := by rw [Sg.abs hρ]; exact hN
    have h2 := abs_le.1 h1
    have h3 := abs_le.1 g3
    rw [abs_le]; constructor <;> omega
  have zero : Gd p c z δ y n 70 fun _ => 0 := ⟨C.const 0, 0, by norm_num, .const 0⟩
  have mem : ∀ {b : Bool} {a : El}, a ∈ L b → a ∈ L false ++ L true := fun {b a} h => List.mem_append.2 (by cases b; exacts [.inl h, .inr h])
  let up : Prop := g ∨ k = 0
  let Go : ℕ → ℕ → ℕ → Prop := fun j e b => (∃ f ∈ (L false ++ L true).map fun a : El => if up then a.1 else fun j => a.1 j + ρ * rimLen (p.finite j z.1) n,
    (e : ℤ) = f j + (if up then ρ else -ρ) * b) ∨ ∃ a ∈ (L false ++ L true).map fun a : El => ((a.1, fun _ => 0) : (ℕ → ℤ) × (ℕ → ℤ)), (e : ℤ) = a.1 j ∧ (b : ℤ) = a.2 j
  refine ⟨if up then ρ else -ρ, by split_ifs <;> [exact hρ; (rcases hρ with h | h <;> rw [h] <;> simp [Sg])],
    (L false ++ L true).map fun a => if up then a.1 else fun j => a.1 j + ρ * rimLen (p.finite j z.1) n,
    (L false ++ L true).map fun a => (a.1, fun _ => 0), fun f hf => ?_, fun a' ha' => ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hf
    split_ifs
    exacts [(hn4 ha).2.1, (hn4 ha).2.2]
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
    exact ⟨(hn4 ha).2.1, zero⟩
  · filter_upwards [hc, A.live, hg] with j g1 ⟨d, g3, g4, _⟩ hg v e b he hb
    obtain ⟨w, R, hw⟩ := rim_of g3 g4
    have g1 := g1 d g3
    have use : ∀ q : ℕ, d.disk.boundary[q]? = some v → ((up ∧ (q : ℤ) = b) ∨ (¬ up ∧ (q : ℤ) = rimLen (p.finite j z.1) n - b) ∨ (q = 0 ∧ b = 0)) →
        Go j e b := by
      intro q hq h
      obtain ⟨a, ha, h1⟩ := g1 q v e hq he
      have h2 := (hn4 (mem ha)).1
      rcases h with ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨_, List.mem_map.2 ⟨a, mem ha, rfl⟩, by simp only [h0, ite_true]; rw [h1, h2, h]⟩
      · exact .inl ⟨_, List.mem_map.2 ⟨a, mem ha, rfl⟩, by simp only [h0, ite_false]; rw [h1, h2, h]; ring⟩
      · exact .inr ⟨_, List.mem_map.2 ⟨a, mem ha, rfl⟩, by rw [h1]; simp, by simp⟩
    have e1 : chartInterface (p.finite j z.1) (p.scale j) c.key.requests z.2 (i, false, k) =
        ((if d.fresh = true then [w.disk.boundary.zipIdx] else [(w.frame.active :: w.frame.left.reverse ++ [w.frame.target]).zipIdx, sideLabels w.frame .right])[k]?).getD [] := by
      rw [read_terminal hi k (w := w) R.state]
      simp only [requestStep]
      simp only [g3, Option.map_some, Option.getD_some, true_and]
    rw [e1] at hb
    have hg' : d.fresh = true ↔ g := by rw [g3] at hg; simpa using hg
    have hg'' := hg'.2
    have hg' := hg'.1
    by_cases hf : d.fresh = true
    · rw [ite_eq_left hf] at hb
      rcases k with - | k
      · have := List.mem_zipIdx_iff_getElem?.1 (show (v, b) ∈ w.disk.boundary.zipIdx from hb)
        rw [hw] at this
        exact use b this (.inl ⟨.inl (hg' hf), rfl⟩)
      · exact (List.not_mem_nil hb).elim
    · rw [ite_eq_right hf] at hb
      have hng : ¬ g := fun h => hf (hg'' h)
      have h0 : sourceAt (p.finite j z.1) n = 0 := by simp [sourceAt, g3, source_old n g3 (by simpa using hf)]
      have nL : (0 : ℤ) ≤ sideLen (p.finite j z.1) n 0 .left := Int.natCast_nonneg _
      have nR : (0 : ℤ) ≤ sideLen (p.finite j z.1) n 0 .right := Int.natCast_nonneg _
      have hS := R.source
      have hTT := R.target
      have hP := R.per
      have hTe : targetAt (p.finite j z.1) n = sideLen (p.finite j z.1) n 0 .left + 1 := by rcases R.tgt with h | h <;> omega
      have lenL : ((w.frame.sideList .left).length : ℤ) = sideLen (p.finite j z.1) n 0 .left := by rw [sideLen_eq R.state]
      have lenR : ((w.frame.sideList .right).length : ℤ) = sideLen (p.finite j z.1) n 0 .right := by rw [sideLen_eq R.state]
      have act : v = w.frame.active → b = 0 → Go j e b := by
        intro h1 h2
        refine use 0 ?_ (.inr (.inr ⟨rfl, h2⟩))
        have := hS.2.2
        rwa [h0, ← h1] at this
      have slot : ∀ (s : F14.Side) (q : ℕ), (w.frame.sideList s)[q]? = some v → q + b = (w.frame.sideList s).length →
          (match s with | .left => up | .right => ¬ up) → Go j e b := by
        intro s q h1 h2 h0
        obtain ⟨q', h3, h4⟩ := R.side s q v h1
        have h5 := (List.getElem?_eq_some_iff.1 h1).1
        have h6 := (List.getElem?_eq_some_iff.1 h3).1
        have h7 := R.len
        refine use q' h3 ?_
        cases s with
        | left => exact .inl ⟨h0, by simp only [pos] at h4; omega⟩
        | right => exact .inr (.inl ⟨h0, by simp only [pos] at h4; omega⟩)
      rcases k with - | - | k
      · have e2 : (w.frame.active :: w.frame.left.reverse ++ [w.frame.target]).zipIdx = sideLabels w.frame .left ++ [(w.frame.target, w.frame.left.length + 1)] := by
          rw [List.zipIdx_append]
          simp [sideLabels, SlotFrame.sideList]
        change (v, b) ∈ (w.frame.active :: w.frame.left.reverse ++ [w.frame.target]).zipIdx at hb
        rw [e2, List.mem_append, List.mem_singleton] at hb
        rcases hb with hb | hb
        · rcases mem_sideLabels.1 hb with ⟨h1, h2⟩ | ⟨q, h1, h2⟩
          · exact act h2 h1
          · exact slot .left q h2 h1 (.inr rfl)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb
          refine use _ hTT.2.2 (.inl ⟨.inr rfl, ?_⟩)
          rw [Int.toNat_of_nonneg hTT.1, hTe, ← lenL]; simp only [SlotFrame.sideList]; push_cast; ring
      · rcases mem_sideLabels.1 (show (v, b) ∈ sideLabels w.frame .right from hb) with ⟨h1, h2⟩ | ⟨q, h1, h2⟩
        · exact act h2 h1
        · exact slot .right q h2 h1 (by rintro (h | h); exacts [hng h, by omega])
      · exact (List.not_mem_nil hb).elim

/-- **A jump** reads its active slot and, if it is a bridge, the paired slot. -/
theorem jump_port (H : Ctx p c z δ y) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests c.key.requests)[i]? = some r) (hj : r.isJump = true) (k : ℕ)
    (A : SeenC p c z δ y 40 S r.address (.beforeJump i)) :
    CovP p c z δ y r.address S fun j => chartInterface (p.finite j z.1) (p.scale j) c.key.requests z.2 (i, false, k) := by
  have E := H.env
  have F := jump_facts E hi rfl hj
  have hn : Active c r.address := ⟨r, List.mem_of_getElem? hi, rfl, jump_explores hj⟩
  have ca : IsCut c.key.requests r.address (.afterJump i) := .after hi rfl hj
  refine A.port H hn (sideOf k) (jump_live E hi rfl hj) (fun s => ⟨_, ?_, before_val H hi hj s⟩)
    (at1 := fun s j => sideLen (p.finite j z.1) r.address (stp p z.1 c.key.requests z.2 r.address (.afterJump i) j) s + 1) (fun s => ?_) ?_
  · split_ifs <;> norm_num
  · obtain ⟨v, h1, h2⟩ := after_val H hi hj s
    have h3 := abs_le.1 h1
    exact ⟨(cls E.set r.address).addc (seen_len ca s) 1, v + 1, by rw [abs_le]; constructor <;> omega, h2.add (.const 1)⟩
  filter_upwards [F, E.set.legal.at hi] with j ⟨d, x, e, h1, h2, h3, h4, h5, h6, h7⟩ hv w hw v b hb
  cases h4.1.symm.trans hw
  rw [port_read hi] at hb
  simp only [Bool.false_eq_true, ite_false] at hb
  change (v, b) ∈ ((pc p z.1 c.key.requests z.2 i r j).inputs[k]?).getD [] at hb
  by_cases hr : isRing r = true
  · have e1 : (pc p z.1 c.key.requests z.2 i r j).inputs = if (pc p z.1 c.key.requests z.2 i r j).holdsRoot then x.freshSides (e.after.disk.boundary ++ e.child.boundary) else [] := by
      cases r <;> simp only [isRing, Bool.false_eq_true] at hr <;> (unfold MosaicPiece.inputs; rw [request_eq, h5, h6]; rfl)
    rw [e1] at hb
    split_ifs at hb
    · exact reads_fresh hb
    · exact (List.not_mem_nil hb).elim
  · obtain ⟨a, ε, rfl⟩ : ∃ a ε, r = .bridge a ε := by
      cases r with
      | bridge a ε => exact ⟨a, ε, rfl⟩
      | face => exact (hr rfl).elim
      | chunk => exact (hr rfl).elim
      | _ => cases hj
    obtain ⟨e', -, -, k1, -, k2, -⟩ := bridge_dart hv
    have k3 : (mosaicTrace (p.finite j z.1) a)[(pc p z.1 c.key.requests z.2 i (.bridge a ε) j).first]? = some e := by rw [h7]; exact h4.2
    cases k3.symm.trans k1
    obtain ⟨s, q0, hst⟩ : ∃ s q0, e.step = .bridge s q0 := by
      cases hs : e.step with
      | bridge s k => exact ⟨s, k, rfl⟩
      | face s runs => exact (k2 s runs hs).elim
    obtain ⟨-, -, -, k4⟩ := bridge_eats h1 h2 h4.1 h4.2 hst
    obtain ⟨-, -, -, -, -, k5⟩ := step_data h1 h4.2
    have e1 : ((pc p z.1 c.key.requests z.2 i (.bridge a ε) j).inputs[k]?).getD [] =
        ((x.freshSides (e.after.disk.boundary ++ e.child.boundary))[k]?.getD []).map fun a => (a.1, 0) := by
      have : (pc p z.1 c.key.requests z.2 i (.bridge a ε) j).inputs = (x.freshSides (e.after.disk.boundary ++ e.child.boundary)).map fun l => l.map fun a => (a.1, 0) := by
        unfold MosaicPiece.inputs; rw [request_eq, h5, h6]; rfl
      rw [this, List.getElem?_map]
      cases (x.freshSides (e.after.disk.boundary ++ e.child.boundary))[k]? <;> rfl
    rw [e1] at hb
    obtain ⟨⟨v', b'⟩, h8, h9⟩ := List.mem_map.1 hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h9
    have side : ∀ s' : F14.Side, (v', b') ∈ (sideLabels x.frame s').filter (fun a => a.1 ∉ e.after.disk.boundary ++ e.child.boundary) →
        Reads4 x (sideOf k) (fun s => sideLen (p.finite j z.1) a (stp p z.1 c.key.requests z.2 a (.afterJump i) j) s + 1) v' 0 := by
      intro s' h
      obtain ⟨g1, g2⟩ := List.mem_filter.1 h
      rcases mem_sideLabels.1 g1 with ⟨-, g1⟩ | ⟨q, -, g1⟩
      · exact .inl ⟨g1, rfl⟩
      · obtain ⟨rfl, g3⟩ := (k4 s' q v' g1).1 (by simpa using g2)
        refine .inr (.inr (.inl ⟨s', q, g1, ?_, rfl⟩))
        have : mosaicState (p.finite j z.1) a (stp p z.1 c.key.requests z.2 a (.afterJump i) j) = some e.after :=
          (congrArg (mosaicState (p.finite j z.1) a) (after_eq h3)).trans k5
        change (q : ℤ) = (sideLen (p.finite j z.1) a (stp p z.1 c.key.requests z.2 a (.afterJump i) j) s' : ℤ) + 1
        rw [sideLen_eq this, g3]; push_cast; ring
    rcases k with - | - | k
    · exact side .left h8
    · exact side .right h8
    · exact (List.not_mem_nil h8).elim

/-- **Every creating and every consuming port**: the common labels lie on finitely many lines of one slope, or at finitely many places, with bounded values. -/
theorem port_cov (H : Ctx p c z δ y) (hδ : UnitPoint c δ) {i i' : ℕ} {r r' : MosaicRequest} (hi : (mosaicRequests c.key.requests)[i]? = some r)
    (hi' : (mosaicRequests c.key.requests)[i']? = some r') (k k' : ℕ) :
    CovP p c z δ y r'.address (fun j => chartInterface (p.finite j z.1) (p.scale j) c.key.requests z.2 (i, true, k))
      fun j => chartInterface (p.finite j z.1) (p.scale j) c.key.requests z.2 (i', false, k') := by
  have E := H.env
  have hv := E.set.legal.at hi'
  have zero : ∀ s : F14.Side, KK p z.1 c.key.requests z.2 r'.address ((fun _ _ => 0 : F14.Side → ℕ → ℤ) s) ∧
      ∃ v : ℤ, |v| ≤ 11 ∧ VOn p c z δ y ((fun _ _ => 0 : F14.Side → ℕ → ℤ) s) v := fun s =>
    ⟨(cls E.set _).const 0, 0, by norm_num, .const 0⟩
  have empty : (∀ j, chartInterface (p.finite j z.1) (p.scale j) c.key.requests z.2 (i', false, k') = []) →
      CovP p c z δ y r'.address (fun j => chartInterface (p.finite j z.1) (p.scale j) c.key.requests z.2 (i, true, k))
        fun j => chartInterface (p.finite j z.1) (p.scale j) c.key.requests z.2 (i', false, k') := fun h =>
    .none (.of_forall fun j v e b _ hb => by rw [h j] at hb; exact List.not_mem_nil hb)
  have jump : ∀ (hj : r'.isJump = true), CovP p c z δ y r'.address (fun j => chartInterface (p.finite j z.1) (p.scale j) c.key.requests z.2 (i, true, k))
      fun j => chartInterface (p.finite j z.1) (p.scale j) c.key.requests z.2 (i', false, k') := fun hj => by
    have W : Eater p z.1 c.key.requests z.2 i' r' (.beforeJump i') :=
      { get := hi', cen := (by rintro ⟨_, _, rfl⟩; cases hj), fre := (by rintro a rfl; cases hj), work := ⟨hi', rfl, .inr (.inl hj)⟩, cut := .before hi' rfl hj
        first := by
          filter_upwards [hv] with j hv
          simp [stp, requestStep, (jump_first hj hi' hv).1]
        live := jump_live E hi' rfl hj }
    exact jump_port H hi' hj k' (source_seenC H hδ hi k W)
  cases r' with
  | central a b => exact empty fun j => by rw [port_read hi']; rfl
  | fresh a => exact empty fun j => by rw [port_read hi']; rfl
  | sweep a t u =>
    have W : Eater p z.1 c.key.requests z.2 i' (.sweep a t u) t :=
      { get := hi', cen := (by rintro ⟨_, _, h⟩; cases h), fre := (by rintro a h; cases h), work := ⟨hi', rfl, .inl rfl⟩
        cut := .sweep_first (List.mem_of_getElem? hi'), first := .of_forall fun j => rfl
        live := (sweep_states E hi').mono fun j ⟨c, z, w, h1, h2, h3, _⟩ => ⟨c, z, h1, h2, h3⟩ }
    refine (source_seenC H hδ hi k W).port H ⟨_, List.mem_of_getElem? hi', rfl, rfl⟩ (sideOf k') W.live (fun s => (sweep_val H hi' s).1) zero ?_
    filter_upwards [sweep_states E hi'] with j ⟨d, x, w, h1, h2, h3, h4, h5⟩ x' hx v b hb
    cases h3.symm.trans hx
    rw [read_sweep hi' k' h3 h4] at hb
    exact reads_fresh hb
  | terminal a t =>
    have hc : ¬ IsCentral (.terminal a t) := by rintro ⟨_, _, h⟩; cases h
    have hl : Live p z.1 c.key.requests z.2 a t := live_of E hi' hc (hv.mono fun j hj => hj.2.2.1)
    have W : Eater p z.1 c.key.requests z.2 i' (.terminal a t) t :=
      { get := hi', cen := hc, fre := (by rintro a h; cases h), work := ⟨hi', rfl, .inr (.inr ⟨t, rfl⟩)⟩
        cut := .stop (List.mem_of_getElem? hi'), first := .of_forall fun j => rfl, live := hl }
    have A := source_seenC H hδ hi k W
    by_cases ht : t = .start
    · subst ht
      rcases A with A | ⟨A, -⟩ | ⟨A, -⟩
      · refine .none ?_
        filter_upwards [A, hl] with j k1 ⟨d, w, k3, k4, k5⟩ v e b he hb
        refine k1 w k5 v (List.mem_map.2 ⟨_, he, rfl⟩) ?_
        have vw := valid_state k3 k4 k5
        rw [read_terminal hi' k' k5] at hb
        split_ifs at hb
        · rcases k' with - | k'
          · exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 (show (v, b) ∈ w.disk.boundary.zipIdx from hb))
          · exact (List.not_mem_nil hb).elim
        · rcases k' with - | - | k'
          · have := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 (show (v, b) ∈ (w.frame.active :: w.frame.left.reverse ++ [w.frame.target]).zipIdx from hb))
            simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_reverse, List.not_mem_nil, or_false] at this
            refine (mem_boundary vw).2 ?_
            rcases this with h | h | h
            · exact .inl h
            · obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 h
              exact .inr (.inr ⟨.left, q, hq⟩)
            · exact .inr (.inl h)
          · refine (mem_boundary vw).2 ?_
            rcases mem_sideLabels.1 (show (v, b) ∈ sideLabels w.frame .right from hb) with ⟨-, h2⟩ | ⟨q, -, h2⟩
            · exact .inl h2
            · exact .inr (.inr ⟨.right, q, h2⟩)
          · exact (List.not_mem_nil hb).elim
      · exact start_port H hi' k' A
      · obtain ⟨j, hj⟩ := A.exists; exact (Nat.lt_irrefl _ hj).elim
    · refine A.port H ⟨_, List.mem_of_getElem? hi', rfl, by cases t <;> first | rfl | exact (ht rfl).elim⟩ (sideOf k') hl (terminal_val H hi' ht) zero ?_
      filter_upwards [hv] with j h1 w hw v b hb
      have h7 : 0 < stp p z.1 c.key.requests z.2 a t j := h1.2.2.2.2 ht
      rw [read_terminal hi' k' hw, ite_eq_right (fun h => h7.ne' h.1)] at hb
      rcases k' with - | - | k'
      · have e2 : (w.frame.active :: w.frame.left.reverse ++ [w.frame.target]).zipIdx = sideLabels w.frame .left ++ [(w.frame.target, w.frame.left.length + 1)] := by
          rw [List.zipIdx_append]
          simp [sideLabels, SlotFrame.sideList]
        change (v, b) ∈ (w.frame.active :: w.frame.left.reverse ++ [w.frame.target]).zipIdx at hb
        rw [e2, List.mem_append, List.mem_singleton] at hb
        rcases hb with hb | hb
        · exact reads_side (s := .left) hb
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb
          exact .inr (.inr (.inr ⟨rfl, rfl⟩))
      · exact reads_side (s := .right) hb
      · exact (List.not_mem_nil hb).elim
  | bridge a ε => exact jump rfl
  | face a ε => exact jump rfl
  | chunk a ε t u => exact jump rfl

end CriticalFK.P1345
