import CriticalFK.P2066
import CriticalFK.P2067Names

/-! P2135, part 1: the cuts of a chart in the tree, at one good sample. A mosaic address names the caller which its finite callers follow (`follows_of`); a designated step belongs to a child, born at the limit time
of the step (`jump_time`); a legal cut stands at the limit time of its steps (`cut_at`). No exploration is used: births are jumps (`P2066.Facts`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2135
open S08 I01 P1153 P1374 P1160
open P594 (perimOf)
open P2036 (nd)
open P1995 (Picks TreeName jumpOf)
open P2067 (JumpIs CutAt RingCut Alive TreeFine)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

theorem kid_inj {v : SurfaceInput} (F : P2066.Facts v) (a : S12.Address) : Function.Injective fun k => perimOf (v.1 (P873.child a k)) :=
  (strictAnti_nat_of_succ_lt (F.tree.anti a)).injective

/-- Births of a caller are apart, from the facts of the tree. -/
theorem tree_fine (S : P1860.Fit x ω) : TreeFine (surfaceInput x ω) := by
  have F := P2066.facts_of S
  refine ⟨fun a i i' k k' τ h h' => ?_, fun a i k k' τ τ' h h' => ?_, fun a ε hε => ?_, fun a => ?_⟩
  · exact kid_inj F a ((F.jump_of h).2.trans (F.jump_of h').2.symm)
  · exact F.tree.ties a τ τ' (F.jump_of h).1 ((F.jump_of h).2.symm.trans (F.jump_of h').2)
  · have hfin := finite_big (path (nd (surfaceInput x ω) a)) (life (nd (surfaceInput x ω) a)).toNNReal hε
    choose τ h1 h2 using F.tree.kid a
    have inj : Function.Injective τ := fun i j e => kid_inj F a (by simp only [h2, e])
    refine (hfin.preimage inj.injOn).subset ?_
    rintro i ⟨c, hc, hlt⟩
    rw [P2066.kid_child] at hc
    cases Option.some.inj ((F.node_at _).symm.trans hc)
    rw [F.perim, h2] at hlt
    refine ⟨?_, hlt.le⟩
    have := F.tree.last a _ (h1 i)
    rw [← ENNReal.coe_toNNReal (F.tree.top a)] at this
    exact_mod_cast this.le
  · have G0 := node_good S.sam.fine.good (F.tree.node a)
    exact ⟨_, F.node_at a, G0.life_pos, G0.start⟩

/-- **The finite callers of a name follow the caller of the tree.** -/
theorem follows_of (S : P1860.Fit x ω) {h : ℕ} {u : MosaicMarks} (hl : P1311.Legal x.primary ω u h) {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r)
    {b : S12.Address} (hb : TreeName (surfaceInput x ω) r.address b) : P873.Follows x.primary ω r.address b := by
  obtain ⟨a, h1, h2⟩ := (P2066.request_names S hl hr).1 r.address.length
  rw [List.take_length] at h1 h2
  rwa [P2067.name_unique (tree_fine S) _ hb h2]

/-- Two addresses with the same finite callers. -/
theorem follows_unique (S : P1860.Fit x ω) {n a b : S12.Address} (h : P873.Follows x.primary ω n a) (h' : P873.Follows x.primary ω n b) : a = b := by
  obtain ⟨j, h1, h2⟩ := ((P1866.code_ev S.sam.fine.full h).and (P1866.code_ev S.sam.fine.full h')).exists
  exact Encodable.encode_injective (h1.symm.trans h2)

/-- **A jump request cuts off a child.** -/
theorem jump_request (S : P1860.Fit x ω) {h : ℕ} {u : MosaicMarks} (hl : P1311.Legal x.primary ω u h) {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r)
    {b : S12.Address} (hb : TreeName (surfaceInput x ω) r.address b) {f : Bool} {ε : ℚ} (hj : jumpOf r = some (f, ε)) :
    ∃ n k τ, JumpIs (surfaceInput x ω) (mosaicRequests h) u i r.address b n k τ := by
  obtain ⟨a, n, -, h2, h3, -⟩ := (P2066.request_names S hl hr).2 f ε hj
  obtain rfl := P2067.name_unique (tree_fine S) _ hb h2
  have ha : P1311.asks r = some (r.address, ε, f) := by
    cases r <;> simp only [jumpOf, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hj <;> obtain ⟨rfl, rfl⟩ := hj <;> rfl
  have hε : 0 < ε := P1311.Positive.asks hl.positive (List.mem_of_getElem? hr) ha
  obtain ⟨τ, ⟨k, c, h4, -⟩, -⟩ := id h3
  exact ⟨n, k, τ, r, f, ε, hr, rfl, hj, hε, h3, h4⟩

/-- **A designated step is the birth of a child**, at the limit time of the steps. -/
theorem jump_time (S : P1860.Fit x ω) {h : ℕ} {u : MosaicMarks} (hl : P1311.Legal x.primary ω u h) {A b : S12.Address} (hf : P873.Follows x.primary ω A b) {i : ℕ}
    (hd : ∀ᶠ j in atTop, (designatedStep (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests h) u A i).isSome) :
    ∃ (I : ℕ → ℕ) (τ : ℝ≥0) (n : ℕ) (k : Fin 2), At x.primary ω b (nd (surfaceInput x ω) b) I τ ∧ JumpIs (surfaceInput x ω) (mosaicRequests h) u i A b n k τ ∧
      ∀ᶠ j in atTop, designatedStep (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests h) u A i = some (I j) := by
  have F := P2066.facts_of S
  obtain ⟨j₀, h0⟩ := hd.exists
  obtain ⟨r, hr, f, ε, hj, ha, hD⟩ : ∃ r, (mosaicRequests h)[i]? = some r ∧ ∃ f ε, jumpOf r = some (f, ε) ∧ r.address = A ∧
      ∀ (X : PalmSample) (P : ℝ), designatedStep X P (mosaicRequests h) u A i = (mosaicJumpIndices X A P ε f)[u.2[i]?.getD 0]? := by
    unfold designatedStep at h0 ⊢
    cases hr : (mosaicRequests h)[i]? with
    | none => simp [hr] at h0
    | some r =>
      cases r <;> simp only [hr, Option.isSome_none, Bool.false_eq_true] at h0
      all_goals
        split_ifs at h0 with hb
        · subst hb
          exact ⟨_, rfl, _, _, rfl, rfl, fun X P => by simp⟩
        · simp at h0
  have hε : 0 < ε := P1311.Positive.asks (b := A) (f := f) hl.positive (List.mem_of_getElem? hr) (by
    subst ha
    cases r <;> simp only [jumpOf, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hj <;> obtain ⟨rfl, rfl⟩ := hj <;> rfl)
  obtain ⟨I, τ, n, h1, h2, -, h4, h5⟩ := P2066.select S b hε (cut := (ε : ℝ)) (by exact_mod_cast hε.le) (fun _ _ => Iff.rfl) (f := f) (r := u.2[i]?.getD 0)
    ((hd.and hf).frequently.mono fun j ⟨q1, q2⟩ => by rwa [hD, jumps_same q2] at q1)
  obtain ⟨σ, ⟨k, c, hb, -⟩, -⟩ := id h5
  obtain ⟨g1, g2⟩ := F.jump_of hb
  obtain rfl : σ = τ := F.tree.ties b σ τ g1 (g2.symm.trans h4)
  refine ⟨I, σ, n, k, h1, ⟨r, f, ε, hr, ha, hj, hε, h5, hb⟩, ?_⟩
  filter_upwards [h2, hf] with j q1 q2
  rw [hD, jumps_same q2, q1]

/-- **A legal cut stands at the limit time of its steps.** The wrong ends are excluded by hypothesis: they come from `Separate`. -/
theorem cut_at (S : P1860.Fit x ω) {h : ℕ} {u : MosaicMarks} (hl : P1311.Legal x.primary ω u h) (hm : Quiet (x.primary.limit ω) u) {A b : S12.Address}
    (hf : P873.Follows x.primary ω A b) {t : MosaicTime} (hV : ∀ᶠ j in atTop, ValidTime (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests h) u A t)
    {s : ℝ≥0} (hs : Tendsto (fun j => (requestStep (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests h) u A t : ℝ) / F05.peelingTime (x.primary.scale j)) atTop (𝓝 (s : ℝ)))
    {late : Bool} (h1 : late = true → ∀ i, t ≠ .beforeJump i) (h2 : late = false → t ≠ .start ∧ ∀ i, t ≠ .afterJump i) :
    CutAt (surfaceInput x ω) (mosaicRequests h) u A b late t s := by
  have F := P2066.facts_of S
  have g := S.sam.fine.base
  have hv : (x.primary.limit ω).tree b = .inr (nd (surfaceInput x ω) b) := F.tree.node b
  cases t with
  | start =>
    refine ⟨by cases late; exacts [absurd rfl (h2 rfl).1, rfl], ?_⟩
    have h3 := tendsto_nhds_unique hs (tendsto_const_nhds.congr fun j => show (0:ℝ) = _ by simp [requestStep])
    exact NNReal.coe_eq_zero.1 h3
  | stop => obtain ⟨j, hj⟩ := hV.exists; exact absurd rfl hj.2.1
  | mark lo hi k =>
    obtain ⟨j, hj⟩ := hV.exists
    obtain ⟨q1, q2, q3, -⟩ := hj.1
    have hpos : 0 < mosaicTime u (.mark lo hi k) := q1.trans_lt q3
    have h4 := (tendsto_nat_floor_mul_div_atTop (R := ℝ) hpos.le).comp (T_atTop g.scale)
    have e : (s : ℝ) = mosaicTime u (.mark lo hi k) := tendsto_nhds_unique hs (h4.congr fun j => by
      simp only [Function.comp, requestStep]; rw [mul_comm])
    refine ⟨e, NNReal.coe_pos.1 (e ▸ hpos), fun n l hb => (F.jump_of hb).1 ?_⟩
    have h5 := (hm lo hi k q2 b _ hv).1
    rwa [← e, Real.toNNReal_coe] at h5
  | beforeJump i =>
    obtain ⟨I, τ, n, k, q1, q2, q3⟩ := jump_time S hl hf (i := i) (hV.mono fun j hj => hj.2.2 i (.inl rfl))
    have e : s = τ := NNReal.coe_injective (tendsto_nhds_unique hs ((at_tendsto g hv q1).congr' (q3.mono fun j hj => by
      simp only [requestStep, hj, Option.getD_some])))
    exact ⟨by cases late; exacts [rfl, absurd rfl (h1 rfl i)], n, k, e ▸ q2⟩
  | afterJump i =>
    obtain ⟨I, τ, n, k, q1, q2, q3⟩ := jump_time S hl hf (i := i) (hV.mono fun j hj => hj.2.2 i (.inr rfl))
    have h4 := (at_tendsto g hv q1).add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (T_atTop g.scale))
    rw [add_zero] at h4
    have e : s = τ := NNReal.coe_injective (tendsto_nhds_unique hs (h4.congr' (q3.mono fun j hj => by
      simp only [requestStep, hj, Option.map_some, Option.getD_some]; push_cast; rw [add_div])))
    exact ⟨by cases late; exacts [absurd rfl ((h2 rfl).2 i), rfl], n, k, e ▸ q2⟩

/-- A time up to the end of life which is a limit of legal steps lies before the end. -/
theorem alive_at (S : P1860.Fit x ω) {b : S12.Address} {s : ℝ≥0} (h1 : (s : ℝ) ≤ (life (nd (surfaceInput x ω) b)).toReal) (h2 : (s : ℝ) ≠ (life (nd (surfaceInput x ω) b)).toReal) :
    Alive (surfaceInput x ω) b s := by
  have F := P2066.facts_of S
  exact ⟨_, F.node_at b, P1860.before_life (F.tree.top b) (h1.lt_of_ne h2)⟩

/-- The cut of a ring. -/
theorem ring_cut {u : MosaicMarks} (hf : P1867.Fair u) {t : MosaicTime} (h1 : t.Interior u) (h2 : t.isJumpCut = false) (h3 : mosaicTime u t ≤ 1) : RingCut u t (mosaicTime u t) := by
  cases t with
  | start => rfl
  | stop => rfl
  | beforeJump i => cases h2
  | afterJump i => cases h2
  | mark lo hi k =>
    obtain ⟨q1, q2, q3, -⟩ := h1
    have q4 : (lo : ℝ) < hi := by exact_mod_cast q2
    refine ⟨rfl, q1.trans_lt q3, h3.lt_of_ne fun h => hf.irrational k ((1 - lo) / (hi - lo)) ?_⟩
    simp only [mosaicTime] at h
    have : (hi : ℝ) - lo ≠ 0 := by linarith
    push_cast
    field_simp
    linarith

end CriticalFK.P2135
