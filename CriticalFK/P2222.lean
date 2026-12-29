import CriticalFK.P2222Jump
import CriticalFK.P2178Plan

/-! P2222: `P2178.Gap6`, the interfaces of terminals, and pieces without interfaces. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2222
open I01 S08 P1153 P1374 P966 P1548 P2153 P2178 P2177
open P598 (nodeAt sideOf perimOf lifeOf signOf sourceOf kid)
open P2036 (nd)
open P1995 (TreeName)
open P2067 (CutAt)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {u : MosaicMarks}

theorem nd_of {v : SurfaceInput} {a : S12.Address} {p : S12.PrimaryNode} (h : nodeAt v a = some p) : nd v a = p := by
  unfold P2036.nd; rw [P2036.nodeAt_inr h]; rfl

/-- The same state in both languages. -/
theorem state_eq {x : PalmSample} {A a : S12.Address} (hf : mosaicCaller x A = finiteCaller x a) (N : ℕ) : mosaicState x A N = requestState x a N := by
  unfold mosaicState requestState; rw [hf]

/-- The steps of a begin have the limit time. -/
theorem stop_of (S : Site y ω u) {a : S12.Address} {f : ℕ → ℕ} {s : ℝ≥0} (h : StartAt y.primary ω a (nd (surfaceInput y ω) a) f s) : P1823.Stop y.primary ω a (nd (surfaceInput y ω) a) 1 f s := by
  refine ⟨h.tendsto S.mark.base (S.node a), fun hG => ?_⟩
  rcases h with ⟨h, -⟩ | ⟨-, h1, h2⟩
  · exact absurd h hG
  · exact ⟨_, h1, h2.mono fun j hj => by omega⟩

/-- A caller is fresh from some size on, or never. -/
theorem fresh_iff (S : Site y ω u) {A a : S12.Address} (hf : P873.Follows y.primary ω A a) :
    ∀ᶠ j in atTop, (((mosaicCaller (y.primary.finite j ω) A).map fun c : FanCaller (ST1.representative (y.primary.finite j ω).2.1.1.1) => c.fresh).getD false = true ↔ sourceOf (nd (surfaceInput y ω) a) ≠ 0) := by
  have T := S.fit.sam.typ
  filter_upwards [P964.fresh_fin T.conv (T.keyed a), hf] with j h1 h2
  rw [h2]
  refine (iff_of_eq (congrArg (fun o : Option Bool => o.getD false = true) h1)).trans ?_
  rw [Option.getD_some, decide_eq_true_iff]
  rfl

/-- Only the start is at time 0. -/
theorem start_of_zero (S : Site y ω u) {q : MosaicRequests} {A a : S12.Address} {t : MosaicTime} (h : CutAt (surfaceInput y ω) q u A a true t 0) : t = .start := by
  cases t with
  | start => rfl
  | stop => exact h.elim
  | mark lo hi k => exact absurd h.2.1 (lt_irrefl _)
  | beforeJump i => exact absurd h.1 (by simp)
  | afterJump i =>
    obtain ⟨-, n, k, _, _, _, -, -, -, -, -, hb⟩ := h
    exact absurd (P1153.G_zero _) ((P2066.facts_of S.fit).jump_of hb).1

variable {b : Block Ω}

/-- **Terminals.** -/
theorem rest_of (S : Site y b.ω b.u) (hl : P1311.Legal y.primary b.ω b.u b.h) (hS : ∀ᶠ j in atTop, (finiteMosaicPieces (y.primary.finite j b.ω) (y.primary.scale j) b.h b.u).Pairwise MosaicPiece.Separate)
    (e : surfaceInput y b.ω = b.r.1.1) {i : ℕ} {a : S12.Address} {c : P1548.Stop} (hR : Reads (surfaceInput y b.ω) (mosaicRequests b.h) b.u i (.rest a c)) : ∀ s p, c.At b.r.1.1 a s → nodeAt b.r.1.1 a = some p →
      (s = 0 → sourceOf p ≠ 0 → Shown y (b.face y (i,false,0)) (fun j => RimAt y b.ω j a) (perimOf p) ∧ b.Reach y (i,false,1) 0) ∧
      (¬ (s = 0 ∧ sourceOf p ≠ 0) → ∃ F : ℕ → ℕ, P1823.Stop y.primary b.ω a p 1 F s ∧ ∀ k : Fin 2, Shown y (b.face y (i,false,(k : ℕ))) (fun j => SlotAt y b.ω j a (F j) k) (sideOf p k s)) := by
  intro s p hs hp
  rw [← e] at hs hp
  obtain rfl := nd_of hp
  obtain ⟨A, t, hr, hb, hF⟩ := hR
  have hP : Tendsto y.primary.scale atTop atTop := S.mark.base.scale
  have hf : P873.Follows y.primary b.ω A a := P2135.follows_of S.fit hl hr hb
  obtain ⟨s', c1, -⟩ := P2135.terminal_shape S.fit hl hS S.quiet hr hb
  have FT := P2135.tree_fine S.fit
  obtain rfl : s' = s := P2148.at_only FT (stop_from FT c1 hF) hs
  have hfr := fresh_iff S hf
  have hst : ∀ᶠ j in atTop, ∃ z, mosaicState (y.primary.finite j b.ω) A (requestStep (y.primary.finite j b.ω) (y.primary.scale j) (mosaicRequests b.h) b.u A t) = some z :=
    (hl.at hr).mono fun j hj => Option.isSome_iff_exists.1 hj.2.2.1
  constructor
  · rintro rfl h0
    obtain rfl := start_of_zero S c1
    have rd : ∀ᶠ j in atTop, ∃ d, finiteCaller (y.primary.finite j b.ω) a = some d ∧ ∀ k, b.face y (i,false,k) j = ([d.disk.boundary.zipIdx][k]?).getD [] := by
      filter_upwards [hst, hfr, hf] with j ⟨z, hz⟩ h1 h2
      cases hd : mosaicCaller (y.primary.finite j b.ω) A with
      | none => simp [mosaicState, hd] at hz
      | some d =>
        refine ⟨d, h2.symm.trans hd, fun k => ?_⟩
        have hz' : z = P874.start _ d := Option.some.inj (hz.symm.trans (P874.requestState_zero hd))
        unfold Block.face
        rw [P1345.read_terminal hr k hz, ite_eq_left ⟨rfl, h1.2 h0⟩, hz']; rfl
    constructor
    · have hN := P1860.perim_limit S.fit.sam.fine a
      have ep : P594.perimOf ((y.primary.limit b.ω).tree a) = perimOf (nd (surfaceInput y b.ω) a) := by rw [S.node a]; rfl
      rw [ep] at hN
      refine shown_of hP hN ?_
      filter_upwards [rd] with j ⟨d, h1, h2⟩
      have h3 : P594.diskPerimeter a (y.primary.finite j b.ω) = d.disk.boundary.length := by
        rw [P656.boundary_length]; simp [P594.diskPerimeter, h1]
      have h4 : b.face y (i,false,0) j = d.disk.boundary.zipIdx := h2 0
      rw [h4, List.length_zipIdx, h3]
      refine ⟨le_rfl, by omega, fun n ℓ _ => ?_⟩
      rw [List.mem_zipIdx_iff_getElem?]
      exact ⟨fun h => ⟨d, h1, h⟩, fun ⟨d', h5, h6⟩ => by cases h1.symm.trans h5; exact h6⟩
    · refine reach_zero hP 0 ?_
      filter_upwards [rd] with j ⟨d, h1, h2⟩
      rw [h2 1]; rfl
  · intro h0
    have q1 := start_at S hf c1
    refine ⟨_, stop_of S q1, fun k => ?_⟩
    have hN : Tendsto (fun j => (P1311.sd (P1311.fs (y.primary.finite j b.ω) a (requestStep (y.primary.finite j b.ω) (y.primary.scale j) (mosaicRequests b.h) b.u A t)) k : ℝ) / y.primary.scale j) atTop
        (𝓝 (sideOf (nd (surfaceInput y b.ω) a) k s')) := start_sides S q1 k
    refine shown_of hP hN ?_
    filter_upwards [hst, hfr, hf, hl.at hr] with j ⟨z, hz⟩ h1 h2 hv
    have h3 : ¬ (requestStep (y.primary.finite j b.ω) (y.primary.scale j) (mosaicRequests b.h) b.u A t = 0 ∧
        ((mosaicCaller (y.primary.finite j b.ω) A).map fun c : FanCaller (ST1.representative (y.primary.finite j b.ω).2.1.1.1) => c.fresh).getD false = true) := by
      rintro ⟨h4, h5⟩
      by_cases ht : t = .start
      · subst ht
        exact h0 ⟨c1.2, h1.1 h5⟩
      · exact (show 0 < requestStep _ _ _ _ _ _ from hv.2.2.2.2 ht).ne' h4
    have h4 := P1311.state_sides h2 hz
    have hsl : ∀ n ℓ, SlotAt y b.ω j a (requestStep (y.primary.finite j b.ω) (y.primary.scale j) (mosaicRequests b.h) b.u A t) k n ℓ ↔ (sideLabels z.frame (sideName k))[n]? = some (ℓ,n) := fun n ℓ => by
      constructor
      · rintro ⟨z', h5, h6⟩
        rw [← state_eq h2, hz] at h5
        cases h5; exact h6
      · exact fun h => ⟨z, (state_eq h2 _).symm.trans hz, h⟩
    have mem : ∀ (s : F14.Side) (n ℓ : ℕ), (ℓ,n) ∈ sideLabels z.frame s ↔ (sideLabels z.frame s)[n]? = some (ℓ,n) := fun s n ℓ => by
      unfold sideLabels
      rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zipIdx]
      cases (z.frame.active :: (z.frame.sideList s).reverse)[n]? <;> simp
    have hF : b.face y (i,false,(k : ℕ)) j = (([(z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx, sideLabels z.frame .right])[(k : ℕ)]?).getD [] := by
      unfold Block.face
      rw [P1345.read_terminal hr k hz, ite_eq_right h3]
    rw [hF, ← h4]
    simp only [hsl]
    fin_cases k
    · have e2 : (z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx = sideLabels z.frame .left ++ [(z.frame.target, z.frame.left.length + 1)] := by
        rw [List.zipIdx_append]
        simp [sideLabels, SlotFrame.sideList]
      change z.frame.left.length ≤ ((z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx).length ∧
        ((z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx).length ≤ z.frame.left.length + 2 ∧
        ∀ n ℓ, n < z.frame.left.length → ((ℓ,n) ∈ (z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx ↔ (sideLabels z.frame .left)[n]? = some (ℓ,n))
      refine ⟨by simp; omega, by simp, fun n ℓ hn => ?_⟩
      rw [e2, List.mem_append, List.mem_singleton, mem]
      refine or_iff_left fun h => ?_
      have := (Prod.mk.inj h).2
      omega
    · change z.frame.right.length ≤ (sideLabels z.frame .right).length ∧ (sideLabels z.frame .right).length ≤ z.frame.right.length + 2 ∧
        ∀ n ℓ, n < z.frame.right.length → ((ℓ,n) ∈ sideLabels z.frame .right ↔ (sideLabels z.frame .right)[n]? = some (ℓ,n))
      refine ⟨by simp [sideLabels, SlotFrame.sideList], by simp [sideLabels, SlotFrame.sideList], fun n ℓ _ => mem _ _ _⟩

/-- **A jump consumes no length.** -/
theorem jump_quiet (S : Site y b.ω b.u) (hl : P1311.Legal y.primary b.ω b.u b.h) {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests b.h)[i]? = some r) (hj : r.isJump = true) {f : Bool} {ε : ℚ}
    (hε : P1995.jumpOf r = some (f,ε)) {a : S12.Address} (hb : TreeName (surfaceInput y b.ω) r.address a) : Quiet y b i false := by
  have hf : P873.Follows y.primary b.ω r.address a := P2135.follows_of S.fit hl hr hb
  obtain ⟨n, k, τ, hJ⟩ := P2135.jump_request S.fit hl hr hb hε
  obtain ⟨hB, I, hI, hd, -⟩ := P2136.jump_step S.fit hf hJ
  have big := P1514.ring_large S.mark.base (S.node a) hf ((P2066.facts_of S.fit).jump_of hB).1 hI 2
  intro k _
  refine reach_zero S.mark.base.scale 2 ?_
  filter_upwards [hl.at hr, hd, big] with j h1 h2 h3
  obtain ⟨-, -, h4, -⟩ := P1647.jump_read hr hj h1
  have h5 : I j = (readMosaicPiece (y.primary.finite j b.ω) (y.primary.scale j) (mosaicRequests b.h) b.u i r).first := Option.some.inj (h2.symm.trans h4)
  exact jump_short hr hj h1 (fun e s runs h6 h7 => h3 e s runs (h5 ▸ h6) h7) k

/-- One good sample. -/
theorem lasts_of (S : Site y b.ω b.u) (hl : P1311.Legal y.primary b.ω b.u b.h) (hS : ∀ᶠ j in atTop, (finiteMosaicPieces (y.primary.finite j b.ω) (y.primary.scale j) b.h b.u).Pairwise MosaicPiece.Separate)
    (e : surfaceInput y b.ω = b.r.1.1) (hR : ReadsAll b.r.1.1 b.h b.u b.J b.π) : Lasts y b := by
  have hP : Tendsto y.primary.scale atTop atTop := S.mark.base.scale
  intro p i P hs
  have R : Reads (surfaceInput y b.ω) (mosaicRequests b.h) b.u i P := by
    obtain ⟨l1, e1⟩ := List.getElem?_eq_some_iff.1 hs.1
    obtain ⟨l2, e2⟩ := List.getElem?_eq_some_iff.1 hs.2
    rw [e, ← e1, ← e2]
    exact List.Forall₂.get hR l1 l2
  cases P with
  | sweep => trivial
  | rest a c =>
    refine ⟨?_, fun s p' h1 h2 _ _ => rest_of S hl hS e R s p' h1 h2⟩
    obtain ⟨A, t, hr, -⟩ := R
    exact quiet_nil hP fun k j => by
      unfold Block.face; rw [P1648.port_read hr]; simp only [ite_true, MosaicPiece.outputs, P865.request_eq]; rfl
  | bridge a n =>
    obtain ⟨A, ε, hr, hb, -⟩ := R
    exact ⟨jump_quiet S hl hr rfl rfl hb, quiet_nil hP fun k j => by
      unfold Block.face; rw [P1648.port_read hr]; simp only [ite_true, MosaicPiece.outputs, P865.request_eq]; rfl⟩
  | slice a n c d =>
    obtain ⟨A, ε, t, t', hr, hb, -⟩ := R
    exact jump_quiet S hl hr rfl rfl hb
  | central c d =>
    obtain ⟨t, t', hr, -⟩ := R
    exact quiet_nil hP fun k j => by
      unfold Block.face; rw [P1648.port_read hr]; simp only [Bool.false_eq_true, ite_false, MosaicPiece.inputs, P865.request_eq]; rfl

/-- `P2178.Gap6`, from the two named steps about the tree. -/
theorem Gap6_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P2178.Gap6 := by
  intro Ω _ _ y hy q hq K W hK hKW
  refine ⟨{ω | ∀ᵐ u ∂mosaicMarkLaw, Site y ω u}, univ, site_ae h1 h3 hy, .of_forall fun _ => trivial, fun ω hω r _ e => ?_⟩
  filter_upwards [hω] with u S c J π H
  obtain ⟨bound, hb⟩ := H.1.1.2.1
  have hc : ∀ᶠ j in atTop, c.1.Realized (y.primary.finite j ω) (y.primary.scale j) u := hb.mono fun j hj => hj.2
  exact lasts_of (b := ⟨ω,r,u,c,J,π⟩) S (hc.mono fun j hj => hj.1.2.1) (hc.mono fun j hj => hj.1.2.2.1) e H.2.2.1

end CriticalFK.P2222
#print axioms CriticalFK.P2222.Gap6_of
