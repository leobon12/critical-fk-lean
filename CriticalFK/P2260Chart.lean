import CriticalFK.P2260Pass
import CriticalFK.P2261
import CriticalFK.P2183Read
import CriticalFK.P2252

/-! P2260, part 6 (one chart). `Landed`: a requested bridge has a partner slot, which lies inside of one side of one ring; its edge tends to the point z of the jump. `meets_iff`: the bridge and a passage have a single slot at a place x ≠ 0
if and only if the interface is on the side of the jump and the partner slot stands in the passage at x. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2260
open I01 S08 P1153 P1374 P1644 P1548 P2153 P2179 P2250 P2180
open P143 (Val leftNeBot)
open P1798 (ev_lt)
open P598 (nodeAt sideOf perimOf sourceOf lifeOf kid BornAt)
open P2178 (SlotAt RimAt Goes Spent Rises sideName trace Sweeps)
open P1823 (Stop)
open P2220 (side_len stay)
open P2036 (nd)
open P2148 (tt)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {v : ℕ → ℕ} {b : Block Ω} {V : S12.Address → K13.Visit}

/-- **A point of accumulation of a sequence of edges.** -/
theorem see (h : ∀ᶠ j in atTop, (trace y ω j (v j)).Nonempty) : ∃ z, ∀ A : ℕ → Set ST1.Sphere, (∀ᶠ j in atTop, trace y ω j (v j) ⊆ A j) → z ∈ spatialUpperLimit A := by
  obtain ⟨z₀, hz₀⟩ : ∃ w : ℕ → ST1.Sphere, ∀ᶠ j in atTop, w j ∈ trace y ω j (v j) := by
    obtain ⟨j, p, hp⟩ := h.exists
    exact ⟨fun j => if h : (trace y ω j (v j)).Nonempty then h.some else p, h.mono fun j h => by simp only [dite_eq_left h]; exact h.some_mem⟩
  obtain ⟨z, -, φ, h1, h2⟩ := isCompact_univ.tendsto_subseq (x := z₀) fun _ => mem_univ _
  refine ⟨z, fun A hA => mem_iInter.2 fun k => mem_closure_of_tendsto h2 ?_⟩
  filter_upwards [h1.tendsto_atTop.eventually (hz₀.and (hA.and (eventually_ge_atTop k)))] with n ⟨a1, a2, a3⟩
  exact mem_iUnion₂.2 ⟨φ n, a3, a2 a1⟩

theorem sit_trace {a : S12.Address} {j N h ℓ : ℕ} {s : F14.Side} (H : P2253.Nice (y.primary.finite j ω) 0 a) (h1 : Sit (y.primary.finite j ω) a N s h ℓ) : (trace y ω j ℓ).Nonempty := by
  obtain ⟨c, -, d, -, hd⟩ := sit_dart H h1
  obtain ⟨p, hp⟩ := P1492.trace_nonempty d
  exact ⟨_, mem_image_of_mem _ (mem_iUnion₂.2 ⟨d, hd, hp⟩)⟩

/-- What is used of one chart with its block. -/
structure Chart (y : RawSurfaceData Ω) (b : Block Ω) (V : S12.Address → K13.Visit) : Prop where
  still : Still y b.ω
  tidy : P2262.Tidy y b.ω
  site : P2177.Site y b.ω b.u
  shown : P2183.Site y b.ω b.r V b.u
  env : P1647.Env y.primary b.ω b.h b.u
  marks : Set3 y.primary b.ω b.u
  real : ∀ᶠ j in atTop, b.e.1.Realized (y.primary.finite j b.ω) (y.primary.scale j) b.u
  reads : ReadsAll b.r.1.1 b.h b.u b.J b.π
  proper : ∀ P ∈ b.π, Proper b.r.1.1 P

namespace Chart
variable (C : Chart y b V)
include C

theorem input : surfaceInput y b.ω = b.r.1.1 := C.shown.input
theorem legal : P1311.Legal y.primary b.ω b.u b.h := C.real.mono fun _ hj => hj.1.2.1
theorem sweeps : Sweeps y b := P2221.sweeps_of C.site C.real C.input C.reads

theorem reads_at {p i : ℕ} {P : Part} (h : b.Spot p i P) : Reads b.r.1.1 (mosaicRequests b.h) b.u i P := by
  obtain ⟨l1, m1⟩ := List.getElem?_eq_some_iff.1 h.1
  obtain ⟨l2, m2⟩ := List.getElem?_eq_some_iff.1 h.2
  have := (List.forall₂_iff_get.1 C.reads).2 p l1 l2
  simp only [List.get_eq_getElem, m1, m2] at this
  exact this

/-- The passage at its last step. -/
theorem pass_at {p i : ℕ} {a : S12.Address} {c d : P1548.Stop} (hp : b.Spot p i (.sweep a c d)) {s t : ℝ≥0} (hs : c.At b.r.1.1 a s) (ht : d.At b.r.1.1 a t) :
    ∃ A τ τ', (mosaicRequests b.h)[i]? = some (.sweep A τ τ') ∧ ∃ H : ℕ → ℕ, Stop y.primary b.ω a (nd (surfaceInput y b.ω) a) 0 H t ∧ ∀ k : Fin 2, ∀ᶠ j in atTop, ∀ w d, (w,d) ∈ b.face y (i,true,(k : ℕ)) j → 0 < d →
      d ≤ len y.primary b.ω a j (H j) k ∧ Sit (y.primary.finite j b.ω) a (H j) (P1798.sg k) (len y.primary b.ω a j (H j) k - d) w := by
  have e := C.input
  have S := C.site
  obtain ⟨A, τ, τ', hr, hA, k1, k2⟩ := C.reads_at hp
  have F := P2177.fine_at S e
  have hA' : P1995.TreeName (surfaceInput y b.ω) A a := e ▸ hA
  obtain ⟨s₁, t₁, c1, c2, -⟩ := P2177.sweep_out S C.real hr hA'
  obtain rfl := P2148.at_only F (P2177.stop_from F (e ▸ c1) k1) hs
  obtain rfl := P2148.at_only F (P2177.stop_to F (e ▸ c2) k2) ht
  have hf : P873.Follows y.primary b.ω A a := P2135.follows_of S.fit C.legal hr hA'
  refine ⟨A, τ, τ', hr, P1647.stp y.primary b.ω b.h b.u A τ', P2221.stop_stop S.mark.base (S.node a) (P2177.stop_at S hf c2), fun k => ?_⟩
  filter_upwards [P1647.sweep_states C.env hr, hf] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ hf w' d' hd h0
  have e1 : b.face y (i,true,(k : ℕ)) j = (sideLabels w.frame (P1798.sg k)).filter fun a => a.1 ∉ z.disk.boundary := by
    unfold Block.face
    rw [sweep_face hr k, P1647.newLabels_eq h3 h4]
  rw [e1] at hd
  rw [P873.state_same hf] at h4
  have e2 := side_len (i := k) h4
  rcases P1647.mem_sideLabels.1 (List.mem_filter.1 hd).1 with ⟨h6, -⟩ | ⟨h', h6, h7⟩
  · omega
  · have e2 : (w.frame.sideList (P1798.sg k)).length = len y.primary b.ω a j (P1647.stp y.primary b.ω b.h b.u A τ' j) k := e2
    rw [e2] at h6
    refine ⟨by omega, w, h4, ?_⟩
    rw [← h7]; congr 1; omega

end Chart

/-- **A bridge which lands.** -/
structure Landed (y : RawSurfaceData Ω) (b : Block Ω) (j₀ : ℕ) (c : S12.Address) (m : ℕ) (κ : Fin 2) (τ : ℝ≥0) (I v : ℕ → ℕ) (g : S12.Address) (x : ℝ) (n : ℕ → ℕ) (z : ST1.Sphere) : Prop where
  neg : (nd (surfaceInput y b.ω) (kid c m)).2.1 = false
  kid : P1847.Kid y.primary b.ω c (nd (surfaceInput y b.ω) c) τ I m
  gone : ∀ᶠ j in atTop, ∃ e, (requestTrace (y.primary.finite j b.ω) c)[I j]? = some e ∧ Sit (y.primary.finite j b.ω) c (I j) (P1798.sg κ) (len y.primary b.ω c j (I j + 1) κ + 1) (v j) ∧ v j ∉ e.after.disk.boundary ++ e.child.boundary
  face : ∀ᶠ j in atTop, (v j,0) ∈ b.face y (j₀,false,(κ : ℕ)) j
  only : ∀ {p i : ℕ} {P : Part}, b.Spot p i P → IsSweep P → ∀ k l : Fin 2, ∀ᶠ j in atTop, ∀ w d, (w,d) ∈ b.face y (i,true,(k : ℕ)) j → 0 < d → (w,0) ∈ b.face y (j₀,false,(l : ℕ)) j → l = κ ∧ w = v j
  side : Sides (surfaceInput y b.ω) g (roof (surfaceInput y b.ω) c)
  pos : 0 < x
  lt : x < size (surfaceInput y b.ω) g (roof (surfaceInput y b.ω) c)
  num : Goes y n x
  ring : ∀ᶠ j in atTop, P2179.Ring y b.ω j g (roof (surfaceInput y b.ω) c) (n j) (v j)
  body : body b.r (.bridge c m) = {z}
  see : ∀ A : ℕ → Set ST1.Sphere, (∀ᶠ j in atTop, trace y b.ω j (v j) ⊆ A j) → z ∈ spatialUpperLimit A

theorem Chart.landed (C : Chart y b V) {q j₀ : ℕ} {c : S12.Address} {m : ℕ} (hq : b.Spot q j₀ (.bridge c m)) {κ : Fin 2} {τ : ℝ≥0} (hb : BornAt (surfaceInput y b.ω) c m κ τ) :
    ∃ I v g x n z, Landed y b j₀ c m κ τ I v g x n z := by
  have S := C.still
  have hR := C.reads_at hq
  obtain ⟨A, ε, hr, hA, hk⟩ := id hR
  have hf : P873.Follows y.primary b.ω A c := P2135.follows_of C.site.fit C.legal hr (C.input ▸ hA)
  have hk' : P1995.Picks (surfaceInput y b.ω) c false ε (b.u.2[j₀]?.getD 0) m := C.input ▸ hk
  have hs : (nd (surfaceInput y b.ω) (kid c m)).2.1 = false := by
    obtain ⟨_, ⟨_, q₁, -, h2, h3, -⟩, -⟩ := hk'
    cases Option.some.inj ((S.calm.ready.facts.node_at _).symm.trans h2)
    exact h3
  have hJ := P2151.jump_is (h := b.h) C.site.fit C.shown.busy ⟨_, _, _, hr, rfl, rfl, hk'⟩ hb
  obtain ⟨I, hI, H⟩ := bridge_ev S C.legal hr hf hs hJ
  simp only [← exists_and_left] at H
  obtain ⟨v, H⟩ := H.choice
  have gone : ∀ᶠ j in atTop, ∃ e, (requestTrace (y.primary.finite j b.ω) c)[I j]? = some e ∧ Sit (y.primary.finite j b.ω) c (I j) (P1798.sg κ) (len y.primary b.ω c j (I j + 1) κ + 1) (v j) ∧ v j ∉ e.after.disk.boundary ++ e.child.boundary :=
    H.mono fun j ⟨z, e, _, h1, h2, h3, h4, _⟩ => ⟨e, h2, h3, h4⟩
  have face : ∀ᶠ j in atTop, (v j,0) ∈ b.face y (j₀,false,(κ : ℕ)) j := H.mono fun j ⟨z, e, _, h1, h2, h3, h4, h5⟩ => (h5 κ _ _).2 ⟨rfl, .inr ⟨rfl, rfl⟩⟩
  obtain ⟨⟨g, x, n, h1, h2, h3, h4, h5⟩, -⟩ := land C.tidy S hb hs hI (gone.mono fun j ⟨e, _, h, _⟩ => h)
  obtain ⟨z, hz⟩ := see (y := y) (ω := b.ω) (v := v) (by filter_upwards [gone, nice0 S c] with j ⟨e, _, h, _⟩ h' using sit_trace h' h)
  have bd : body b.r (.bridge c m) = {P2148.point (tt b.r) V c τ} := by
    have hb' : BornAt b.r.1.1 c m κ τ := C.input ▸ hb
    obtain ⟨t0, t1⟩ := P2148.born_alive hb'
    rw [P2148.bridge_body C.shown.fine.tree hb', ← P2148.turn_point C.shown.fine t0 t1]
  have hz1 : z ∈ body b.r (.bridge c m) := by
    rw [← P2183.bridge_piece C.shown (C.proper _ (List.mem_of_getElem? hq.2)) hR]
    have hA : P2176.Admitted y b := C.real.mono fun j hj => hj.1
    refine P2176.rim_sub hA j₀ (κ : ℕ) false 0 1 ?_
    rw [P2178.rim_part]
    refine hz _ ?_
    filter_upwards [face, S.calm.fit.sam.fine.base.scale.eventually_gt_atTop 0] with j h h'
    exact fun q hq => mem_iUnion₂.2 ⟨(v j,0), ⟨h, by simp, by simpa using h'.le⟩, hq⟩
  refine ⟨I, v, g, x, n, z, hs, hI, gone, face, fun {p i P} hp hP k l => ?_, h1, h2, h3, h4, h5, ?_, hz⟩
  · have hP := And.intro hP (C.reads_at hp)
    cases P with
    | sweep a c' d' =>
      obtain ⟨-, B, σ, σ', hB, -⟩ := hP
      filter_upwards [H, not_active C.env C.marks hB hr rfl rfl k, hf] with j ⟨z, e, h0, q1, q2, q3, q4, q5⟩ q6 hf w d m1 m2 m3
      obtain ⟨-, q7 | q7⟩ := (q5 l _ _).1 m3
      · subst q7
        refine absurd (q6 z d ?_ m1) m2.ne'
        change mosaicState _ A (requestStep _ _ _ _ A _) = _
        rw [h0, P873.state_same hf]; exact q1
      · exact q7
    | _ => exact hP.1.elim
  · rw [bd] at hz1 ⊢
    rw [mem_singleton_iff.1 hz1]

/-- **Single slots of a passage and a jump.** -/
theorem Chart.bridge_of_meets (C : Chart y b V) {p i q j₀ : ℕ} {P Q : Part} (hp : b.Spot p i P) (hq : b.Spot q j₀ Q) (hP : IsSweep P) (hQ : Jumps Q) (k l : Fin 2) {x : ℝ} (h0 : x ≠ 0)
    (M : Meets y.primary.scale (b.face y (i,true,(k : ℕ))) (b.face y (j₀,false,(l : ℕ))) x) : ∃ c m, Q = .bridge c m := by
  cases Q with
  | bridge c m => exact ⟨c, m, rfl⟩
  | slice c m e f =>
    exfalso
    obtain ⟨A, ε, t, t', hr, -⟩ := C.reads_at hq
    cases P with
    | sweep a c' d' =>
      obtain ⟨B, σ, σ', hB, -⟩ := C.reads_at hp
      obtain ⟨d, h1, h2⟩ := M
      refine h0 (tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_))
      filter_upwards [h2, not_active C.env C.marks hB hr rfl rfl k, P2261.ring_input C.env hr rfl (l : ℕ)] with j ⟨w, m1, m2⟩ q1 q2
      obtain ⟨z, q3, q4⟩ := q2 _ m2
      rw [q1 z (d j) q3 (by rw [q4]; exact m1)]; simp
    | _ => exact hP.elim
  | _ => exact hQ.elim

theorem Landed.meets_iff {j₀ m : ℕ} {c g : S12.Address} {κ : Fin 2} {τ : ℝ≥0} {I n : ℕ → ℕ} {x₁ : ℝ} {z : ST1.Sphere} (D : Landed y b j₀ c m κ τ I v g x₁ n z) (hP : Tendsto y.primary.scale atTop atTop) {p i : ℕ} {P : Part}
    (hp : b.Spot p i P) (hs : IsSweep P) (k l : Fin 2) {x : ℝ} (h0 : x ≠ 0) :
    Meets y.primary.scale (b.face y (i,true,(k : ℕ))) (b.face y (j₀,false,(l : ℕ))) x ↔ l = κ ∧ ∃ d, Goes y d x ∧ ∀ᶠ j in atTop, (v j,d j) ∈ b.face y (i,true,(k : ℕ)) j := by
  constructor
  · rintro ⟨d, h1, h2⟩
    have x0 : 0 < x := lt_of_le_of_ne (ge_of_tendsto h1 ((hP.eventually_gt_atTop 0).mono fun j hj => div_nonneg (Nat.cast_nonneg _) hj.le)) h0.symm
    have key : ∀ᶠ j in atTop, l = κ ∧ (v j,d j) ∈ b.face y (i,true,(k : ℕ)) j := by
      filter_upwards [h2, D.only hp hs k l, h1.eventually_const_lt x0] with j ⟨w, m1, m2⟩ q1 q2
      have : 0 < d j := Nat.pos_of_ne_zero fun h => by rw [h] at q2; simp at q2
      obtain ⟨e1, e2⟩ := q1 _ _ m1 this m2
      exact ⟨e1, e2 ▸ m1⟩
    exact ⟨key.exists.choose_spec.1, d, h1, key.mono fun j h => h.2⟩
  · rintro ⟨rfl, d, h1, h2⟩
    exact ⟨d, h1, by filter_upwards [h2, D.face] with j a b using ⟨_, a, b⟩⟩

end CriticalFK.P2260
#print axioms CriticalFK.P2260.Chart.landed
#print axioms CriticalFK.P2260.Chart.bridge_of_meets
#print axioms CriticalFK.P2260.Landed.meets_iff
