import CriticalFK.P1548Plan
import CriticalFK.P2104
import CriticalFK.P2136
import CriticalFK.P2137
import CriticalFK.P1995Use
import CriticalFK.P2067Rel
import CriticalFK.P2067Tree

/-! P2151: **places**. At one good sample a request which asks for a part of the input (`P1548.Reads`) shows exactly this part (`place`), for all marks and all lists, also those which are no charts. Jumps are left out: they show at most one point. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2151
open I01 P598 P1548 P1995
open K13 (Data IsExploration jointInput)
open P2067 (Toured CutAt RingCut JumpIs Alive Shape)
open P1153 (path G)
open P2036 (nd)
open P1996 (span)

/-- What is used of a good sample ω with its explored input r. -/
structure Good {Ω : Type} [MeasurableSpace Ω] (y : RawSurfaceData Ω) (ω : Ω) (r : Full) : Prop where
  input : surfaceInput y ω = r.1.1
  fit : P1860.Fit y ω
  seen : P1867.Seen y.primary ω
  busy : ∀ a, P2110.Busy (P1160.val (y.primary.limit ω) a)
  tour : ∃ V, Toured r.1.1 r.2 V

/-- Good samples are met by `Pairs`. -/
theorem good_pairs (H : P1860.CutInputs) (h1 : S48.TreeExists) (h3 : S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} (hy : IsSurface .free y)
    {q : Kernel I01.SurfaceInput Data} (hq : IsExploration q (inputLaw y)) (hF : FieldInputMeasurable) : Pairs y q (Good y) := by
  refine ⟨{ω | P1860.Fit y ω ∧ P1867.Seen y.primary ω ∧ ∀ a, P2110.Busy (P1160.val (y.primary.limit ω) a)},{r | ∃ V, Toured r.1.1 r.2 V},?_,?_,?_⟩
  · filter_upwards [P1860.fit_ae h1 h3 hy, P2110.busy_ae h1 h3 (P1621.kind_of_surface hy)] with ω a b using ⟨a.1,a.2,b⟩
  · filter_upwards [P1995.joint_shown hF hy hq, P1995.joint_nice H hF hy hq] with r a b using P2067.toured a b
  · rintro ω ⟨a1,a2,a3⟩ r hr h
    exact ⟨h,a1,a2,a3,hr⟩

section sample
variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {r : Full}

/-- A cutoff which selects a child by its rank is positive: births of both signs accumulate at the time 0. -/
theorem picks_pos (S : P1860.Fit y ω) (hB : ∀ a, P2110.Busy (P1160.val (y.primary.limit ω) a)) {a : S12.Address} {f : Bool} {cut : ℝ} {ρ i : ℕ} (h : Picks (surfaceInput y ω) a f cut ρ i) : 0 < cut := by
  by_contra hc
  have F := P2066.facts_of S
  obtain ⟨τ,⟨k,c,h1,-⟩,hr⟩ := h
  have h0 : 0 < τ := by obtain ⟨_,_,-,-,-,h,-⟩ := h1; exact h
  have hb : ∀ m : ℕ, (∃ τ : ℝ≥0, (τ : ℝ) < 1 / ((m : ℝ) + 1) ∧ 0 < G (path (nd (surfaceInput y ω) a)) τ) ∧ ∃ τ : ℝ≥0, (τ : ℝ) < 1 / ((m : ℝ) + 1) ∧ G (path (nd (surfaceInput y ω) a)) τ < 0 := by
    have := hB a
    unfold P2110.Busy P1160.val at this
    rw [show (y.primary.limit ω).tree a = _ from F.tree.node a] at this
    exact this
  have hinf := P2110.early_infinite hb f h0
  have hex : ∀ σ ∈ {σ : ℝ≥0 | σ < τ ∧ G (path (nd (surfaceInput y ω) a)) σ ≠ 0 ∧ decide (0 < G (path (nd (surfaceInput y ω) a)) σ) = f},
      ∃ i', (∃ k, BornAt (surfaceInput y ω) a i' k σ) ∧ ∃ τ' < τ, ∃ k c, BornAt (surfaceInput y ω) a i' k τ' ∧ nodeAt (surfaceInput y ω) (kid a i') = some c ∧ c.2.1 = f ∧ cut < perimOf c := by
    rintro σ ⟨s1,s2,s3⟩
    obtain ⟨n,hn⟩ := F.tree.jump a σ s2
    obtain ⟨k,hk⟩ := F.born_of s2 hn
    refine ⟨n,⟨k,hk⟩,σ,s1,k,nd (surfaceInput y ω) (P873.child a n),hk,by rw [P2066.kid_child]; exact F.node_at _,by rw [F.sign a n σ s2 hn, s3],?_⟩
    rw [F.perim, hn]
    exact (not_lt.1 hc).trans_lt (abs_pos.2 s2)
  choose! g g1 g2 using hex
  have hinj : InjOn g {σ : ℝ≥0 | σ < τ ∧ G (path (nd (surfaceInput y ω) a)) σ ≠ 0 ∧ decide (0 < G (path (nd (surfaceInput y ω) a)) σ) = f} := by
    intro σ hσ σ' hσ' he
    obtain ⟨k,hk⟩ := g1 σ hσ
    obtain ⟨k',hk'⟩ := g1 σ' hσ'
    rw [← he] at hk'
    exact P2136.once S hk hk'
  have := (hinf.image hinj).mono (t := {i' | ∃ τ' < τ, ∃ k c, BornAt (surfaceInput y ω) a i' k τ' ∧ nodeAt (surfaceInput y ω) (kid a i') = some c ∧ c.2.1 = f ∧ cut < perimOf c}) (by rintro _ ⟨σ,hσ,rfl⟩; exact g2 σ hσ)
  rw [← Set.encard_eq_top_iff] at this
  rw [this] at hr
  exact absurd hr (by simp)

variable (S : P1860.Fit y ω) (hB : ∀ a, P2110.Busy (P1160.val (y.primary.limit ω) a)) {h : ℕ} {u : MosaicMarks}
include S hB

/-- A request which reads a jump designates the child, whose birth is anywhere it is. -/
theorem jump_is {A a : S12.Address} {j i : ℕ} (hr : ReadsJump (surfaceInput y ω) (mosaicRequests h) u.2 A a j i) {k : Fin 2} {t : ℝ≥0} (hb : BornAt (surfaceInput y ω) a i k t) :
    JumpIs (surfaceInput y ω) (mosaicRequests h) u j A a i k t := by
  obtain ⟨r,f,ε,h1,h2,h3,h4⟩ := hr
  exact ⟨r,f,ε,h1,h2,h3,by exact_mod_cast picks_pos S hB h4,h4,hb⟩

theorem cut_from {A a : S12.Address} {t : MosaicTime} {e : Stop} {s : ℝ≥0} (hr : ReadsFrom (surfaceInput y ω) (mosaicRequests h) u A a t e) (he : e.At (surfaceInput y ω) a s) :
    CutAt (surfaceInput y ω) (mosaicRequests h) u A a true t s := by
  cases t <;> cases e <;> simp only [ReadsFrom] at hr
  · obtain ⟨-,-,h3⟩ := hr
    obtain ⟨rfl,h4,h5⟩ := he
    exact ⟨h3.symm,h4,h5⟩
  · exact ⟨rfl,he⟩
  · obtain ⟨k,hk⟩ := he
    exact ⟨rfl,_,k,jump_is S hB hr hk⟩

theorem cut_to {A a : S12.Address} {t : MosaicTime} {e : Stop} {s : ℝ≥0} (hr : ReadsTo (surfaceInput y ω) (mosaicRequests h) u A a t e) (he : e.At (surfaceInput y ω) a s) :
    CutAt (surfaceInput y ω) (mosaicRequests h) u A a false t s := by
  cases t <;> cases e <;> simp only [ReadsTo] at hr
  · obtain ⟨-,-,h3⟩ := hr
    obtain ⟨rfl,h4,h5⟩ := he
    exact ⟨h3.symm,h4,h5⟩
  · obtain ⟨k,hk⟩ := he
    exact ⟨rfl,_,k,jump_is S hB hr hk⟩

omit S hB in
theorem ring_cut {t : MosaicTime} {e : Cut} (hr : ReadsCut u t e) (he : e.Inner) : RingCut u t e.pos := by
  cases t <;> cases e <;> simp only [ReadsCut] at hr
  · exact ⟨hr.2.2.symm,he.1,he.2⟩
  · rfl
  · rfl

end sample

/-- The arc of a ring is the same for all visits. -/
theorem arc_eq {r : Full} {V : S12.Address → K13.Visit}
    (T : Toured r.1.1 r.2 V) {b : S12.Address} {φ ψ : ℝ} {X : Set ST1.Sphere} (hX : ∀ V, Toured r.1.1 r.2 V → X = P2067.ringPath r.1.1 r.2 V b '' Icc φ ψ) : arc r b φ ψ = X := by
  ext z
  constructor
  · rintro ⟨V',⟨h1,h2⟩,hz⟩
    rw [hX V' ⟨T.shown,T.nice,h1,h2⟩]
    exact hz
  · intro hz
    exact ⟨V,⟨T.tour,T.nodes⟩,by rw [hX V T] at hz; exact hz⟩

/-- **Places.** The request number n shows the part which it asks for; jumps are left out. -/
theorem place {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {r : Full} (g : Good y ω r) {h n : ℕ} {u : MosaicMarks} {P : Part} (hP : Proper r.1.1 P) (hR : Reads r.1.1 (mosaicRequests h) u n P)
    (hj : ∀ a i, P ≠ .bridge a i) : pieceAt y h (ω,u) n = body r P := by
  obtain ⟨hi,S,S',hB,V,T⟩ := g
  have T' : Toured (surfaceInput y ω) r.2 V := hi ▸ T
  cases P with
  | bridge a i => exact absurd rfl (hj a i)
  | sweep a e f =>
    obtain ⟨A,t,t',h1,h2,h3,h4⟩ := hR
    obtain ⟨s,s',p,p1,p2,p3,p4,p5⟩ := hP
    rw [← hi] at h2 h3 h4 p1 p2 p3
    have key := P2136.piece_limit S h1 (P2136.follows_of S _ a h2) rfl (ρ := P2067.ringPath (surfaceInput y ω) r.2 V) (T := span (surfaceInput y ω) a s s')
      ⟨s,s',cut_from S hB h3 p2,cut_to S hB h4 p3,p4,⟨p,p1,p5⟩,rfl⟩
    rw [key]
    ext z
    refine ⟨fun hz => ⟨s,s',hi ▸ p2,hi ▸ p3,hi ▸ hz⟩,?_⟩
    rintro ⟨s₁,s₂,q1,q2,q3⟩
    rw [← hi] at q1 q2 q3
    have only : ∀ {e : Stop} {s s₁ : ℝ≥0}, e.At (surfaceInput y ω) a s → e.At (surfaceInput y ω) a s₁ → s = s₁ := by
      intro e s s₁ k1 k2
      cases e with
      | start => exact k1.trans k2.symm
      | mark k τ => exact k1.1.trans k2.1.symm
      | jump i => obtain ⟨_,k1⟩ := k1; obtain ⟨_,k2⟩ := k2; exact P2136.once S k1 k2
    rwa [only p2 q1, only p3 q2]
  | rest a e =>
    obtain ⟨A,t,h1,h2,h3⟩ := hR
    obtain ⟨s,p,p1,p2,p3,-⟩ := hP
    rw [← hi] at h2 h3 p1 p2
    have key := P2136.piece_limit S h1 (P2136.follows_of S _ a h2) rfl (ρ := P2067.ringPath (surfaceInput y ω) r.2 V) (T := P598.rest .marks (surfaceInput y ω) a s)
      ⟨s,cut_from S hB h3 p2,⟨p,p1,p3⟩,rfl⟩
    rw [key]
    ext z
    refine ⟨fun hz => ⟨s,hi ▸ p2,hi ▸ hz⟩,?_⟩
    rintro ⟨s₁,q1,q3⟩
    rw [← hi] at q1 q3
    have : s = s₁ := by
      cases e with
      | start => exact p2.trans q1.symm
      | mark k τ => exact p2.1.trans q1.1.symm
      | jump i => obtain ⟨_,k1⟩ := p2; obtain ⟨_,k2⟩ := q1; exact P2136.once S k1 k2
    rwa [this]
  | slice a i e f =>
    obtain ⟨A,ε,t,t',h1,h2,h3,h4,h5⟩ := hR
    obtain ⟨⟨k,τ,c,p1,p2,p3⟩,p4,p5,p6⟩ := hP
    refine (arc_eq T fun V₁ T₁ => ?_).symm
    rw [← hi] at h2 h3 p1 T₁ ⊢
    refine P2137.shape_set S S' T₁ h1 rfl h2 ⟨i,k,τ,e.pos,f.pos,?_,ring_cut h4 p4,ring_cut h5 p5,p6,rfl⟩
    exact ⟨_,true,ε,h1,rfl,rfl,by exact_mod_cast picks_pos S hB h3,h3,p1⟩
  | central e f =>
    obtain ⟨t,t',h1,h4,h5⟩ := hR
    obtain ⟨p4,p5,p6⟩ := hP
    refine (arc_eq T fun V₁ T₁ => ?_).symm
    rw [← hi] at T₁ ⊢
    exact P2137.shape_set S S' T₁ h1 rfl (b := []) rfl ⟨e.pos,f.pos,ring_cut h4 p4,ring_cut h5 p5,p6,rfl⟩

end CriticalFK.P2151
#print axioms CriticalFK.P2151.place
#print axioms CriticalFK.P2151.good_pairs
