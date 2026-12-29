import CriticalFK.P2037
import CriticalFK.P2005
import CriticalFK.P2042Firm
import CriticalFK.P1991Contacts
import CriticalFK.P2028Plan

/-! P2275, part 1: **the branches of one caller on the sphere** (`Fork`): pieces are open without slits, different pieces are disjoint; where a target i leaves the branch to j, the two branches had the same pieces before,
and the piece which the branch to i cuts off there contains all later pieces of the branch to j and misses the piece on which i stays. `forks_ae`: for all callers of almost every exploration. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open IGBlueprint hiding jump
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2275
open CriticalFK.I01
open S07 (branchPath sidePath sideJump IsJump jumpComponent)
open K13 (Met Data Input IsExploration)
open P1552 (Full Visits life track side jump piece)
open P1991 (Down Passes)
open P1862 (marks filling br Piece Stay between)
open P2042 (Reg)
open S10 (childDomain)

/-- **One caller with all its branches.** -/
structure Fork (D : Data) (n : ℕ) : Prop where
  region : Reg (S11.callerRegion (K13.alone D.1) 0 n)
  sub : ∀ j σ u, piece D n j σ u ⊆ S11.callerRegion (K13.alone D.1) 0 n
  reg : ∀ j σ (u : ℝ≥0), 0 < u → (u : ℝ≥0∞) < life D n j → jump D n j σ u ≠ 0 → Reg (piece D n j σ u)
  disj : ∀ j σ (u : ℝ≥0) σ' (u' : ℝ≥0), 0 < u → (u : ℝ≥0∞) < life D n j → jump D n j σ u ≠ 0 → 0 < u' → (u' : ℝ≥0∞) < life D n j → jump D n j σ' u' ≠ 0 →
    (u,σ) ≠ (u',σ') → Disjoint (piece D n j σ u) (piece D n j σ' u')
  single : ∀ j u, jump D n j .left u = 0 ∨ jump D n j .right u = 0
  dead : ∀ j σ (u : ℝ≥0), ¬(u : ℝ≥0∞) < life D n j → side D n j σ u = 0
  cont : ∀ j, ContinuousOn (track D n j) {u | (u : ℝ≥0∞) < life D n j}
  before : ∀ j σ t, Down D n j σ t → ∀ i, Passes D n j σ t i → ∀ q < t, 0 < q → ∀ τ, jump D n i τ q = jump D n j τ q ∧ piece D n i τ q = piece D n j τ q
  apart : ∀ j σ t, Down D n j σ t → ∀ i, Passes D n j σ t i → ∀ τ, jump D n i τ t ≠ 0 → Disjoint (piece D n i τ t) (piece D n j σ t)
  rest : ∀ j σ t, Down D n j σ t → ∀ i, Passes D n j σ t i → (t : ℝ≥0∞) < life D n i ∧ ∃ τ, jump D n i τ t ≠ 0 ∧
    ∀ (u : ℝ≥0) ρ, t < u → (u : ℝ≥0∞) < life D n j → jump D n j ρ u ≠ 0 → piece D n j ρ u ⊆ piece D n i τ t

section
variable {r : P1832.Tour} {n : ℕ}

theorem passes_stay (j i : ℕ) (σ : S07.Side) (t : ℝ≥0) :
    Passes r.2 n j σ t i ↔ Stay (marks r n) (P1862.height r n) (filling r n) j (t,σ) i := by cases σ <;> exact Iff.rfl

theorem fork_of (hq : S11.ValidQuantumChart K13.depth (K13.alone r.2.1).1 0 n) (F : P2005.Fan (marks r n) (P1862.height r n) (filling r n))
    {f : ℕ → ℕ → ℝ≥0} (S : P2037.Split (marks r n) (P1862.height r n) (filling r n) f) (B : ∀ j, P2042.Firm (K13.branchOf r.2.1 n j))
    (N : ∀ i j e e' k k', Piece (marks r n) (P1862.height r n) (filling r n) j e k → ¬0 < sideJump (branchPath (br (marks r n) (P1862.height r n) (filling r n) j)) e.2 e.1 →
      Stay (marks r n) (P1862.height r n) (filling r n) j e i → e.1 < e'.1 → Piece (marks r n) (P1862.height r n) (filling r n) i e' k' → childDomain k' ⊆ childDomain k) :
    Fork r.2 n := by
  have hf : P223.Fits (K13.quantum r.2.1 n) (K13.caller r.2.1 n).node.domain := P1864.fits_of hq
  have E : P229.Emb (K13.quantum r.2.1 n).embed := P229.fits_emb hf
  have hR : Reg ((K13.quantum r.2.1 n).embed '' Metric.ball 0 1) := by
    have := P2067.fits_regular hf
    rw [P104.ball_eq] at this; exact this
  have im := fun j σ u => P2037.piece_image (r := r) n j σ u
  have got : ∀ j σ (u : ℝ≥0), 0 < u → (u : ℝ≥0∞) < life r.2 n j → jump r.2 n j σ u ≠ 0 → ∃ k, Piece (marks r n) (P1862.height r n) (filling r n) j (u,σ) k ∧
      piece r.2 n j σ u = (K13.quantum r.2.1 n).embed '' childDomain k := fun j σ u h0 h1 h2 => by
    have hj := (P2005.jump_iff (r := r) h0 h1).1 h2
    obtain ⟨k,hk⟩ := P229.component_some (F.matched j) hj
    exact ⟨k,⟨hj,hk⟩,P2005.piece_eq (e := (u,σ)) ⟨hj,hk⟩⟩
  have inj : ∀ {A C : Set ℂ}, A ⊆ Metric.ball 0 1 → C ⊆ Metric.ball 0 1 → Disjoint A C → Disjoint ((K13.quantum r.2.1 n).embed '' A) ((K13.quantum r.2.1 n).embed '' C) := fun hA hC h => by
    rw [disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    exact disjoint_left.1 h hx (E.inj (Metric.ball_subset_closedBall (hC hy)) (Metric.ball_subset_closedBall (hA hx)) e ▸ hy)
  -- the separation of i from j
  have sep : ∀ j σ t, Down r.2 n j σ t → ∀ i, Passes r.2 n j σ t i → j ≠ i ∧ f j i = t := fun j σ t h i hp =>
    S.of_stay j i (t,σ) ⟨h.1,h.2.1,h.2.2.ne⟩ ((passes_stay j i σ t).1 hp)
  refine ⟨hR,fun j σ u => ?_,fun j σ u h0 h1 h2 => ?_,fun j σ u σ' u' h0 h1 h2 h0' h1' h2' hne => ?_,fun j => (F.corner j).2.2.2.2.2.2,fun j σ u hu => ?_,fun j => P2005.track_cont F j,
    fun j σ t h i hp q hq h0 τ => ?_,fun j σ t h i hp τ hj => ?_,fun j σ t h i hp => ?_⟩
  · rw [im]; exact image_mono (S.inside j σ u)
  · obtain ⟨k,hk,e⟩ := got j σ u h0 h1 h2
    rw [e]
    obtain ⟨m,hm,-⟩ := P229.component_mem hk.2
    exact P2042.reg_image E.cont.continuousOn E.inj hR (F.inside j _ k hk).2.1 ((B j).reg m k hm)
  · obtain ⟨k,hk,e⟩ := got j σ u h0 h1 h2
    obtain ⟨k',hk',e'⟩ := got j σ' u' h0' h1' h2'
    rw [e, e']
    exact inj (F.inside j _ k hk).2.1 (F.inside j _ k' hk').2.1 (S.disj j _ _ k k' hk hk' hne)
  · have := (F.corner j).2.2.2.2.2.1 u (not_lt.1 hu)
    show S07.coordinate σ ((branchPath (br (marks r n) (P1862.height r n) (filling r n) j)).2.val u) = 0
    rw [this]; cases σ <;> rfl
  · obtain ⟨h1,h2⟩ := sep j σ t h i hp
    have h3 := ((S.agree j i h1 q (h2 ▸ hq) q le_rfl).2 τ).2 h0
    exact ⟨h3.1.symm,by rw [im, im, h3.2]⟩
  · obtain ⟨k,hk,e⟩ := got j σ t h.1 h.2.1 h.2.2.ne
    obtain ⟨hl,hd⟩ := F.early i j _ k hk (not_lt.2 (show jump r.2 n j σ t ≤ 0 from h.2.2.le)) ((passes_stay j i σ t).1 hp)
    obtain ⟨k',hk',e'⟩ := got i τ t h.1 hl hj
    rw [e, e']
    exact inj (F.inside i _ k' hk').2.1 (F.inside j _ k hk).2.1 (hd _ k' hk' le_rfl)
  · obtain ⟨h1,h2⟩ := sep j σ t h i hp
    obtain ⟨τ,s1,s2,s3⟩ := S.stay i j h1.symm
    rw [S.symm i j, h2] at s1 s2 s3
    refine ⟨s1.2.1,τ,s1.2.2,fun u ρ hu hl hj => ?_⟩
    obtain ⟨k,hk,e⟩ := got i τ t h.1 s1.2.1 s1.2.2
    obtain ⟨k',hk',e'⟩ := got j ρ u (h.1.trans hu) hl hj
    rw [e, e']
    exact image_mono (N j i _ _ k k' hk (not_lt.2 s2.le) s3 hu hk')

variable {Λ : Measure Input} [IsProbabilityMeasure Λ] {q : Kernel Input Data}

/-- **All callers of almost every exploration.** -/
theorem forks_ae (H : P2005.Inputs) (hΛ : K13.OnSphere Λ) (hq : IsExploration q Λ) : ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n, Met r.2.1 n → Fork r.2 n := by
  have C := H.cut
  filter_upwards [hq.shown, P1902.Gap3_of H.sphere H.walls Λ q inferInstance hΛ hq, P2005.fan_callers H hΛ hq, P2042.firm_ae ⟨C,H.meas,H.law⟩ hq,
    P1862.transfer P472.limit4 (P2037.split_ae C.h53' C.mixed C.dense C.clock H.fork) Λ q inferInstance hΛ hq,
    P1862.transfer P472.limit4 (P1904.Gap5_of C.h53' C.mixed C.dense C.clock H.fork) Λ q inferInstance hΛ hq] with r a1 a2 a3 a4 a5 a6 n hn
  obtain ⟨k,hk⟩ := a2.2 n hn
  obtain ⟨f,hf⟩ := a5 n hn k hk
  exact fork_of (a1.charts n hn) (a3 n hn) hf (fun j => a4 n j hn) (a6 n hn k hk)
end

end CriticalFK.P2275
#print axioms CriticalFK.P2275.forks_ae
