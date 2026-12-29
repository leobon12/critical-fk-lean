import CriticalFK.I01DefsObservations
import CriticalFK.P546Loops

/-! P546: the winding passages of the countable tests, moved by a homeomorphism or to a larger slack. -/
noncomputable section
open Set
namespace CriticalFK.P546
open I01

/-- The entries of d are the entries of c, with regions which contain the images. -/
def SubsInto (A : ST1.Sphere → ST1.Sphere) (c : TestCode) (a : ℝ) (d : TestCode) (b : ℝ) : Prop :=
  List.Forall₂ (fun r s => r.1 = s.1 ∧ r.2.1 = s.2.1 ∧ MapsTo A (region r.2.2 a) (region s.2.2 b)) c.2.2 d.2.2

theorem forall₂_right {α β : Type*} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') {y : β}
    (hy : y ∈ l') : ∃ x ∈ l, R x y := by
  induction h with
  | nil => simp at hy
  | cons h1 _ ih =>
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨_, List.mem_cons_self, h1⟩
    · obtain ⟨x, hx, hr⟩ := ih hy
      exact ⟨x, List.mem_cons_of_mem _ hx, hr⟩

theorem loops_move (A : ST1.Sphere ≃ₜ ST1.Sphere) {c d : TestCode} {a b : ℝ} (hl : c.1.length = d.1.length)
    (h : SubsInto A c a d b) {p : ℝ → ST1.Sphere} (hp : ∀ q ∈ loopRegions c a, S12.Encloses p q.1 q.2) :
    ∀ q ∈ loopRegions d b, S12.Encloses (fun t => A (p t)) q.1 q.2 := by
  intro q hq
  obtain ⟨n, hn, C, D, h1, h2, rfl⟩ := mem_loopRegions.1 hq
  obtain ⟨⟨n1, i1, C'⟩, m1, e1, e2, e3⟩ := forall₂_right h h1
  obtain ⟨⟨n2, i2, D'⟩, m2, f1, f2, f3⟩ := forall₂_right h h2
  dsimp only at e1 e2 e3 f1 f2 f3
  subst e1 e2 f1 f2
  exact encloses_homeo A e3 f3 (hp (region C' a, region D' a)
    (mem_loopRegions.2 ⟨_, hl.trans_le hn, C', D', m1, m2, rfl⟩))

theorem region_mono (c : RegionCode) {s t : ℝ} (h : s ≤ t) : region c s ⊆ region c t :=
  iUnion₂_mono fun _ _ => Metric.ball_subset_ball (by linarith)

theorem loops_mono {c d : TestCode} {a b : ℝ} (h : a ≤ b) (hl : c.1.length = d.1.length) (hs : c.2.2 = d.2.2)
    {p : ℝ → ST1.Sphere} (hp : ∀ q ∈ loopRegions c a, S12.Encloses p q.1 q.2) :
    ∀ q ∈ loopRegions d b, S12.Encloses p q.1 q.2 :=
  loops_move (Homeomorph.refl _) hl (by
    unfold SubsInto; rw [← hs]
    exact List.forall₂_same.2 fun r _ => ⟨rfl, rfl, region_mono r.2.2 h⟩) hp

/-- A chart near another one, in a larger slack. -/
theorem loops_near (A : ST1.Sphere ≃ₜ ST1.Sphere) {c : TestCode} {a b : ℝ} (h : ∀ z, dist (A z) z ≤ b - a)
    {p : ℝ → ST1.Sphere} (hp : ∀ q ∈ loopRegions c a, S12.Encloses p q.1 q.2) :
    ∀ q ∈ loopRegions c b, S12.Encloses (fun t => A (p t)) q.1 q.2 := by
  refine loops_move A rfl (List.forall₂_same.2 fun r _ => ⟨rfl, rfl, fun z hz => ?_⟩) hp
  simp only [region, mem_iUnion, Metric.mem_ball] at hz ⊢
  obtain ⟨v, hv, hz⟩ := hz
  exact ⟨v, hv, by linarith [dist_triangle (A z) z (rationalCenter v), h z]⟩

/-- If every entry names a port, there is no winding passage. -/
theorem loopRegions_nil {c : TestCode} (h : ∀ t ∈ c.2.2, t.1 < c.1.length) (s : ℝ) : loopRegions c s = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun q hq => ?_
  obtain ⟨n, hn, A, _, h1, _⟩ := mem_loopRegions.1 hq
  exact absurd (h _ h1) (not_lt.2 hn)

theorem reads_code {q : ℕ} (h : ∀ t ∈ (testCode q).2.2, t.1 < (testCode q).1.length) (k : ℕ) (p : ℝ → ST1.Sphere) :
    (tests q k).Reads p ↔ (tests q k).Accepts p :=
  reads_iff (loopRegions_nil h _) p

/-- The test of winding passages: no port, the confinement C, separation of A from B. -/
def windingCode (C A B : RegionCode) : TestCode := ([], C, [(0,0,A),(0,1,B)])

def windingTest (C A B : RegionCode) : ℕ := Encodable.encode (windingCode C A B)

theorem windingTest_code (C A B : RegionCode) : testCode (windingTest C A B) = windingCode C A B := by
  simp [testCode, windingTest]

theorem windingTest_reads (C A B : RegionCode) (k : ℕ) (p : ℝ → ST1.Sphere) :
    (tests (windingTest C A B) k).Reads p ↔ p '' Icc 0 1 ⊆ region C (1 / ((k : ℝ) + 1)) ∧
      S12.Encloses p (region A (1 / ((k : ℝ) + 1))) (region B (1 / ((k : ℝ) + 1))) := by
  have hc := windingTest_code C A B
  have hm : ∀ q, q ∈ (tests (windingTest C A B) k).loops ↔
      q = (region A (1 / ((k : ℝ) + 1)), region B (1 / ((k : ℝ) + 1))) := fun q => by
    change q ∈ loopRegions _ _ ↔ _
    rw [hc, mem_loopRegions]
    simp only [windingCode, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨n, -, A', B', h1, h2, rfl⟩
      obtain ⟨-, -, rfl⟩ | ⟨-, h, -⟩ := h1
      · obtain ⟨-, h, -⟩ | ⟨-, -, rfl⟩ := h2
        · cases h
        · rfl
      · cases h
    · rintro rfl
      exact ⟨0, le_rfl, A, B, by simp, by simp, rfl⟩
  unfold S12.BufferedTest.Reads
  simp only [hm, forall_eq]
  refine and_congr_left fun _ => ?_
  unfold tests
  rw [hc]
  constructor
  · rintro ⟨-, -, -, h, -⟩; exact h
  · intro h
    refine ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, h, fun q hq => ?_⟩
    obtain ⟨t, -, he⟩ := List.mem_filterMap.1 hq
    split_ifs at he with h1
    exact absurd h1.1 (Nat.not_lt_zero _)

end CriticalFK.P546
