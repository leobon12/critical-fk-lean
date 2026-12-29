import CriticalFK.P348Fix

/-! P348: the chain of every place for given N, labels and tests; where the selection does not cover, something rare has happened. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P348.Fix
open MoT.S03S2 S10 S15
variable {g : ShellGeometry} {U : Window} {V : Type*} [MeasurableSpace V] {cat : S14.AtomCatalogue (LocalPair U) ℕ}
  {draw : ℤ → ℕ → LocalPair U → ℝ → V} {R α Rl : ℝ} (F : Fix g U cat draw R α Rl)

abbrev M : ℕ := g.base ^ F.k0
/-- The spacing of the levels. -/
abbrev w : ℝ := F.q * Real.log 2

include F in
theorem mesh : 0 < g.gridMesh ∧ g.gridMesh ≤ g.enlargement := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, -⟩ := F.hg; exact ⟨h5, by linarith⟩

theorem hM2 : 2 ≤ F.M := by
  have h := F.e.hm; rw [F.hm] at h
  have : (2 : ℝ) ≤ (g.base ^ F.k0 : ℕ) := by linarith
  exact_mod_cast this

/-- The data of the place z. -/
def cl (z : ℂ) (hz : ‖z‖ + F.e.ϱ ≤ F.Rb) : Cl F.e where
  Rb := F.Rb
  z := z
  M := F.M
  k0 := F.k0
  kk j := (ci g.gridMesh F.M z.re j, ci g.gridMesh F.M z.im j)
  M₀ := F.M₀
  w := (F.pat z hz).choose
  i := (F.pat z hz).choose_spec.choose
  Y := (F.pat z hz).choose_spec.choose_spec.choose
  hk0 := F.hk0
  hM := F.hm
  sub := hz
  patch := (F.pat z hz).choose_spec.choose_spec.choose_spec

/-- The walk constants for N, with levels in the residue class r. -/
def P (N r : ℕ) : Par := ⟨F.w, labelHeight g.displacement (N + r : ℕ), N / F.q + 1, 1, F.L, F.κc, F.c, F.θ, F.K, F.k1, 1 / 4⟩

/-- The chain of the place z. -/
def ch (N r : ℕ) (G : Finset ℤ) (E : ℤ → Set V) (z : ℂ) : Ch F.e V where
  P := F.P N r
  U := U
  t := ⟨cat, draw, E⟩
  G := G
  lab l := ((N + r + F.q * l : ℕ) : ℤ)
  τ := labelHeight g.displacement
  vc j := (cpt g.gridMesh F.M z j - z) / rr F.M j
  Vs j := ((near F.e.B g.gridMesh F.M z j).image fun n => (lat g.gridMesh F.M j n - z) / rr F.M j).filter fun v => ‖v‖ ≤ F.e.B

theorem norm_div_rr (y : ℂ) (j : ℕ) {B : ℝ} : ‖y / (rr F.M j : ℂ)‖ ≤ B ↔ ‖y‖ ≤ B * rr F.M j := by
  have h := rr_pos F.hM2 j
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h, div_le_iff₀ h]

theorem lab_eq (N r l : ℕ) : labelHeight g.displacement ((N + r + F.q * l : ℕ) : ℤ) = (F.P N r).u l := by
  unfold labelHeight Par.u P labelHeight; push_cast; ring

/-- **The chain satisfies all conditions.** -/
theorem ok (N r : ℕ) {G : Finset ℤ} {E : ℤ → Set V} (hE : ∀ i, MeasurableSet (E i))
    (hG : ∀ i ∈ G, (ShellTests.mk cat draw E).prototypeFailure R i ≤ ENNReal.ofReal F.q₀) (z : ℂ) :
    (F.ch N r G E z).Ok F.M' F.mm F.δ where
  good := (F.good _ _).1
  hm := (F.good (labelHeight g.displacement (N + r : ℕ)) (N / F.q + 1)).2
  M0 := F.hM'
  mom := F.mom
  small := F.small _ _
  Vs j := by
    refine ⟨((Finset.card_filter_le _ _).trans Finset.card_image_le).trans ((card_near z j).trans F.hn), fun v hv => (Finset.mem_filter.1 hv).2⟩
  U j y hy := F.hU y hy _ ((F.norm_div_rr _ j).2 (cpt_near F.mesh.1 F.hM2 z j))
  lab l := F.lab_eq N r l
  tB := ⟨F.hcat, F.hdraw, hE⟩
  tr j i hi h h' hh hh' b1 b2 := F.tr E hE i (hG i hi) _ ((F.norm_div_rr _ j).2 (cpt_near F.mesh.1 F.hM2 z j)) h h' hh hh' b1 b2

theorem link (N r : ℕ) (G : Finset ℤ) (E : ℤ → Set V) (z : ℂ) (hz : ‖z‖ + F.e.ϱ ≤ F.Rb) : Link g (F.cl z hz) (F.ch N r G E z) where
  hg := F.hg
  M := rfl
  kk _ := rfl
  vc _ := rfl
  Vs j n hn := by
    have hn' : ‖lat g.gridMesh F.M j n - z‖ ≤ F.e.B * rr F.M j := by rw [F.hB]; exact hn
    exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨n, mem_near F.mesh.1 F.hM2 hn', rfl⟩, (F.norm_div_rr _ j).2 hn'⟩
  C0 := rfl
  τ _ := rfl
  Ro := F.hRo
  Bκ := F.Bκ

theorem lab_inj (N r : ℕ) (G : Finset ℤ) (E : ℤ → Set V) (z : ℂ) : Function.Injective (F.ch N r G E z).lab := fun l l' h => by
  have h1 : ((N + r + F.q * l : ℕ) : ℤ) = ((N + r + F.q * l' : ℕ) : ℤ) := h
  have h2 : N + r + F.q * l = N + r + F.q * l' := by exact_mod_cast h1
  exact Nat.eq_of_mul_eq_mul_left F.hq (by omega)

/-- The radius of the places. -/
abbrev R' (_ : Fix g U cat draw R α Rl) : ℝ := Rl + 2 * g.gridMesh

/-- The cells of generation k, by their places. -/
def cells (k : ℕ) : Finset (ℤ × ℤ) := (box Rl g.gridMesh F.M k).filter fun n => ‖rep g.gridMesh F.M k n‖ ≤ F.R'

/-- The bad events of a cell. -/
def badn (N r : ℕ) (G : Finset ℤ) (E : ℤ → Set V) (b ζ : ℝ) (k : ℕ) (n : ℤ × ℤ) : Set (Om F.Rb) :=
  {s | ∃ hz : ‖rep g.gridMesh F.M k n‖ + F.e.ϱ ≤ F.Rb, s ∈ (F.cl _ hz).Bad (F.ch N r G E (rep g.gridMesh F.M k n)) k b ζ}

/-- At the last generation some reading is low. -/
def low (J : ℕ) (b : ℝ) : Set (Om F.Rb) := {s | ∃ n ∈ box F.R' g.gridMesh F.M J, AA g.gridMesh F.M F.e.Ro s J n < 5 / 4 * b}
/-- At a generation with radius above ρ some reading is high. -/
def high (ρ y : ℝ) : Set (Om F.Rb) := {s | ∃ j, ρ < rr F.M j ∧ ∃ n ∈ box F.R' g.gridMesh F.M j, y ≤ AA g.gridMesh F.M F.e.Ro s j n}

/-- The selection in the big disk. -/
def selO (J : ℕ) (ρ : ℝ) (G : Finset ℤ) (E : ℤ → Set V) (s : Om F.Rb) : Finset GridCode :=
  sel g F.k0 F.L (F.w / 4) (cand g F.k0 J F.R' Rl ρ G) (qO s) (sucO ⟨cat, draw, E⟩ g s)

/-- **Where the selection does not cover, something rare has happened.** -/
theorem not_cover {N r J : ℕ} {G : Finset ℤ} {E : ℤ → Set V} (hE : ∀ i, MeasurableSet (E i))
    (hG : ∀ i ∈ G, (ShellTests.mk cat draw E).prototypeFailure R i ≤ ENNReal.ofReal F.q₀) (hm : g.gridMesh ≤ g.inner - g.clearance)
    {S : Set ℂ} (hS : ∀ x ∈ S, ‖x‖ ≤ Rl) {b β a : ℝ} (hb0 : 0 ≤ b) (hb : (F.P N r).u (F.P N r).n - (F.P N r).w ≤ b) (hu : (F.P N r).u0 ≤ b)
    (hcard : 2 * (β * N) ≤ (((Finset.range (F.P N r).n).filter fun l => ((N + r + F.q * l : ℕ) : ℤ) ∈ G).card : ℝ)) :
    {s | ¬ Cover g S β a (F.w / 4) (mult g.enlargement g.gridMesh F.L) N G (qO s) (sucO ⟨cat, draw, E⟩ g s)
      (F.selO J (Real.exp (-a * N)) G E s)} ⊆
      F.low J b ∪ F.high (Real.exp (-a * N)) (labelHeight g.displacement N - F.w / 4) ∪
        ⋃ k ∈ Finset.range (J + 1), ⋃ n ∈ F.cells k, F.badn N r G E b (β * N) k n := by
  have hμ := F.mesh.1
  have hM := F.hM2
  intro s hs
  by_contra hno
  simp only [mem_union, mem_iUnion, not_or, not_exists] at hno
  obtain ⟨⟨hlow, hhigh⟩, hcell⟩ := hno
  refine hs ⟨sel_basic, fun x hx => ?_, sel_overlap hμ F.hk0 hM⟩
  have hxR := hS x hx
  let A : ℕ → ℝ := fun j => AA g.gridMesh F.M F.e.Ro s j (ci g.gridMesh F.M x.re j, ci g.gridMesh F.M x.im j)
  have hxR' : ‖x‖ ≤ F.R' := by linarith
  have hJ : 5 / 4 * b ≤ A J := by
    by_contra h
    exact hlow ⟨_, ci_box hμ hM hxR' J, not_le.1 h⟩
  have hex : ∃ k, 5 / 4 * b ≤ A k := ⟨J, hJ⟩
  set k := Nat.find hex with hk
  have hk1 : 5 / 4 * b ≤ A k := Nat.find_spec hex
  have hk2 : ∀ j < k, A j < 5 / 4 * b := fun j hj => not_le.1 (Nat.find_min hex hj)
  have hkJ : k ≤ J := Nat.find_min' hex hJ
  set n : ℤ × ℤ := (fi g.gridMesh F.M x.re k, fi g.gridMesh F.M x.im k) with hn
  set z := rep g.gridMesh F.M k n with hzdef
  have hzx : ‖z - x‖ ≤ 2 * g.gridMesh := rep_near hμ hM x k
  have hzR : ‖z‖ ≤ F.R' := by
    have : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by simpa using norm_add_le (z - x) x
    linarith
  have hz : ‖z‖ + F.e.ϱ ≤ F.Rb := by have := F.hRb; have := F.hRl; linarith
  have hc := hcell k (Finset.mem_range.2 (by omega)) n (Finset.mem_filter.2 ⟨fi_box hμ hM hxR k, hzR⟩)
  have hc' : s ∉ (F.cl z hz).Bad (F.ch N r G E z) k b (β * N) := fun h => hc ⟨hz, h⟩
  have hFine : (F.cl z hz).Fine (F.ch N r G E z) s := by
    by_contra h; exact hc' (Or.inl (Or.inl (Or.inl (Or.inl h))))
  have K := F.link N r G E z hz
  have O := F.ok N r hE hG z
  have hkk : ∀ j ≤ k, (F.cl z hz).kk j = (ci g.gridMesh F.M x.re j, ci g.gridMesh F.M x.im j) := fun j hj => cpt_rep hμ hM x hj
  have hAj : ∀ j ≤ k, AA g.gridMesh (F.cl z hz).M F.e.Ro s j ((F.cl z hz).kk j) = A j := fun j hj => by rw [hkk j hj]; rfl
  have hbox : ∀ j, (F.cl z hz).kk j ∈ box F.R' g.gridMesh (F.cl z hz).M j := fun j => ci_box hμ hM hzR j
  have h4 := K.stop O hFine hb0 hb hu (k := k) (hk1.trans_eq (hAj k le_rfl).symm) (fun j hj => (hAj j hj.le).trans_lt (hk2 j hj))
  rcases h4 with h | h | h | ⟨p1, p2, p3⟩
  · exact (hc' (Or.inl (Or.inl (Or.inl (Or.inr h))))).elim
  · exact (hc' (Or.inl (Or.inl (Or.inr h)))).elim
  · exact (hc' (Or.inl (Or.inr h))).elim
  · refine K.many O hFine hm hkJ hbox (F.lab_inj N r G E z) (fun l _ j _ hA => ?_) hcard (fun h => hc' (Or.inr ⟨p1, p2, p3, h⟩)) hxR hkk
    by_contra hr
    refine hhigh ⟨j, not_le.1 hr, _, hbox j, le_trans ?_ hA⟩
    change _ ≤ (F.P N r).u l - F.w / 4
    rw [← F.lab_eq N r l]
    unfold labelHeight
    have hl : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have h5 : ((N : ℤ) : ℝ) * Real.log 2 ≤ (((N + r + F.q * l : ℕ) : ℤ) : ℝ) * Real.log 2 := by
      refine mul_le_mul_of_nonneg_right ?_ hl.le
      push_cast
      have : (0 : ℝ) ≤ (F.q : ℝ) * l := by positivity
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      linarith
    linarith

end CriticalFK.P348.Fix
