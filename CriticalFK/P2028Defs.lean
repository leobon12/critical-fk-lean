import CriticalFK.P1899Rel
import CriticalFK.P1899Plan
import CriticalFK.P1586Content
import CriticalFK.P1991Defs
import CriticalFK.P1991Skel

/-! P2028, the words for `P1899.Gap3` (the first addresses of shell and prototype), and the assembly `Gap3_from`.
r is the shell, r' the prototype, h = `shellSphere c` the similarity prototype → shell, t = `ratio i` the unit: lengths AND times of r' are those of r divided by t.
* `Held v K a`: the ball K misses the closed cell of a or lies inside one child of it. This is a Borel event of the tree of r alone (`held_measurable`).
* `OffTree v p`: the same for a point (Gap `Points`); so all small balls about p are held (`held_small`).
* `Shared`: one caller in both, with its rim off the balls. `RunAlike T`: one branch in both, up to the time T.
* `LocalLengths`, `PiecesIn`: the length of a piece is read near its boundary, so a ball inside the piece is not seen.
* `Clear T`: the rims of all pieces up to the time T miss the balls. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2028
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P557 CriticalFK.P701 CriticalFK.S11
open P1602 (shellShift shellSphere MovedCaller)
open P1899 (Off ExploredAlike FirstAlike Forces ForShellLaws balls ratio size)
open P1868 (Full)
open P598 (core kid)
open P1552 (Visits Visited Tour life track side jump piece)

/-! ### Balls and cells -/

/-- The closed ball of radius ρ about s, seen in the shell. -/
def ball (c : GridCode) (ρ : ℝ) (s : ℂ) : Set Sph := shellSphere c '' (pt '' Metric.closedBall s ρ)

def Held (v : SurfaceInput) (K : Set Sph) (a : S12.Address) : Prop :=
  Disjoint K (core .marks v a) ∨ ∃ i, K ⊆ interior (core .marks v (kid a i))

/-- The point p is not on the boundary of a closed cell, and in no cell it is left over by the children. -/
def OffTree (v : SurfaceInput) (p : Sph) : Prop :=
  ∀ a, p ∉ core .marks v a ∨ ∃ i, p ∈ interior (core .marks v (kid a i))

/-! ### One law, and pairs from one law -/

/-- Φ holds for almost every explored input of every surface of random size. -/
def Often (Φ : Full → Prop) : Prop :=
  ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (x₀ : RawSurfaceData Ω₀), IsSurface .free x₀ → ∀ q, K13.IsExploration q (I01.inputLaw x₀) → ∀ᵐ r ∂K13.jointInput x₀ q, Φ r

/-- Φ holds for any two explored inputs of one full set G which are alike off balls. G is chosen before the balls. -/
def ForPairs (Φ : GridCode → ℕ → Finset ℂ → ℝ → Full → Full → Prop) : Prop :=
  ForShellLaws fun _ Λ c i => ∃ G : Set Full, (∀ᵐ r ∂Λ, r ∈ G) ∧
    ∀ (S : Finset ℂ) (ρ : ℝ), Off S ρ → ∀ r ∈ G, ∀ r' ∈ G, ExploredAlike c i S ρ r r' → Φ c i S ρ r r'

/-- The part of the open unit disk outside the closed disk of radius b. -/
def collar (b : ℝ) : Window := ⟨{z : ℂ | b < ‖z‖ ∧ ‖z‖ < 1},(isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)⟩

/-- **The total length is read near the boundary**, for the disks of the set 𝒢: if the fields of two of them agree in a collar of the circle, up to an automorphism of the disk and a constant τ, then the
total lengths differ by the factor e^τ. (The disks which a branch cuts off come in charts which depend on the disk; so nothing is claimed about the length of single arcs in a fixed chart.) -/
def LocalLengths (𝒢 : Set S04.DiskState) : Prop :=
  ∀ D ∈ 𝒢, ∀ D' ∈ 𝒢, ∀ (θ : S04.DiskAut) (τ b : ℝ), b < 1 →
    restrictField (collar b) (S05.unitField 2 D') = restrictField (collar b) (shift (MoT.chg 2 dWin (S04.autMap θ) (S05.unitField 2 D)) τ) →
      (D'.2.2 : Measure ℂ) univ = ENNReal.ofReal (Real.exp τ) * (D.2.2 : Measure ℂ) univ

/-- All disks which the branches of r cut off, with the field read in their charts, lie in 𝒢. -/
def PiecesIn (𝒢 : Set S04.DiskState) (r : Full) : Prop :=
  ∀ n, K13.Met r.2.1 n → ∀ j k ch, (K13.branchOf r.2.1 n j).exploration.offspring k = some ch →
    S05.pulledDisk 2 (K13.quantum r.2.1 n).disk ch.chart ∈ 𝒢

/-! ### Two explorations -/

/-- Division by the unit. -/
def slow (i : ℕ) (u : ℝ≥0) : ℝ≥0 := (2:ℝ≥0) ^ i * u

/-- The caller n of r is the caller n' of r' seen from the shell, and its rim misses the balls: the two charts differ by an automorphism of the disk, which carries lengths to
lengths (in the unit t), and all ends are the same points. -/
structure Shared (c : GridCode) (i : ℕ) (r r' : Full) (n n' : ℕ) : Prop where
  chart : ∃ A : S04.DiskAut, (∀ v ∈ Metric.closedBall (0 : ℂ) 1, shellSphere c ((K13.quantum r'.2.1 n').embed v) = (K13.quantum r.2.1 n).embed (S04.autMap A v)) ∧
    (K13.rim r'.2.1 n').map (S04.autMap A) = ENNReal.ofReal (ratio i)⁻¹ • K13.rim r.2.1 n
  source : shellSphere c (S11.sourcePoint (K13.alone r'.2.1) 0 n') = S11.sourcePoint (K13.alone r.2.1) 0 n
  target : ∀ k, shellSphere c (S11.targetPoint (K13.alone r'.2.1) 0 n' k) = S11.targetPoint (K13.alone r.2.1) 0 n k

/-- The branch (n,j) of r and the branch (n',j) of r' are the same up to the time T. -/
structure RunAlike (c : GridCode) (i : ℕ) (r r' : Full) (n n' j : ℕ) (T : ℝ≥0) : Prop where
  life : ∀ u ≤ T, (slow i u : ℝ≥0∞) < life r'.2 n' j
  track : ∀ u ≤ T, shellSphere c (track r'.2 n' j (slow i u)) = track r.2 n j u
  side : ∀ u ≤ T, ∀ σ, side r'.2 n' j σ (slow i u) = side r.2 n j σ u / ratio i
  jump : ∀ u ≤ T, 0 < u → ∀ σ, jump r'.2 n' j σ (slow i u) = jump r.2 n j σ u / ratio i
  piece : ∀ u ≤ T, 0 < u → ∀ σ, P1552.jump r.2 n j σ u ≠ 0 → piece r'.2 n' j σ (slow i u) = shellSphere c ⁻¹' piece r.2 n j σ u

/-- The rims of the pieces of the branch (n,j) up to the time T miss the balls. -/
def Clear (c : GridCode) (S : Finset ℂ) (ρ : ℝ) (r : Full) (n j : ℕ) (T : ℝ≥0) : Prop :=
  ∀ u σ, 0 < u → u ≤ T → jump r.2 n j σ u ≠ 0 → ∀ s ∈ S, Disjoint (frontier (piece r.2 n j σ u)) (ball c ρ s)

/-- **One caller**: if its rim misses the balls, it is shared, and every branch is the same as long as the rims of its pieces miss the balls. -/
def Callers (c : GridCode) (i : ℕ) (S : Finset ℂ) (ρ : ℝ) (r r' : Full) : Prop :=
  ∀ V V', Tour r V → Tour r' V' → ∀ n n', Visited V n → Visited V' n' → MovedCaller c (P598.caller r.2.1 n) (P598.caller r'.2.1 n') →
    (∀ s ∈ S, Disjoint (frontier (callerRegion (P598.alone r.2.1) 0 n)) (ball c ρ s)) →
      Shared c i r r' n n' ∧ ∀ j (T : ℝ≥0), (T : ℝ≥0∞) < life r.2 n j → Clear c S ρ r n j T → RunAlike c i r r' n n' j T

/-! ### The pieces of the proof -/

/-- A fixed point of the sphere is off the tree. -/
def Points : Prop := ∀ p : Sph, Often fun r => OffTree r.1.1 p
/-- The lengths of all pieces are read near their boundaries. -/
def Pieces : Prop := ∃ 𝒢, LocalLengths 𝒢 ∧ Often (PiecesIn 𝒢)
/-- One caller in both. -/
def Branches : Prop := ∀ 𝒢, LocalLengths 𝒢 → ForPairs fun c i S ρ r r' => PiecesIn 𝒢 r → PiecesIn 𝒢 r' → Callers c i S ρ r r'
/-- Induction over the addresses. -/
def Induction : Prop := ForPairs fun c i S ρ r r' => Callers c i S ρ r r' →
  ∀ m, (∀ a, Encodable.encode a < m → ∀ s ∈ S, Held r.1.1 (ball c ρ s) a) → FirstAlike c i m r.1.1 r'.1.1

/-! ### Assembly -/

theorem shell_continuous (c : GridCode) : Continuous (shellSphere c) := by
  have ha : ((ringAt c).radius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (radius_pos c).ne'
  have e : shellSphere c = P1991.move (shellShift c) ((ringAt c).radius : ℂ) ha := (P1991.move_coe ha).symm
  rw [e]; exact Homeomorph.continuous _

theorem ball_compact (c : GridCode) (ρ : ℝ) (s : ℂ) : IsCompact (ball c ρ s) :=
  ((isCompact_closedBall s ρ).image OnePoint.continuous_coe).image (shell_continuous c)

theorem held_measurable {K : Set Sph} (hK : IsCompact K) (a : S12.Address) : MeasurableSet {v : SurfaceInput | Held v K a} := by
  have hm := fun (b : S12.Address) (i : ℕ) => P1586.core_meets_measurable b (P1602.ballUnion_open i)
  have hin (b : S12.Address) (i : ℕ) : MeasurableSet {v : SurfaceInput | ballUnion i ⊆ core .marks v b} := by
    have e : {v : SurfaceInput | ballUnion i ⊆ core .marks v b} = ⋂ j : ℕ, ⋂ (_ : (ballUnion i ∩ ballUnion j).Nonempty), {v | (core .marks v b ∩ ballUnion j).Nonempty} := by
      ext v
      simp only [mem_ofPred_eq, mem_iInter]
      exact ⟨fun h j ⟨z,h1,h2⟩ => ⟨z,h h1,h2⟩,fun h z hz => (P1586.mem_of_code (P1586.core_closed _ _ _) z).2 fun j hj => h j ⟨z,hz,hj⟩⟩
    rw [e]; exact .iInter fun j => .iInter fun _ => hm b j
  have e : {v : SurfaceInput | Held v K a} = (⋃ i : ℕ, ⋃ (_ : K ⊆ ballUnion i), {v | (core .marks v a ∩ ballUnion i).Nonempty}ᶜ) ∪
      ⋃ k : ℕ, ⋃ i : ℕ, ⋃ (_ : K ⊆ ballUnion i), {v | ballUnion i ⊆ core .marks v (kid a k)} := by
    ext v
    simp only [mem_union, mem_iUnion, mem_compl_iff, mem_ofPred_eq, exists_prop]
    refine or_congr ⟨fun h => ?_,?_⟩ (exists_congr fun k => ⟨fun h => ?_,?_⟩)
    · obtain ⟨i,h1,h2⟩ := P591.exists_ballUnion hK (P1586.core_closed .marks v a).isOpen_compl fun z hz hz' => disjoint_left.1 h hz hz'
      exact ⟨i,h1,fun ⟨z,hz,hz'⟩ => h2 hz' hz⟩
    · rintro ⟨i,h1,h2⟩
      exact disjoint_left.2 fun z hz hz' => h2 ⟨z,hz',h1 hz⟩
    · obtain ⟨i,h1,h2⟩ := P591.exists_ballUnion hK isOpen_interior h
      exact ⟨i,h1,h2.trans interior_subset⟩
    · rintro ⟨i,h1,h2⟩
      exact h1.trans (interior_maximal h2 (P1602.ballUnion_open i))
  rw [e]
  exact (MeasurableSet.iUnion fun i => .iUnion fun _ => (hm a i).compl).union (.iUnion fun k => .iUnion fun i => .iUnion fun _ => hin _ i)

/-- Small balls about a point off the tree are held. -/
theorem held_small {c : GridCode} {v : SurfaceInput} {s : ℂ} (h : OffTree v (shellSphere c (pt s))) {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0)) (a : S12.Address) :
    ∀ᶠ n in atTop, Held v (ball c (ρ n) s) a := by
  have key : ∀ O : Set Sph, IsOpen O → shellSphere c (pt s) ∈ O → ∀ᶠ n in atTop, ball c (ρ n) s ⊆ O := fun O hO hs => by
    have h1 : IsOpen ((fun w : ℂ => shellSphere c (pt w)) ⁻¹' O) := hO.preimage ((shell_continuous c).comp OnePoint.continuous_coe)
    obtain ⟨ε,hε,h2⟩ := Metric.isOpen_iff.1 h1 s hs
    filter_upwards [hρ.eventually_lt_const hε] with n hn
    rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
    exact h2 (Metric.closedBall_subset_ball hn hw)
  rcases h a with h | ⟨i,h⟩
  · exact (key _ (P1586.core_closed .marks v a).isOpen_compl h).mono fun n hn => .inl (disjoint_left.2 fun z hz hz' => hn hz hz')
  · exact (key _ isOpen_interior h).mono fun n hn => .inr ⟨i,hn⟩

/-- **`P1899.Gap3` from the four pieces.** -/
theorem Gap3_from (h1 : Points) (h2 : Pieces) (h3 : Branches) (h4 : Induction) : CriticalFK.P1899.Gap3 := by
  intro Ω₀ _ x₀ hx q hq ht c i hc hl S ρ hS hρ m
  obtain ⟨𝒢,l1,l2⟩ := h2
  obtain ⟨G,g1,g2⟩ := h3 𝒢 l1 Ω₀ x₀ hx q hq ht c i hc hl
  obtain ⟨H,k1,k2⟩ := h4 Ω₀ x₀ hx q hq ht c i hc hl
  obtain ⟨A,hA,hA1,hA2⟩ := K13.borel_inside (μ := fun _ => K13.jointInput x₀ q) (P := fun r => PiecesIn 𝒢 r ∧ r ∈ G ∧ r ∈ H) fun _ => (l2 Ω₀ x₀ hx q hq).and (g1.and k1)
  have mv : Measurable fun r : Full => r.1.1 := measurable_fst.fst
  have fin : {b : S12.Address | Encodable.encode b < m}.Finite := (finite_lt_nat m).preimage Encodable.encode_injective.injOn
  refine ⟨fun n => A ∩ ⋂ a ∈ {b : S12.Address | Encodable.encode b < m}, ⋂ s ∈ S, {r : Full | Held r.1.1 (ball c (ρ n) s) a},A,fun n => ?_,?_,hA2 0,?_⟩
  · exact hA.inter (.biInter (to_countable _) fun a _ => .biInter (to_countable _) fun s _ => mv (held_measurable (ball_compact c (ρ n) s) a))
  · have h5 : ∀ᵐ r ∂K13.jointInput x₀ q, ∀ s ∈ S, OffTree r.1.1 (shellSphere c (pt s)) := (ae_ball_iff S.countable_toSet).2 fun s _ => h1 _ Ω₀ x₀ hx q hq
    filter_upwards [hA2 0,h5] with r hr h5
    have h6 : ∀ᶠ n in atTop, ∀ a ∈ {b : S12.Address | Encodable.encode b < m}, ∀ s ∈ S, Held r.1.1 (ball c (ρ n) s) a :=
      (eventually_all_finite fin).2 fun a _ => (eventually_all_finset S).2 fun s hs => held_small (h5 s hs) hρ a
    exact h6.mono fun n hn => ⟨hr,mem_iInter₂.2 fun a ha => mem_iInter₂.2 fun s hs => hn a ha s hs⟩
  · rintro n r ⟨hr,hb⟩ r' hr' E
    obtain ⟨a1,a2,a3⟩ := hA1 r hr
    obtain ⟨b1,b2,b3⟩ := hA1 r' hr'
    exact k2 S (ρ n) (hS n) r a3 r' b3 E (g2 S (ρ n) (hS n) r a2 r' b2 E a1 b1) m fun a ha s hs => mem_iInter₂.1 (mem_iInter₂.1 hb a ha) s hs

end CriticalFK.P2028
#print axioms CriticalFK.P2028.Gap3_from
