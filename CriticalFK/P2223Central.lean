import CriticalFK.P2223Rows
import CriticalFK.P2177Slices

/-! P2223, part 5: the two interfaces of a slice of the central ring are `Seated` on it, forwards. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2223
open S08 S03 I01 P965
open P594 (perimOf)
open P2177 (Site)
open P1867 (RingRun)

/-- One size of the central ring. -/
theorem central_row {x : PalmSample} {pair} (hp : embeddedCut (markedLoop x) = some pair) {e₀ : ℝ} (hb : ∀ o ≤ palmBlue x, |(innerBefore (centralPanel x) o : ℝ) - o| ≤ e₀) :
    (∀ o < palmBlue x, ((centralPanel x).slice o (o + 1)).Nonempty) ∧ ∀ {lo hi : ℕ} {E : ℝ}, lo + 2 ≤ hi → hi ≤ palmBlue x → 2 * e₀ < (hi : ℝ) - lo → 2 * e₀ + 2 ≤ E →
      Row x (centralPanel x) true lo hi E ((centralPanel x).interface lo hi true) ∧ Row x (centralPanel x) true lo hi E ((centralPanel x).interface lo hi false) := by
  have H := P1646.central_ring hp
  have hO : Over x (centralPanel x) := fun i v hv => ⟨edge_in (P1312.central_label x le_rfl (Nat.lt_succ_self _) hv), edge_some (by
    have h := (P1343.central_tidy hp).2.2 i v hv
    cases ho : (centralPanel x).outerBase i with
    | true => obtain ⟨d, -, hd⟩ := P1312.mem_boundary.1 (h.1 ho); exact ⟨_, hd⟩
    | false => obtain ⟨d, -, hd⟩ := P1312.mem_boundary.1 (h.2 ho); exact ⟨_, hd⟩)⟩
  refine ⟨fun o ho => slices_some H hO ho, fun {lo hi E} h1 h2 hw hE => ?_⟩
  have e0 : 0 ≤ e₀ := (abs_nonneg _).trans (hb 0 (Nat.zero_le _))
  have a1 := fits_outer (E := E) H hO h1 h2 (by linarith) (p := fun _ => true) fun _ _ _ => rfl
  rw [List.filter_eq_self.2 fun _ _ => rfl] at a1
  exact ⟨a1, fits_inner H hO (by omega) h2 hb hw hE⟩

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {u : MosaicMarks}

/-- **A slice of the central ring.** -/
theorem central_seated (S : Site y ω u) {h i : ℕ} (hl : P1311.Legal y.primary ω u h) {t t' : MosaicTime} (hr : (mosaicRequests h)[i]? = some (.central t t')) :
    ∃ R lo hi, RingRun y.primary ω [] (P2067.turned (surfaceInput y ω) []) (perimOf ((y.primary.limit ω).tree [])) R ∧
      Tendsto (fun j => (lo j : ℝ) / (R j).outer) atTop (𝓝 (mosaicTime u t)) ∧ Tendsto (fun j => (hi j : ℝ) / (R j).outer) atTop (𝓝 (mosaicTime u t')) ∧
      ∀ k < 2, Seated y ω R (fun j => chartInterface (y.primary.finite j ω) (y.primary.scale j) h u (i, true, k)) lo hi true := by
  obtain ⟨run, hB⟩ := P2137.central_run S.seen
  rw [P594.perimeter_eq] at run
  obtain ⟨j₀, h0⟩ := (hl.at hr).exists
  obtain ⟨-, -, -, -, -, h1⟩ := P2135.central_cuts h0
  have hp : 0 ≤ mosaicTime u t := (P1514.cuts_nonneg (.inr ⟨t, t', rfl⟩) h0).1
  have hcut : ∀ᶠ j in atTop, ∃ pair, embeddedCut (markedLoop (y.primary.finite j ω)) = some pair := by
    filter_upwards [S.seen.typ.conv.caller []] with j ⟨c, hc, _⟩
    unfold finiteCaller at hc
    obtain ⟨pair, h1, -⟩ := Option.bind_eq_some_iff.mp hc
    exact ⟨pair, h1⟩
  have bal : ∀ ε₀ : ℝ, 0 < ε₀ → ∀ᶠ j in atTop, ∀ o ≤ palmBlue (y.primary.finite j ω), |(innerBefore (centralPanel (y.primary.finite j ω)) o : ℝ) - o| ≤ ε₀ * y.primary.scale j := by
    intro ε₀ hε₀
    filter_upwards [(S.seen.slice ε₀ hε₀).1, hcut] with j j1 ⟨pair, hpair⟩ o ho
    have h3 := j1 0 o (Nat.zero_le _) ho
    rw [P1681.inner_central hpair ho] at h3
    push_cast at h3
    refine le_of_eq_of_le ?_ h3.le
    congr 1; ring
  have l1 := P2137.floor_end run.outer_top hp
  have l2 := P2137.floor_end run.outer_top (hp.trans h1.le)
  refine ⟨_, _, _, run, l1, l2, fun k hk => seated_of run l1 l2 h1 (fun η hη => ?_) ?_⟩
  · filter_upwards [bal (η / 4) (by positivity), hcut, hB, hl.at hr] with j j1 ⟨pair, hpair⟩ j3 j4 g1 g2 g3
    rw [j3] at g2 g3 ⊢
    have h9 := (P1648.central_read hr j4 hpair).2.1
    obtain ⟨w1, w2⟩ := (central_row hpair j1).2 (E := η * y.primary.scale j) g2 h9 g3 (by linarith)
    interval_cases k
    · rw [P1648.port_read hr]; exact w1
    · rw [P1648.port_read hr]; exact w2
  · filter_upwards [bal 1 one_pos, hcut, hB] with j j1 ⟨pair, hpair⟩ j3
    rw [j3]
    exact (central_row hpair j1).1

end CriticalFK.P2223
#print axioms CriticalFK.P2223.central_seated
