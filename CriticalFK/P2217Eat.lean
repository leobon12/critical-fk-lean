import CriticalFK.P2217Turn
import CriticalFK.P1644Compare
import CriticalFK.P1487Rim
import CriticalFK.P1492Two

/-! P2217, part 2: the clause `eat` of `P2178.Steps`. A slot whose height above the target stays below the length of its side keeps this height (`kept_from`). Until the birth of the swallowing child the side stays above the
height (`stays`): a limit point of bad steps would be a value of the side at or below the level; the only level which the hypothesis allows is the left limit at a jump, and a jump does not start from a one-sided minimum
(`P1644.no_back`). The step at the birth is a bridge which cuts off this height (`eat_of`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2217
open I01 S08 P1153 P1374 P1644 P2178
open P1798 (sg state_ex state_next state_len sg_len bridge_of child_place)
open P598 (nodeAt sideOf perimOf sourceOf lifeOf kid BornAt)
open P1823 (Stop)
open P2036 (nd)

/-- **Heights are kept**, from any step on. -/
theorem kept_from {x : PalmSample} {a : S12.Address} {i : Fin 2} {h l₀ : ℕ} {z0} (h0 : requestState x a l₀ = some z0) : ∀ (d : ℕ) {e z},
    (requestTrace x a)[l₀ + d]? = some e → requestState x a (l₀ + d) = some z → (∀ k, l₀ ≤ k → k ≤ l₀ + d → h < P1311.sd (P1311.fs x a k) i) →
      (z.frame.sideList (sg i))[h]? = (z0.frame.sideList (sg i))[h]?
  | 0, e, z, _, hz, _ => by cases h0.symm.trans hz; rfl
  | d + 1, e, z, he, hz, hk => by
    have hl := (List.getElem?_eq_some_iff.1 he).1
    have he' : (requestTrace x a)[l₀ + d]? = some (requestTrace x a)[l₀ + d] := List.getElem?_eq_getElem (by omega)
    obtain ⟨y, hy⟩ := state_ex he'
    have hz' := state_next he'
    cases hz'.symm.trans hz
    rw [← kept_from h0 d he' hy fun k h1 h2 => hk k h1 (by omega)]
    refine P961.applySlot_get (request_fair hy he').1.2.2.1 (sg i) h ?_ ?_
    · rw [sg_len, state_len hz]; exact hk _ (by omega) le_rfl
    · rw [sg_len, state_len hy]; exact hk _ (by omega) (by omega)

section limit
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {a : S12.Address} {v : S12.PrimaryNode}

/-- Every time before the end has its steps, if it is a jump. -/
theorem at_exists (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) {θ : ℝ≥0} (hθ : (θ : ℝ≥0∞) < life v) (h : G (path v) θ ≠ 0) : ∃ I, At p ω a v I θ := by
  have h1 := lt_top (g.life a v hv) hθ
  obtain ⟨I, _, hI, _⟩ := jump_kid g hv (show θ ≤ top v by exact_mod_cast (show (θ : ℝ) ≤ top v by linarith)) h
  exact ⟨I, hI⟩

/-- The side at the steps after s. -/
theorem stop_lim (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) (hF : Fine (side (path v), life v)) {s : ℝ≥0} (hs : (s : ℝ≥0∞) < life v) {f : ℕ → ℕ} (hf : Stop p ω a v 1 f s)
    {F : Filter ℕ} (hl : F ≤ atTop) {i : ℕ → ℕ} (hi : Tendsto (fun j => (i j : ℝ) / T p j) F (𝓝 s)) (hb : ∀ᶠ j in F, f j ≤ i j) (k : Fin 2) :
    Tendsto (fun j => (len p ω a j (i j) k : ℝ) / p.scale j) F (𝓝 (sw v k s)) := by
  by_cases h0 : G (path v) s = 0
  · exact lim_flat g hv hF hs h0 hl hi k
  · obtain ⟨I, hI, he⟩ := hf.2 h0
    refine lim_after g hv hs h0 hI hl hi ?_ k
    filter_upwards [hl he, hb] with j h1 h2
    omega

/-- **The side stays above the level until the birth.** -/
theorem stays (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) (hF : Fine (side (path v), life v)) {s τ : ℝ≥0} (hsτ : s < τ) (hτ : (τ : ℝ≥0∞) < life v) {f : ℕ → ℕ} (hf : Stop p ω a v 1 f s)
    {I : ℕ → ℕ} (h0 : G (path v) τ ≠ 0) (hI : At p ω a v I τ) {k : Fin 2} {D : ℝ} (hD : ∀ u, s ≤ u → u < τ → D < sw v k u) (hDτ : D < Function.leftLim (sw v k) τ)
    {h : ℕ → ℕ} (hh : Tendsto (fun j => (h j : ℝ) / p.scale j) atTop (𝓝 D)) : ∀ᶠ j in atTop, ∀ i, f j ≤ i → i ≤ I j → h j < len p ω a j i k := by
  by_contra hn
  have hfr : ∃ᶠ j in atTop, ∃ i, f j ≤ i ∧ i ≤ I j ∧ len p ω a j i k ≤ h j := by
    refine (not_eventually.1 hn).mono fun j hj => ?_
    push Not at hj
    exact hj
  have hNB := frequently_iff_neBot.1 hfr
  let V : Ultrafilter ℕ := Ultrafilter.of (atTop ⊓ 𝓟 {j | ∃ i, f j ≤ i ∧ i ≤ I j ∧ len p ω a j i k ≤ h j})
  have hV : (V : Filter ℕ) ≤ atTop := (Ultrafilter.of_le _).trans inf_le_left
  have hV' : ∀ᶠ j in (V : Filter ℕ), ∃ i, f j ≤ i ∧ i ≤ I j ∧ len p ω a j i k ≤ h j := (Ultrafilter.of_le _).trans inf_le_right (mem_principal_self _)
  let i : ℕ → ℕ := fun j => if q : ∃ i, f j ≤ i ∧ i ≤ I j ∧ len p ω a j i k ≤ h j then q.choose else 0
  have hi : ∀ᶠ j in (V : Filter ℕ), f j ≤ i j ∧ i j ≤ I j ∧ len p ω a j (i j) k ≤ h j := hV'.mono fun j q => by
    simp only [i, dite_eq_left q]; exact q.choose_spec
  have tI := (at_tendsto g hv hI).mono_left hV
  have tf := hf.1.mono_left hV
  have hT := hV ((T_atTop g.scale).eventually_gt_atTop 0)
  -- the limit time
  obtain ⟨x, ⟨hx0, -⟩, hx⟩ := (isCompact_Icc (a := (0:ℝ)) (b := τ + 1)).ultrafilter_le_nhds (V.map fun j => (i j : ℝ) / T p j) (by
    rw [le_principal_iff]
    change ∀ᶠ j in (V : Filter ℕ), (i j : ℝ) / T p j ∈ Icc (0:ℝ) (τ + 1)
    filter_upwards [hi, hT, tI.eventually_lt_const (show (τ : ℝ) < τ + 1 by linarith)] with j h1 h2 h3
    exact ⟨div_nonneg (Nat.cast_nonneg _) h2.le, (div_le_div_of_nonneg_right (by exact_mod_cast h1.2.1) h2.le).trans h3.le⟩)
  have hx : Tendsto (fun j => (i j : ℝ) / T p j) V (𝓝 x) := hx
  obtain ⟨θ, rfl⟩ : ∃ θ : ℝ≥0, x = θ := ⟨⟨x, hx0⟩, rfl⟩
  have h1 : s ≤ θ := NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto tf hx (by
    filter_upwards [hi, hT] with j h1 h2 using div_le_div_of_nonneg_right (by exact_mod_cast h1.1) h2.le))
  have h2 : θ ≤ τ := NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto hx tI (by
    filter_upwards [hi, hT] with j h1 h2 using div_le_div_of_nonneg_right (by exact_mod_cast h1.2.1) h2.le))
  have hθ : (θ : ℝ≥0∞) < life v := lt_of_le_of_lt (ENNReal.coe_le_coe.2 h2) hτ
  -- a limit of the side at the bad steps lies at or below the level
  have low : ∀ {F : Filter ℕ} [F.NeBot], F ≤ V → ∀ {L : ℝ}, Tendsto (fun j => (len p ω a j (i j) k : ℝ) / p.scale j) F (𝓝 L) → L ≤ D := fun hFV _ hL =>
    le_of_tendsto_of_tendsto hL (hh.mono_left (hFV.trans hV)) (by
      filter_upwards [hFV hi, (hFV.trans hV) (g.scale.eventually_gt_atTop 0)] with j h1 h2 using div_le_div_of_nonneg_right (by exact_mod_cast h1.2.2) h2.le)
  rcases h1.eq_or_lt with rfl | h1
  · exact absurd (low le_rfl (stop_lim g hv hF hθ hf hV hx (hi.mono fun j h => h.1) k)) (not_le.2 (hD _ le_rfl hsτ))
  rcases h2.eq_or_lt with rfl | h2
  · exact absurd (low le_rfl (lim_before g hv hτ h0 hI hV hx (hi.mono fun j h => h.2.1) k)) (not_le.2 hDτ)
  have hDθ := hD θ h1.le h2
  by_cases hG : G (path v) θ = 0
  · exact absurd (low le_rfl (lim_flat g hv hF hθ hG hV hx k)) (not_le.2 hDθ)
  obtain ⟨J, hJ⟩ := at_exists g hv hθ hG
  by_cases hc : ∀ᶠ j in (V : Filter ℕ), J j < i j
  · exact absurd (low le_rfl (lim_after g hv hθ hG hJ hV hx hc k)) (not_le.2 hDθ)
  have hc := (Ultrafilter.eventually_not.2 hc).mono fun j h => not_lt.1 h
  have e1 := low le_rfl (lim_before g hv hθ hG hJ hV hx hc k)
  obtain ⟨k', hne, hs⟩ := other k
  refine no_back hF hne hs hθ hG ⟨s, h1, fun r hr => e1.trans (hD r hr.1.le (hr.2.trans h2)).le⟩

end limit

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω}

/-- The edge of a slot of the rim of a caller lies in its cell. -/
theorem trace_in {j : ℕ} {b : S12.Address} {m ℓ : ℕ} (h : RimAt y ω j b m ℓ) : (trace y ω j ℓ).Nonempty ∧ trace y ω j ℓ ⊆ cellAt y ω j b := by
  obtain ⟨c, hc, hm⟩ := h
  obtain ⟨d, -, hd⟩ := P1312.mem_boundary.1 (List.mem_of_getElem? hm)
  have e : (⋃ s : S03.TutteSide (ST1.representative (y.primary.finite j ω).2.1.1.1), ⋃ _ : sideNumber s = ℓ, tutteSideTrace _ s) = tutteSideTrace _ (c.disk.dart d) := by
    ext q
    simp only [mem_iUnion]
    exact ⟨fun ⟨s, h1, h2⟩ => P656.sideNumber_injective (h1.trans hd.symm) ▸ h2, fun h => ⟨_, hd, h⟩⟩
  unfold trace cellAt
  rw [e, hc]
  exact ⟨(P1492.trace_nonempty _).image _, image_mono (P1487.trace_cell c.disk d)⟩

/-- The direction of counting: along the depth on the left side, against it on the right side. -/
def rule : Rule := fun k _ => decide (k = 0)

/-- **A slot goes into the child which swallows it.** -/
theorem eat_of (S : P1860.Fit y ω) (hF : ∀ a, Fine (side (path (nd (surfaceInput y ω) a)), life (nd (surfaceInput y ω) a))) {a : S12.Address} {s : ℝ≥0} {f : ℕ → ℕ} {p : S12.PrimaryNode}
    (hp : nodeAt (surfaceInput y ω) a = some p) (hf : Stop y.primary ω a p 1 f s) {k : Fin 2} {c : ℝ} {i : ℕ} {τ : ℝ≥0} {e : ℝ} {q : S12.PrimaryNode} {k' : Fin 2} {c' : ℝ} (hE : Eaten (surfaceInput y ω) a s k c i τ e)
    (hq : nodeAt (surfaceInput y ω) (kid a i) = some q) (hO : OnSide q (rule.at k q e) k' c') {n : ℕ → ℕ} (hn : Goes y n c) :
    ∃ n', Goes y n' c' ∧ ∀ᶠ j in atTop, ∃ ℓ, SlotAt y ω j a (f j) k (n j) ℓ ∧ SlotAt y ω j (kid a i) 0 k' (n' j) ℓ ∧ (trace y ω j ℓ).Nonempty ∧ trace y ω j ℓ ⊆ cellAt y ω j (kid a i) := by
  have F := P2066.facts_of S
  have g := S.sam.fine.base
  have hP := g.scale
  obtain ⟨p₁, q₁, h1, h2, hb, hsτ, hneg, hD, hlow, hhigh, he⟩ := hE
  cases h1.symm.trans hp
  cases h2.symm.trans hq
  cases Option.some.inj ((F.node_at a).symm.trans hp)
  cases Option.some.inj ((F.node_at _).symm.trans hq)
  have hv := F.tree.node a
  have hFa := hF a
  set v := nd (surfaceInput y ω) a with hvd
  set w := nd (surfaceInput y ω) (kid a i) with hwd
  obtain ⟨hG, -⟩ := F.jump_of hb
  obtain ⟨I, hI, hkid⟩ := P2078.kid_of S hb
  obtain ⟨_, _, u1, u2, -, h0τ, hlτ, hlim⟩ := hb
  cases Option.some.inj ((F.node_at a).symm.trans u1)
  cases Option.some.inj ((F.node_at _).symm.trans u2)
  have hnb := P143.leftNeBot h0τ
  have hleft : Function.leftLim (sw v k) τ = sideOf v k τ + perimOf w := by
    refine tendsto_nhds_unique (P1311.cd_left (path v) k τ) ?_
    rw [hneg] at hlim
    exact hlim
  set D := sideOf v k s - c with hDd
  have hsl : (s : ℝ≥0∞) < life v := lt_trans (ENNReal.coe_lt_coe.2 hsτ) hlτ
  have pos : ∀ u : ℝ≥0, (u : ℝ≥0∞) < life v → 0 < sideOf v k u := fun u hu => by
    obtain ⟨k₁, hne, -⟩ := other k
    exact not_le.1 fun h => hFa 0 u 0 hu ⟨k, k₁, hne, .inr (.inl (.inl h))⟩
  have hc : 0 < c := by have := hD s le_rfl hsτ; linarith
  have hD0 : 0 < D := (pos τ hlτ).trans hlow
  -- lengths of the side at the three steps
  have ls : Tendsto (fun j => (len y.primary ω a j (f j) k : ℝ) / y.primary.scale j) atTop (𝓝 (sideOf v k s)) := stop_lim g hv hFa hsl hf le_rfl hf.1 (.of_forall fun _ => le_rfl) k
  have tI := at_tendsto g hv hI
  have lb : Tendsto (fun j => (len y.primary ω a j (I j) k : ℝ) / y.primary.scale j) atTop (𝓝 (sideOf v k τ + perimOf w)) :=
    hleft ▸ lim_before g hv hlτ hG hI le_rfl tI (.of_forall fun _ => le_rfl) k
  have tI' : Tendsto (fun j => ((I j + 1 : ℕ) : ℝ) / P1153.T y.primary j) atTop (𝓝 (τ : ℝ)) := by
    have h3 := tI.add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (T_atTop hP))
    rw [add_zero] at h3
    exact h3.congr fun j => by push_cast; rw [add_div]
  have la : Tendsto (fun j => (len y.primary ω a j (I j + 1) k : ℝ) / y.primary.scale j) atTop (𝓝 (sideOf v k τ)) :=
    lim_after g hv hlτ hG hI le_rfl tI' (.of_forall fun j => Nat.lt_succ_self _) k
  have hfI := lt_ev g tendsto_id hf.1 tI (NNReal.coe_lt_coe.2 hsτ)
  have n0 : ∀ᶠ j in atTop, 0 < n j := by
    have h0 : Tendsto (fun j => (((fun _ => 0 : ℕ → ℕ) j : ℕ) : ℝ) / y.primary.scale j) atTop (𝓝 0) := by simp
    exact (nat_lt hP h0 hn hc 0).mono fun j h => by omega
  have n1 := nat_lt hP hn ls (show c < sideOf v k s by linarith) 0
  -- the height above the target
  set h : ℕ → ℕ := fun j => len y.primary ω a j (f j) k - n j with hh
  have lh : Tendsto (fun j => (h j : ℝ) / y.primary.scale j) atTop (𝓝 D) := sub_lim ls hn (n1.mono fun j h' => by simp only [hh]; omega)
  have hst := stays g hv hFa hsτ hlτ hf hG hI (k := k) hD (by rw [hleft]; exact hhigh) lh
  have r1 := nat_lt hP la lh hlow 2
  have r2 := nat_lt hP lh lb hhigh 0
  -- the place on the rim of the child
  set t : ℕ → ℕ := fun j => if k = 0 then len y.primary ω a j (I j) k - (h j + 1) else h j - (len y.primary ω a j (I j + 1) k + 2) with ht
  have lt : Goes y t (rule.at k w e) := by
    by_cases hk : k = 0
    · have e1 : rule.at k w e = sideOf v k τ + perimOf w - D := by simp only [Rule.at, rule, hk, decide_true, ite_true, he]
      rw [e1]
      exact sub_lim lb (add_lim hP 1 lh) (r2.mono fun j h => by simp only [ht, ite_eq_left hk]; omega)
    · have e1 : rule.at k w e = D - sideOf v k τ := by simp only [Rule.at, rule, hk, decide_false, Bool.false_eq_true, ite_false, he]; ring
      rw [e1]
      exact sub_lim lh (add_lim hP 2 la) (r1.mono fun j h => by simp only [ht, ite_eq_right hk]; omega)
  have hx : 0 < rule.at k w e ∧ rule.at k w e < perimOf w := by
    by_cases hk : k = 0
    · simp only [Rule.at, rule, hk, decide_true, ite_true] at he hlow hhigh ⊢; constructor <;> linarith
    · simp only [Rule.at, rule, hk, decide_false, Bool.false_eq_true, ite_false]; constructor <;> linarith
  obtain ⟨n', hn', hev⟩ := turn_of S (F.tree.node (kid a i)) (hF _) hx.1 hx.2 hO lt
  refine ⟨n', hn', ?_⟩
  filter_upwards [hev, hkid, hfI, n0, n1, hst, r1, r2] with j ⟨ℓ, b1, b2⟩ ⟨ev, d, q1, q2, q3⟩ s1 s2 s3 s4 s5 s6
  refine ⟨ℓ, ?_, b2, trace_in b1⟩
  obtain ⟨z, hz⟩ := state_ex q1
  obtain ⟨z0, hz0⟩ := P2078.state_earlier s1.le hz
  have hpe := (request_fair hz q1).1
  have hstep := hpe.2.2.2.1
  rw [state_len hz, state_len (state_next q1)] at hstep
  obtain ⟨m1, m2⟩ := bridge_of (i := k) hstep (by change len y.primary ω a j (I j + 1) k + 1 < len y.primary ω a j (I j) k; omega)
  have m3 := P799.bridgeBoundaries_of _ _ z ev hpe _ _ m1
  have m4 : (z.frame.sideList (sg k)).length = len y.primary ω a j (I j) k := by rw [sg_len, state_len hz]
  have m5 : (z0.frame.sideList (sg k)).length = len y.primary ω a j (f j) k := by rw [sg_len, state_len hz0]
  obtain ⟨d', d1, d2⟩ := b1
  rw [P2066.kid_child] at d1
  cases q3.symm.trans d1
  rw [P505.detachedCaller_disk, m3] at d2
  change (P799.bridgeList z.frame (sg k) (len y.primary ω a j (I j) k - len y.primary ω a j (I j + 1) k - 2))[t j]? = some ℓ at d2
  have htk : t j < len y.primary ω a j (I j) k - len y.primary ω a j (I j + 1) k - 2 := by
    simp only [ht]; split_ifs <;> omega
  rw [child_place _ _ (by omega) htk, m4] at d2
  have hplace : (if k = 0 then len y.primary ω a j (I j) k - 1 - t j else len y.primary ω a j (I j) k - (len y.primary ω a j (I j) k - len y.primary ω a j (I j + 1) k - 2) + t j) = h j := by
    simp only [ht]; split_ifs <;> omega
  rw [hplace] at d2
  obtain ⟨m, hm⟩ : ∃ m, I j = f j + m := ⟨I j - f j, by omega⟩
  rw [kept_from hz0 m (hm ▸ q1) (hm ▸ hz) fun l l1 l2 => s4 l l1 (hm ▸ l2)] at d2
  exact ⟨z0, hz0, label_at _ _ s2 (by omega) (by rw [m5]; exact d2)⟩

end CriticalFK.P2217
#print axioms CriticalFK.P2217.eat_of
