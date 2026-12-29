import CriticalFK.P157Domain
import CriticalFK.P140Tree

/-! P157: infinite rays of the recursion (p. 66), for one sample. Deterministic. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P157
open S07 S05 S04

variable {c : ℝ} {w : Smp}

abbrev Pre (c : ℝ) (w : Smp) (v : Node) : Prop := (recursiveTiling c w).present v = true
abbrev Dom (c : ℝ) (w : Smp) (v : Node) : Set ℂ := (recursiveTiling c w).domain v
abbrev Pos (c : ℝ) (w : Smp) (v : Node) : Bool := (recursiveTiling c w).positive v

/-- Closed domain, empty at absent nodes. -/
def Cl (c : ℝ) (w : Smp) (v : Node) : Set ℂ := if Pre c w v then closure (Dom c w v) else ∅

/-- What the proof uses about one sample. -/
structure Sound (c : ℝ) (w : Smp) : Prop where
  ok : AllOk c w
  /-- a positive child traces a loop of the ensemble -/
  pos : ∀ v st, treeStates c w.1 v = some st → ∀ j ch, st.branch.exploration.offspring j = some ch →
    ch.positive = true → ∃ i : ST3.Occurrence w.2,
      OnePoint.some '' (st.intoAncestor '' (ch.image '' Icc 0 ch.perimeter)) = (ST3.occurrenceLoop i).trace
  sib : ∀ v, ∀ ε > 0, {j | ENNReal.ofReal ε ≤ ediam (Cl c w (v ++ [j]))}.Finite
  neg : ∀ v, ∀ ε > 0, {r : Node | (∀ k : ℕ, 0 < k → k ≤ r.length → Pos c w (v ++ r.take k) = false) ∧
    ENNReal.ofReal ε ≤ ediam (Cl c w (v ++ r))}.Finite

lemma dom_nc (h : AllOk c w) {v : Node} (hv : Pre c w v) : ∃ f, Noncollapsed f ∧ Dom c w v = f '' ball 0 1 ∧
    MapsTo f (closedBall 0 1) (closedBall 0 1) ∧ MapsTo f (ball 0 1) (ball 0 1) := by
  obtain ⟨st, hs⟩ := present_iff.1 hv
  obtain ⟨a, b, b'⟩ := into_ok h v st hs
  exact ⟨_, a, domain_some hs, b, b'⟩

lemma dom_cl (h : AllOk c w) {v : Node} (hv : Pre c w v) : closure (Dom c w v) ⊆ closedBall 0 1 := by
  obtain ⟨f, a, e, b, -⟩ := dom_nc h hv
  rw [e, nc_closure a]; exact b.image_subset

lemma cl_nested (v : Node) (j : ℕ) : Cl c w (v ++ [j]) ⊆ Cl c w v := by
  unfold Cl
  by_cases h : Pre c w (v ++ [j])
  · obtain ⟨h1, h2⟩ := nested v j h
    rw [ite_eq_left h, ite_eq_left h1]; exact closure_mono h2
  · rw [ite_eq_right h]; exact empty_subset _

/-- A child is strictly smaller than its parent. -/
lemma dom_ne (h : AllOk c w) {v : Node} {j : ℕ} (hv : Pre c w (v ++ [j])) : Dom c w (v ++ [j]) ≠ Dom c w v := by
  obtain ⟨st', h'⟩ := present_iff.1 hv
  obtain ⟨st, ch, h1, h2, rfl⟩ := states_snoc.1 h'
  have k := cut_ok h1 (h v st h1) h2
  obtain ⟨a, -, -⟩ := into_ok h v st h1
  change (recursiveTiling c w).domain _ ≠ (recursiveTiling c w).domain _
  rw [domain_some h1, domain_some h']
  change (st.intoAncestor ∘ ch.chart) '' ball 0 1 ≠ st.intoAncestor '' ball 0 1
  rw [image_comp]
  exact fun e => k.ne ((a.2.2.image_eq_image_iff k.sub Subset.rfl).1 e)

/-- The loop of a positive child is the boundary of its domain. -/
lemma pos_trace (h : Sound c w) {v : Node} {j : ℕ} (hv : Pre c w (v ++ [j])) (hp : Pos c w (v ++ [j]) = true) :
    ∃ i : ST3.Occurrence w.2,
      (ST3.occurrenceLoop i).trace = OnePoint.some '' frontier (Dom c w (v ++ [j])) := by
  obtain ⟨st', h'⟩ := present_iff.1 hv
  obtain ⟨st, ch, h1, h2, rfl⟩ := states_snoc.1 h'
  have hp' : ch.positive = true := by rw [← positive_snoc h1 h2]; exact hp
  obtain ⟨i, hi⟩ := h.pos v st h1 j ch h2 hp'
  refine ⟨i, ?_⟩
  have a := (into_ok h.ok _ _ h').1
  rw [← hi, image_circle h1 h2 (h.ok _ _ h'), ← image_comp]
  change _ = OnePoint.some '' frontier ((recursiveTiling c w).domain _)
  rw [domain_some h']
  change _ = OnePoint.some '' frontier ((childLaunch st ch (w.1.2.2 (v ++ [j]))).intoAncestor '' ball 0 1)
  rw [nc_frontier a]
  change _ = OnePoint.some '' ((st.intoAncestor ∘ ch.chart) '' sphere 0 1)
  simp only [image_comp]

/-- The prefix of length `n` of a ray. -/
def pre (ray : ℕ → ℕ) (n : ℕ) : Node := List.ofFn (fun i : Fin n => ray i.val)

lemma pre_succ (ray : ℕ → ℕ) (n : ℕ) : pre ray (n + 1) = pre ray n ++ [ray n] := by
  unfold pre; rw [List.ofFn_succ_last]; rfl

lemma pre_length (ray : ℕ → ℕ) (n : ℕ) : (pre ray n).length = n := by simp [pre]

lemma pre_add (ray : ℕ → ℕ) (m k : ℕ) : pre ray (m + k) = pre ray m ++ pre (fun i => ray (m + i)) k := by
  induction k with
  | zero => simp [pre]
  | succ k ih => rw [← add_assoc, pre_succ, ih, pre_succ, List.append_assoc]

lemma pre_take (ray : ℕ → ℕ) {k n : ℕ} (h : k ≤ n) : (pre ray n).take k = pre ray k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pre_add, List.take_append_of_le_length (pre_length ray k).ge, List.take_of_length_le (pre_length ray k).le]

theorem ray_null (h : Sound c w) (ray : ℕ → ℕ) : Tendsto (fun n => ediam (Cl c w (pre ray n))) atTop (𝓝 0) := by
  have hanti : Antitone fun n => Cl c w (pre ray n) :=
    antitone_nat_of_succ_le fun n => by rw [pre_succ]; exact cl_nested _ _
  rw [ENNReal.tendsto_nhds_zero]
  by_contra hcon
  push Not at hcon
  obtain ⟨e, he, hf⟩ := hcon
  have hbig : ∀ n, e < ediam (Cl c w (pre ray n)) := fun n => by
    obtain ⟨m, hm, h1⟩ := (hf.forall_exists_of_atTop n)
    exact h1.trans_le (ediam_mono (hanti hm))
  obtain ⟨ε, hε, hεe⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ n, ENNReal.ofReal ε ≤ ediam (Cl c w (pre ray n)) := by
    obtain ⟨x, hx0, hx⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 he
    exact ⟨x, by exact_mod_cast hx0, fun n => by rw [ENNReal.ofReal_coe_nnreal]; exact hx.le.trans (hbig n).le⟩
  have hp : ∀ n, Pre c w (pre ray n) := fun n => by
    by_contra hn
    have := hbig n
    rw [Cl, ite_eq_right hn, ediam_empty] at this
    exact not_lt_zero this
  have hC : ∀ n, Cl c w (pre ray n) = closure (Dom c w (pre ray n)) := fun n => ite_eq_left (hp n)
  by_cases hfin : ∃ N, ∀ n > N, Pos c w (pre ray n) = false
  · obtain ⟨N, hN⟩ := hfin
    refine (h.neg (pre ray N) ε hε).not_infinite ?_
    have hinj : Function.Injective (pre fun i => ray (N + i)) := fun a b e => by
      rw [← pre_length (fun i => ray (N + i)) a, e, pre_length]
    refine (infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨n, rfl⟩
    refine ⟨fun k hk hkn => ?_, by rw [← pre_add]; exact hεe _⟩
    rw [pre_length] at hkn
    rw [pre_take _ hkn, ← pre_add]
    exact hN _ (by omega)
  · push Not at hfin
    obtain ⟨δ, hδ, hd⟩ := sphere_diam hε
    set I : Set ℕ := {n | 0 < n ∧ Pos c w (pre ray n) = true} with hI
    have hIinf : I.Infinite := by
      refine Set.infinite_of_not_bddAbove ?_
      rintro ⟨N, hN⟩
      obtain ⟨n, hn, h1⟩ := hfin N
      have : n ∈ I := ⟨by omega, by simpa using h1⟩
      exact absurd (hN this) (not_le.2 hn)
    have hocc : ∀ n : I, ∃ i : ST3.Occurrence w.2,
        (ST3.occurrenceLoop i).trace = OnePoint.some '' frontier (Dom c w (pre ray n)) := by
      rintro ⟨n, hn0, hn⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0.ne'
      have h1 := hp (m + 1)
      simp only [Nat.succ_eq_add_one] at hn ⊢
      rw [pre_succ] at hn h1 ⊢
      exact pos_trace h h1 hn
    choose occ hocc using hocc
    have hlarge : ∀ n : I, δ < (ST3.occurrenceLoop (occ n)).diameter := fun n => by
      obtain ⟨f, a, e1, -⟩ := dom_nc h.ok (hp n)
      change δ < Metric.diam (ST3.occurrenceLoop (occ n)).trace
      rw [hocc n]
      refine hd _ (frontier_subset_closure.trans (dom_cl h.ok (hp n))) ((hεe n).trans ?_)
      rw [hC, e1]; exact nc_diam a
    have hIi : Infinite I := hIinf.to_subtype
    have hfinT := ST3.finite_large_occurrences w.2 δ hδ
    obtain ⟨a, b, hab, he⟩ : ∃ a b : I, a.1 < b.1 ∧ occ a = occ b := by
      have : Finite {i : ST3.Occurrence w.2 | δ < (ST3.occurrenceLoop i).diameter} := hfinT.to_subtype
      obtain ⟨x, y, hxy, hx⟩ := Finite.exists_ne_map_eq_of_infinite
        (fun n : I => (⟨occ n, hlarge n⟩ : {i : ST3.Occurrence w.2 | δ < (ST3.occurrenceLoop i).diameter}))
      have hx' := congrArg Subtype.val hx
      rcases lt_or_gt_of_ne (Subtype.val_injective.ne hxy) with h1 | h1
      · exact ⟨x, y, h1, hx'⟩
      · exact ⟨y, x, h1, hx'.symm⟩
    have hfr : frontier (Dom c w (pre ray b)) = frontier (Dom c w (pre ray a)) := by
      have := (hocc b).symm.trans ((congrArg (fun i => (ST3.occurrenceLoop i).trace) he.symm).trans (hocc a))
      exact OnePoint.coe_injective.image_injective this
    have hdan : Antitone fun n => Dom c w (pre ray n) :=
      antitone_nat_of_succ_le fun n => by
        have := hp (n + 1)
        rw [pre_succ] at this ⊢; exact (nested _ _ this).2
    obtain ⟨f, a1, e1, -⟩ := dom_nc h.ok (hp a)
    obtain ⟨g, b1, e2, -⟩ := dom_nc h.ok (hp b)
    have hEq : Dom c w (pre ray b) = Dom c w (pre ray a) := by
      refine eq_of_frontier (e2 ▸ nc_open b1) (e1 ▸ nc_conn a1) (e1 ▸ nc_open a1) (hdan hab.le) ?_ hfr
      rw [e2]; exact (nonempty_ball.2 one_pos).image g
    have h2 := hp (a + 1)
    have h3 : Dom c w (pre ray (a + 1)) = Dom c w (pre ray a) :=
      Subset.antisymm (hdan (Nat.le_succ _)) (hEq ▸ hdan (Nat.succ_le_of_lt hab))
    rw [pre_succ] at h2 h3
    exact dom_ne h.ok h2 h3

/-- Finitely many nodes have a large domain. -/
theorem finite_large (h : Sound c w) : ∀ ε > 0, {v | ENNReal.ofReal ε ≤ ediam (Cl c w v)}.Finite :=
  P140.NullTree_finite_of (Cl c w) ⟨cl_nested, fun v ε hε => h.sib v ε hε, ray_null h⟩

theorem mesh_null (h : Sound c w) : Tendsto (generationMesh (recursiveTiling c w)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  obtain ⟨x, hx0, hx⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 he
  have hf := (finite_large h x (by exact_mod_cast hx0)).image List.length
  obtain ⟨N, hN⟩ := hf.bddAbove
  filter_upwards [eventually_gt_atTop N] with n hn
  refine iSup_le fun v => ?_
  by_contra hc
  rw [not_le] at hc
  have : v.1.length ≤ N := hN ⟨v.1, ?_, rfl⟩
  · rw [v.2] at this; omega
  · change ENNReal.ofReal _ ≤ ediam (Cl c w v.1)
    rw [ENNReal.ofReal_coe_nnreal]
    refine hx.le.trans (hc.le.trans ?_)
    unfold Cl
    split_ifs <;> simp

end CriticalFK.P157
