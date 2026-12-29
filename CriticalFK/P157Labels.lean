import CriticalFK.P157Child
import CriticalFK.P157Ray

/-! P157: every node has a list of jump labels, and its continuations have continued lists. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P157
open S07 P156 S05

variable {c s : ℝ} {w : Smp} {Q : Measure Smp}

/-- What holds almost surely at all nodes reached by jumps. -/
def Lab (c : ℝ) (w : Smp) : Prop :=
  ∀ a, w ∈ Ev c a.length a → (jumpNode c w a).isSome ∧ MatchedJumps (jumpBranch c w a)

lemma lab_ae (hT : TreeMarkedLaw s Q c) : ∀ᵐ w ∂Q, Lab c w := by
  refine ae_all_iff.2 fun a => ?_
  have h := (ev_nodes hT a.length a).2.and (ev_law hT a.length a).2.1
  filter_upwards [(ae_restrict_iff'₀ (ev_nodes hT a.length a).1).1 h] with w hw he
  exact ⟨(hw he).1, (hw he).2.2⟩

lemma lab_use (hw : Lab c w) {m : ℕ} {a : List ℕ} (h : w ∈ Ev c m a) :
    (jumpNode c w a).isSome ∧ MatchedJumps (jumpBranch c w a) := by
  refine hw a ?_
  exact fun i hi => (h i hi).imp id fun k => ⟨hi, k.2⟩

theorem extend (hw : Lab c w) {m : ℕ} {a₀ : List ℕ} {v : Node} (hv : jumpNode c w a₀ = some v)
    (hE : w ∈ Ev c m a₀) (r : Node) : Pre c w (v ++ r) →
    (∀ k : ℕ, 0 < k → k ≤ r.length → m < a₀.length + k → Pos c w (v ++ r.take k) = false) →
    ∃ b, b.length = r.length ∧ w ∈ Ev c m (a₀ ++ b) ∧ jumpNode c w (a₀ ++ b) = some (v ++ r) := by
  induction r using List.reverseRecOn with
  | nil => exact fun _ _ => ⟨[], rfl, by simpa using hE, by simpa using hv⟩
  | append_singleton r j ih =>
    intro hp hn
    rw [← List.append_assoc] at hp
    obtain ⟨st', h'⟩ := present_iff.1 hp
    obtain ⟨st, ch, h1, h2, -⟩ := states_snoc.1 h'
    obtain ⟨b, hb, hE', hnode⟩ := ih (present_iff.2 ⟨st, h1⟩) fun k hk hkr hm => by
      have := hn k hk (by simp; omega) hm
      rwa [List.take_append_of_le_length hkr] at this
    set a := a₀ ++ b with ha
    have hM := (lab_use hw hE').2
    have hbr : jumpBranch c w a = st.branch := by rw [jumpBranch_some hnode, treeBranch_some h1]
    rw [hbr] at hM
    obtain ⟨σ, hσ, hJ, -, hpos⟩ := hM.1 j ch h2
    obtain ⟨k, hk⟩ := ((P142.isJumpEnumeration.2 _).1 _).1 hJ
    have hAl : Al m a.length (branchPath st.branch) k := by
      rcases lt_or_gt_of_ne hJ.2.2 with h | h
      · exact Or.inl ⟨_, hk, h⟩
      · refine Or.inr ⟨?_, _, hk, h⟩
        by_contra hm
        have hc := hn (r ++ [j]).length (by simp) le_rfl (by simp [ha, hb] at hm ⊢; omega)
        rw [List.take_length, ← List.append_assoc] at hc
        have h3 := positive_snoc (c := c) (w := w) h1 h2
        change Pos c w _ = _ at h3
        rw [h3, hpos.2 h] at hc
        simp at hc
    obtain ⟨n, ch', c1, c2, c3, c4⟩ := cut_some hM hk
    have hnj : n = j := (hM.2 _ hJ).unique ⟨ch', c2, c3, c4⟩ ⟨ch, h2, rfl, hσ.symm⟩
    refine ⟨b ++ [k], by simp [hb], ?_, ?_⟩
    · rw [← List.append_assoc, Ev_snoc]
      refine ⟨?_, hE'⟩
      change Al m a.length (branchPath (jumpBranch c w a)) k
      rw [hbr]; exact hAl
    · rw [← List.append_assoc, ← List.append_assoc, jumpNode_snoc]
      change (jumpNode c w a).bind _ = _
      rw [hnode, Option.bind_some, ← jumpBranch_some hnode, hbr, c1, hnj]; rfl

/-- Every node has a list of labels. -/
theorem node_label (hw : Lab c w) {v : Node} (hv : Pre c w v) :
    ∃ a, a.length = v.length ∧ w ∈ Ev c a.length a ∧ jumpNode c w a = some v := by
  obtain ⟨b, h1, h2, h3⟩ := extend hw (m := v.length) (a₀ := []) (v := []) rfl (by rw [Ev_nil]; trivial) v
    (by simpa using hv) fun k _ hk hm => by simp at hm; omega
  exact ⟨b, h1, by rw [h1]; simpa using h2, by simpa using h3⟩

/-- The domain of a node, addressed by labels. -/
def Dl (c : ℝ) (w : Smp) (a : List ℕ) : Set ℂ :=
  match jumpNode c w a with | none => ∅ | some v => Cl c w v

lemma Dl_some {a : List ℕ} {v : Node} (h : jumpNode c w a = some v) : Dl c w a = Cl c w v := by
  simp only [Dl, h]

/-- Finiteness for labels gives finiteness for nodes. -/
lemma finite_nodes {ι : Type} {V : Set Node} {g : ι → List ℕ} {ε : ℝ} (m : ℕ)
    (h : {i | w ∈ Ev c m (g i) ∧ ENNReal.ofReal ε ≤ Metric.ediam (Dl c w (g i))}.Finite)
    (hV : ∀ v ∈ V, ENNReal.ofReal ε ≤ Metric.ediam (Cl c w v) ∧ ∃ i, w ∈ Ev c m (g i) ∧ jumpNode c w (g i) = some v) : V.Finite := by
  refine (h.image fun i => (jumpNode c w (g i)).getD []).subset fun v hv => ?_
  obtain ⟨h1, i, h2, h3⟩ := hV v hv
  exact ⟨i, ⟨h2, by rw [Dl_some h3]; exact h1⟩, by simp only [h3, Option.getD_some]⟩

/-- Both finiteness clauses of `Sound`, from the statement on labels. -/
theorem sib_neg (hw : Lab c w)
    (h1 : ∀ a : List ℕ, ∀ ε > 0, {k : ℕ | w ∈ Ev c (a.length + 1) (a ++ [k]) ∧
      ENNReal.ofReal ε ≤ Metric.ediam (Dl c w (a ++ [k]))}.Finite)
    (h2 : ∀ a : List ℕ, ∀ ε > 0, {b : List ℕ | w ∈ Ev c a.length (a ++ b) ∧
      ENNReal.ofReal ε ≤ Metric.ediam (Dl c w (a ++ b))}.Finite) :
    (∀ v, ∀ ε > 0, {j | ENNReal.ofReal ε ≤ Metric.ediam (Cl c w (v ++ [j]))}.Finite) ∧
    (∀ v, ∀ ε > 0, {r : Node | (∀ k : ℕ, 0 < k → k ≤ r.length → Pos c w (v ++ r.take k) = false) ∧
      ENNReal.ofReal ε ≤ Metric.ediam (Cl c w (v ++ r))}.Finite) := by
  have pre_of : ∀ {u : Node} {ε : ℝ}, 0 < ε → ENNReal.ofReal ε ≤ Metric.ediam (Cl c w u) → Pre c w u := by
    intro u ε hε h
    by_contra hn
    rw [Cl, ite_eq_right hn, Metric.ediam_empty] at h
    exact absurd h (not_le.2 (ENNReal.ofReal_pos.2 hε))
  have anc : ∀ {u r : Node}, Pre c w (u ++ r) → Pre c w u := by
    intro u r
    induction r using List.reverseRecOn with
    | nil => intro h; simpa using h
    | append_singleton r j ih => intro h; rw [← List.append_assoc] at h; exact ih (nested _ _ h).1
  constructor
  · intro v ε hε
    by_cases hv : Pre c w v
    · obtain ⟨a, -, hE, hn⟩ := node_label hw hv
      have := finite_nodes (V := (fun j => v ++ [j]) '' {j | ENNReal.ofReal ε ≤ Metric.ediam (Cl c w (v ++ [j]))})
        (a.length + 1) (h1 a ε hε) (by
          rintro _ ⟨j, hj, rfl⟩
          refine ⟨hj, ?_⟩
          obtain ⟨b, hb, h3, h4⟩ := extend hw (m := a.length + 1) hn (Ev_mono c (Nat.le_succ _) a hE) [j] (pre_of hε hj)
            fun k hk hk' hm => by simp at hk'; omega
          obtain ⟨k, rfl⟩ := List.length_eq_one_iff.1 hb
          exact ⟨k, h3, h4⟩)
      exact this.of_finite_image (fun i _ j _ h => by simpa using h)
    · convert finite_empty
      ext j
      exact iff_of_false (fun hj => hv (anc (pre_of hε hj))) id
  · intro v ε hε
    by_cases hv : Pre c w v
    · obtain ⟨a, -, hE, hn⟩ := node_label hw hv
      refine Set.Finite.of_finite_image (f := fun r => v ++ r) ?_ (fun i _ j _ h => by simpa using h)
      refine finite_nodes a.length (h2 a ε hε) ?_
      rintro _ ⟨r, ⟨hr, hj⟩, rfl⟩
      refine ⟨hj, ?_⟩
      obtain ⟨b, -, h3, h4⟩ := extend hw (m := a.length) hn hE r (pre_of hε hj) fun k hk hk' _ => hr k hk hk'
      exact ⟨b, h3, h4⟩
    · convert finite_empty
      ext j
      exact iff_of_false (fun hj => hv (anc (pre_of hε hj.2))) id

end CriticalFK.P157
