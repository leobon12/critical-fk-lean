import CriticalFK.P2188Unique
import CriticalFK.P1736
import CriticalFK.P1986Geo

/-! P2188, part 2: **equal limits, bounded difference** (`P2114.Gap5`), from the convergence of the readings.
The two runs of `P2113.Duo` are taken to be ONE run (`self_duo`): then `Duo.spots` says that every place is one integer combination of readings, and the difference of two places is constant from some size on or of the order of the
scale (`P2113.tame_ring`). The second is impossible: both readings, divided by the scale, tend to V (`Gap4`, `reads_unique`). The target of a caller which is kept whole needs no case of its own. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2188
open I01 P965 P2069 P1995 P598 P2067 P1645 P2114 P2113

theorem same_time (t : MosaicTime) : SameTime t t := by cases t <;> trivial

theorem same_request (r : MosaicRequest) : SameRequest r r := by
  cases r <;> first | trivial | exact ⟨same_time _, same_time _⟩ | exact same_time _

theorem same_form (q : MosaicRequests) : SameForm q q where
  length := rfl
  form := fun i r r' h h' => by cases h.symm.trans h'; exact ⟨same_request r, rfl, rfl⟩
  names := fun i j r s r' s' h1 h2 h3 h4 n _ l _ => by cases h1.symm.trans h3; cases h2.symm.trans h4; exact Iff.rfl

/-- The named callers of an admissible stage are there. -/
theorem prefix_caller {S : Stage} (hA : Adms S) {i : ℕ} {r : MosaicRequest} (hr : S.req i = some r) (n : ℕ) : (mosaicCaller S.x (S.addr i n)).isSome = true := by
  obtain ⟨c, hc⟩ := P1736.caller_some hA (List.mem_of_getElem? hr)
  obtain ⟨d, hd⟩ := P964.take_some _ hc n
  have : S.addr i n = r.address.take n := by unfold Stage.addr; rw [hr]; rfl
  rw [this, hd]; rfl

/-- One admissible stage has the clock of itself. -/
theorem same_clock {S : Stage} (hA : Adms S) : SameClock S S where
  callers := fun i r n hr _ => ⟨prefix_caller hA hr n, prefix_caller hA hr n⟩
  jumps := fun i r hr hj => by
    obtain ⟨z, e, -, h, -⟩ := jump_data hA hr hj
    have h : (S.piece i).bind (·.events.head?) = some e := h
    rw [h]; exact ⟨rfl, rfl⟩
  zero := fun _ _ _ _ => ⟨Iff.rfl, Iff.rfl⟩
  order := fun _ _ _ _ _ _ _ _ _ => ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩
  ends := fun _ _ _ _ _ => ⟨Iff.rfl, Iff.rfl⟩
  slices := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl
  births := fun i r n hr hn h0 => by
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (prefix_caller hA hr (n + 1))
    have e : S.addr i (n + 1) = r.address.take (n + 1) := by unfold Stage.addr; rw [hr]; rfl
    rcases P1311.address_cases (S.addr i (n + 1)) with h | h | ⟨a, s, h⟩
    · rw [e] at h
      have := congrArg List.length h
      simp only [List.length_take, List.length_nil] at this
      omega
    · exact absurd h h0
    · rw [h] at hd ⊢
      obtain ⟨-, l, -, -, h1, -⟩ := P1986.child_two hd
      exact ⟨l, l, h1, h1, fun _ _ _ _ _ => ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩⟩

theorem same_walk (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : TwinWalk c x P m c x P m where
  order := fun _ _ _ _ _ _ _ _ _ => Iff.rfl
  ring := fun _ _ _ _ _ _ _ _ _ _ h => ⟨h, Iff.rfl⟩
  side := fun _ _ _ _ => rfl
  born := fun i r j s s' n _ _ h h' _ => by cases h.symm.trans h'; exact Iff.rfl
  fresh := fun j s s' n h h' _ => by cases h.symm.trans h'; rfl

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {z : Ω × MosaicMarks} {h : ℕ}

/-- **One good run, twice.** -/
theorem self_duo (H : Pt p z h) : Duo p z h p z h where
  one := H
  two := H
  form := same_form _
  clock := H.site.adm.mono fun _ hA => same_clock hA
  walk := .of_forall fun _ => same_walk _ _ _ _
  far := fun i n q q' l _ _ δ hδ hf => by
    filter_upwards [hf, H.site.ready.base.scale.eventually_gt_atTop 0] with j h1 h2 v v' w w' ⟨_, _, r3, r4⟩
    have h3 := h1 w w' w w' ⟨r3, r4, r3, r4⟩
    have h4 : 0 < δ * ((run p z h).stage j).P := mul_pos hδ h2
    exact_mod_cast (by linarith : (w : ℝ) < w')

/-- **The difference of two places** at one caller and one cut: one sequence, constant from some size on or of the order of the scale. -/
theorem gap_tame (H : Pt p z h) (i n : ℕ) (f f' : Spot) (l : Loc) : ∃ y : ℕ → ℤ, Tame p.scale y ∧
    ∀ᶠ j in atTop, ∀ v v', Reads ((run p z h).stage j) f (((run p z h).stage j).addr i n) l v → Reads ((run p z h).stage j) f' (((run p z h).stage j).addr i n) l v' → v - v' = y j := by
  have D := self_duo H
  obtain ⟨a, b, hn, ha⟩ := D.name_addr i n
  obtain rfl : a = b := (ha 0).1.symm.trans (ha 0).2
  obtain ⟨y₁, x₁, H₁, T₁⟩ := D.spots f l a a hn
  obtain ⟨y₂, x₂, H₂, T₂⟩ := D.spots f' l a a hn
  refine ⟨_, tame_ring H.rings ((H₁.sub H₂).mono (L' := Cutting p z.1 h z.2) fun _ _ _ _ _ h => h.1), ?_⟩
  filter_upwards [T₁, T₂] with j t₁ t₂ v v' r₁ r₂
  rw [(ha j).1] at r₁ r₂
  rw [(t₁ _ _ r₁ r₁).1, (t₂ _ _ r₂ r₂).1]

/-- **`P2114.Gap5` from `P2114.Gap4`.** -/
theorem Gap5_of_limits (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (hC : CriticalFK.S02.T1_1) (h9 : CriticalFK.S08.P5_9) (g4 : CriticalFK.P2114.Gap4) : CriticalFK.P2114.Gap5 := by
  intro κ Ω _ x hx ex h
  filter_upwards [g4 κ Ω x hx ex h, pt_ae hT hF hC h9 hx h, Measure.quasiMeasurePreserving_fst.ae (P1860.fit_ae hT hF hx)] with p a1 a2 a3 hA i n f f' l b V hb l1 l2
  obtain ⟨y, hy, hd⟩ := gap_tame (a2 hA) i n f f' l
  have fine := P2135.tree_fine a3.1
  -- a place which is read infinitely often tends to V
  have lim : ∀ g : Spot, LReads (surfaceInput x p.1) (mosaicRequests h) p.2 (cutsOf (mosaicRequests h) p.2) g b l V →
      (∃ᶠ j in atTop, ∃ v, Reads (stages x h p j) g ((stages x h p j).addr i n) l v) → ∀ ε > 0, ∀ᶠ j in atTop, ∀ v, Reads (stages x h p j) g ((stages x h p j).addr i n) l v → |(v : ℝ) / x.primary.scale j - V| ≤ ε := by
    intro g hg hr
    obtain ⟨b', V', h1, h2, h3⟩ := a1 hA i n g l hr
    obtain rfl := name_unique fine _ hb h1
    rwa [reads_unique a3.1 g _ _ _ _ _ rfl hg h2]
  by_cases hQ : ∃ᶠ j in atTop, (∃ v, Reads (stages x h p j) f ((stages x h p j).addr i n) l v) ∧ ∃ v, Reads (stages x h p j) f' ((stages x h p j).addr i n) l v
  swap
  · exact ⟨0, (not_frequently.1 hQ).mono fun j hj v v' r r' => (hj ⟨⟨v, r⟩, ⟨v', r'⟩⟩).elim⟩
  rcases hy with ⟨d, hy⟩ | ⟨c, hc, hy⟩
  · refine ⟨d.natAbs, ?_⟩
    filter_upwards [hd, hy] with j h1 h2 v v' r r'
    rw [h1 v v' r r', h2, Int.natCast_natAbs]
  · exfalso
    have hc' : 0 < |c| / 4 := by positivity
    obtain ⟨j, ⟨⟨v, r⟩, ⟨v', r'⟩⟩, h1, h2, h3, h4⟩ := (hQ.and_eventually (hd.and ((lim f l1 (hQ.mono fun _ h => h.1) _ hc').and ((lim f' l2 (hQ.mono fun _ h => h.2) _ hc').and
      (Metric.tendsto_nhds.1 hy _ hc'))))).exists
    have k1 := h2 v r
    have k2 := h3 v' r'
    rw [← h1 v v' r r', Real.dist_eq] at h4
    push_cast at h4
    rw [sub_div] at h4
    have e : c = ((v : ℝ) / x.primary.scale j - V) - ((v' : ℝ) / x.primary.scale j - V) - ((v : ℝ) / x.primary.scale j - (v' : ℝ) / x.primary.scale j - c) := by ring
    have := abs_pos.2 hc
    have k3 : |c| ≤ |(v : ℝ) / x.primary.scale j - V| + |(v' : ℝ) / x.primary.scale j - V| + |(v : ℝ) / x.primary.scale j - (v' : ℝ) / x.primary.scale j - c| := by
      conv_lhs => rw [e]
      exact (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
    linarith

end CriticalFK.P2188
#print axioms CriticalFK.P2188.Gap5_of_limits
