import CriticalFK.P1821Core
import CriticalFK.P1159Base

/-! P1821: the maps of one sample and other maps with the same limit tree, alternately in one sequence. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1821
open I01 S08 P965 P1645 P1644

/-- Two sequences alternately. -/
def mix {α : Type*} (u v : ℕ → α) (j : ℕ) : α := if j % 2 = 0 then u (j / 2) else v (j / 2)

theorem mix_even {α : Type*} (u v : ℕ → α) (j : ℕ) : mix u v (2 * j) = u j := by simp [mix]
theorem mix_odd {α : Type*} (u v : ℕ → α) (j : ℕ) : mix u v (2 * j + 1) = v j := by
  simp [mix, show (2 * j + 1) % 2 = 1 by omega, show (2 * j + 1) / 2 = j by omega]

theorem double_top : Tendsto (fun j : ℕ => 2 * j) atTop atTop := tendsto_atTop_mono (fun j => by dsimp; omega) tendsto_id
theorem double_top' : Tendsto (fun j : ℕ => 2 * j + 1) atTop atTop := tendsto_atTop_mono (fun j => by dsimp; omega) tendsto_id
theorem half_top : Tendsto (fun j : ℕ => j / 2) atTop atTop := Nat.tendsto_div_const_atTop two_ne_zero

theorem mix_all {α : Type*} {u v : ℕ → α} {Q : α → Prop} (hu : ∀ j, Q (u j)) (hv : ∀ j, Q (v j)) (j : ℕ) : Q (mix u v j) := by
  unfold mix; split_ifs; exacts [hu _, hv _]

theorem mix_ev {α : Type*} {u v : ℕ → α} {Q : α → Prop} (hu : ∀ᶠ j in atTop, Q (u j)) (hv : ∀ᶠ j in atTop, Q (v j)) :
    ∀ᶠ j in atTop, Q (mix u v j) := by
  filter_upwards [half_top.eventually hu, half_top.eventually hv] with j h1 h2
  unfold mix; split_ifs; exacts [h1, h2]

theorem mix_lim {α β : Type*} {u v : ℕ → α} {F : α → β} {l : Filter β} (hu : Tendsto (fun j => F (u j)) atTop l)
    (hv : Tendsto (fun j => F (v j)) atTop l) : Tendsto (fun j => F (mix u v j)) atTop l := fun s hs =>
  mix_ev (Q := fun a => F a ∈ s) (hu hs) (hv hs)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {h : ℕ}

/-- Other maps with the limit tree and the limit sources of the sample. -/
structure Near (L : PrimaryLimit) (Q : ℕ → ℝ) (y : ℕ → PalmSample) : Prop where
  seq : P1159.Seq Q y L.tree
  weight : ∀ j, palmWeight (Q j) (y j) ≠ 0
  source : ∀ a, Tendsto (fun j => finitePrimarySource (y j) a) atTop (𝓝 (L.sources (Encodable.encode a)))
  seeds : ∀ j (q : SeedKey), (y j).2.1.2 q ∈ Ioo (0:ℝ) 1
  slice : ∀ H : ∀ j, P1159.Placement (y j), SliceBalance (P1159.seqData Q y L.tree H) ()

/-- The alternating sequence as an extraction with one point. -/
def mixData (p : PrimaryData Ω) (ω : Ω) (Q : ℕ → ℝ) (y : ℕ → PalmSample)
    (H : ∀ j, P1159.Placement (mix (fun j => (p.scale j, p.finite j ω)) (fun j => (Q j, y j)) j).2) : PrimaryData Unit :=
  ⟨Measure.dirac (), fun j => (mix (fun j => (p.scale j, p.finite j ω)) (fun j => (Q j, y j)) j).1,
    fun j _ => (mix (fun j => (p.scale j, p.finite j ω)) (fun j => (Q j, y j)) j).2, fun _ => p.limit ω, fun _ j => H j⟩

variable {Q : ℕ → ℝ} {y : ℕ → PalmSample}

/-- The alternating sequence has the properties `Core`. -/
theorem mix_core (C : Core p ω h m) (ht : P1159.TreeGood (p.limit ω).tree) (N : Near (p.limit ω) Q y) (G : ∀ j, P1159.Placement (y j))
    (H : ∀ j, P1159.Placement (mix (fun j => (p.scale j, p.finite j ω)) (fun j => (Q j, y j)) j).2) :
    Core (mixData p ω Q y H) () h m := by
  have g := C.set.ready
  have hs : P1159.Seq (mixData p ω Q y H).scale (fun j => (mixData p ω Q y H).finite j ()) (p.limit ω).tree :=
    ⟨mix_lim (F := Prod.fst) g.base.scale N.seq.scale,
      fun a => mix_lim (F := fun q : ℝ × PalmSample => finitePrimary q.2 q.1 (pairAreaUnit q.1) a) (g.base.node a) (N.seq.node a),
      fun a ε hε => mix_ev (Q := fun q : ℝ × PalmSample => P1159.Balanced q.2 q.1 a ε) (g.base.ring a ε hε) (N.seq.ring a ε hε)⟩
  have b := (P1159.SeqBase_of _ _ _ H ht hs).1
  refine ⟨⟨⟨⟨b.scale, b.node, b.ring, b.life, b.len, b.blue, b.req, b.free⟩, ⟨?_, ?_, hs.node, g.conv.good⟩, g.source, g.quiet, ?_⟩, C.set.fine, C.set.marks⟩,
    fun ε hε => ⟨?_, fun a => ?_⟩, C.keyed, C.far, C.elim, fun w l E i lo hi k η h1 h2 h3 h4 h5 h6 => C.free w l E i lo hi k η h1 h2 h3 h4 h5 ?_⟩
  · exact mix_all (Q := fun q : ℝ × PalmSample => palmWeight q.1 q.2 ≠ 0) g.conv.weight N.weight
  · exact fun a => mix_lim (F := fun q : ℝ × PalmSample => finitePrimarySource q.2 a) (g.conv.source a) (N.source a)
  · exact mix_all (Q := fun q : ℝ × PalmSample => ∀ k : SeedKey, q.2.2.1.2 k ∈ Ioo (0:ℝ) 1) g.seeds N.seeds
  · exact mix_ev (Q := fun q : ℝ × PalmSample => ∀ lo hi : ℕ, lo ≤ hi → hi ≤ palmBlue q.2 →
      |((((List.finRange (centralPanel q.2).length).filter fun i =>
          lo ≤ (centralPanel q.2).baseIndex i ∧ (centralPanel q.2).baseIndex i < hi).length : ℕ) : ℝ) - 2 * ((hi : ℝ) - lo)|
        < ε * q.1) (C.slice ε hε).1 (N.slice G ε hε).1
  · exact mix_ev (Q := fun q : ℝ × PalmSample => ∀ e ∈ requestTrace q.2 a, ∀ side runs,
      e.step = .face side runs → ∀ lo hi : ℕ, lo ≤ hi → hi ≤ runs.length →
        |((((runs.drop lo).take (hi - lo)).sum : ℕ) : ℝ) - ((hi : ℝ) - lo)| < ε * q.1) ((C.slice ε hε).2 a) ((N.slice G ε hε).2 a)
  · have e : ∀ j, mix (fun j => (p.scale j, p.finite j ω)) (fun j => (Q j, y j)) (2 * j) = (p.scale j, p.finite j ω) := mix_even _ _
    refine ⟨(h6.1.comp double_top).congr fun j => ?_, (double_top.eventually h6.2).mono fun j hj => ?_⟩
    · simp only [Function.comp_apply, mixData, e]
    · simpa only [mixData, e] using hj

/-- **Other maps with the same limits decide the chart of the sample.** -/
theorem mix_event (C : Core p ω h m) (ht : P1159.TreeGood (p.limit ω).tree) (N : Near (p.limit ω) Q y) (G : ∀ j, P1159.Placement (y j))
    {groups : List (List ℕ)} {c : FiniteChartCode}
    (hy : ∀ᶠ j in atTop, finiteMosaicAdmissible (y j) (Q j) h m ∧ finiteChartCode (y j) (Q j) h m groups = c) :
    ∀ᶠ j in atTop, finiteMosaicAdmissible (p.finite j ω) (p.scale j) h m ∧ finiteChartCode (p.finite j ω) (p.scale j) h m groups = c := by
  let H : ∀ j, P1159.Placement (mix (fun j => (p.scale j, p.finite j ω)) (fun j => (Q j, y j)) j).2 := fun j =>
    Classical.choice (mix_all (Q := fun q : ℝ × PalmSample => Nonempty (P1159.Placement q.2)) (fun j => ⟨p.placement ω j⟩) (fun j => ⟨G j⟩) j)
  have K := mix_core C ht N G H
  have e : ∀ j, mix (fun j => (p.scale j, p.finite j ω)) (fun j => (Q j, y j)) (2 * j) = (p.scale j, p.finite j ω) := mix_even _ _
  have o : ∀ j, mix (fun j => (p.scale j, p.finite j ω)) (fun j => (Q j, y j)) (2 * j + 1) = (Q j, y j) := mix_odd _ _
  have hA := K.admissible (double_top'.frequently (hy.frequently.mono fun j hj => by simp only [mixData, o]; exact hj.1))
  obtain ⟨d, hd⟩ := K.code hA groups
  have hdc : d = c := by
    obtain ⟨j, h1, h2⟩ := ((double_top'.eventually hd).and hy).exists
    simp only [mixData, o] at h1
    exact h1.symm.trans h2.2
  filter_upwards [double_top.eventually hA, double_top.eventually hd] with j h1 h2
  simp only [mixData, e] at h1 h2
  exact ⟨h1, h2.trans hdc⟩

end CriticalFK.P1821
#print axioms CriticalFK.P1821.mix_event
