import CriticalFK.P1920Whole
import CriticalFK.P1920Reads
import CriticalFK.P1984Kin

/-! P1984: the chart without the callers which are kept whole (`trim`). Such a caller may have no allowed target, and then no legal blueprint
contains it; it is put back as an ordinary disk which a step cuts off. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1984
open I01 S08 S03 P799 P873 P872 P865
open P1302 (callers childStep readsTarget entered stopStep)
open P1598 (rq pc)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x y : PalmSample} {a a' b : S12.Address}

/-- A caller, not a root, on which no request works and which has the list of an earlier birth. -/
def Kept (c : FiniteChartCode) (x : PalmSample) (b : S12.Address) : Prop := b ≠ [] ∧ b ≠ [0] ∧ ¬ readsTarget c b ∧ poolBirth x b ≠ b

/-- The requests without those of the kept callers. -/
def trim (c : FiniteChartCode) (x : PalmSample) : FiniteChartCode :=
  { c with key := { c.key with requests := Encodable.encode ((rq c).filter fun r => decide (¬ Kept c x r.address)) } }

theorem trim_requests : mosaicRequests (trim c x).key.requests = (rq c).filter fun r => decide (¬ Kept c x r.address) := by
  unfold mosaicRequests trim
  simp only [Encodable.encodek, Option.getD_some]

theorem trim_mem {r : MosaicRequest} : r ∈ mosaicRequests (trim c x).key.requests ↔ r ∈ rq c ∧ ¬ Kept c x r.address := by
  rw [trim_requests, List.mem_filter, decide_eq_true_eq]

theorem trim_reads : readsTarget (trim c x) a ↔ readsTarget c a := by
  constructor
  · rintro ⟨r, hr, h⟩
    exact ⟨r, (trim_mem.1 hr).1, h⟩
  · intro h
    obtain ⟨r, hr, rfl, h1⟩ := id h
    exact ⟨r, trim_mem.2 ⟨hr, fun hk => hk.2.2.1 h⟩, rfl, h1⟩

/-- What is used of the chart x: callers form a tree, the parents are readers. -/
theorem whole_half (H : H22.Whole c P m x) : Half c x where
  caller := fun _ ha => P1920.caller_some H ha
  up := fun _ hb h1 h2 => P1596.drop_mem hb h1 h2
  kid := fun _ hb h1 h2 => by
    obtain ⟨_, l, _, _, h, -⟩ := P1920.child_some H hb h1 h2
    exact ⟨l, h⟩
  inj := fun b hb b' hb' h1 h2 h1' h2' hp hs => by
    obtain ⟨s, h3⟩ := P1596.child_of h1 h2
    obtain ⟨s', h3'⟩ := P1596.child_of h1' h2'
    rw [← hp] at h3'
    obtain ⟨D, hD⟩ := P1920.caller_some H (P1920.blue_used H)
    obtain ⟨⟨p, p2⟩, hp', -, -⟩ := root_callers hD
    refine P1920.steps_injective (D := fun s => if s then p2 else p) hp' H hb hb' ?_ ?_
    · rw [h3, h3', P1596.side_child, P1596.side_child]
    · rw [h3, h3'] at hs ⊢
      rw [P1596.stepAddr_child, P1596.stepAddr_child, hs]

theorem trim_callers (H : H22.Whole c P m x) : a ∈ callers (trim c x) ↔ a ∈ callers c ∧ ¬ Kept c x a := by
  constructor
  · intro h
    obtain ⟨r, hr, hu⟩ := P1597.mem_callers.1 h
    obtain ⟨h1, h2⟩ := trim_mem.1 hr
    have hm := P1597.mem_callers.2 ⟨r, h1, hu⟩
    refine ⟨hm, fun hk => ?_⟩
    rcases P1514.under_strict hu with h3 | ⟨s, h3⟩
    · rw [h3] at hk; exact h2 hk
    · have hs : child a s ∈ callers c := P1597.mem_callers.2 ⟨r, h1, h3⟩
      have := P1920.child_reads H hs (child_ne s).1 (child_ne s).2
      rw [P1597.child_dropLast] at this
      exact hk.2.2.1 this
  · rintro ⟨h1, h2⟩
    obtain ⟨t, ht⟩ := H.2.2.1.1 a h1
    exact P1597.mem_callers.2 ⟨_, trim_mem.2 ⟨ht, h2⟩, .refl⟩

/-- A trimmed caller with a step or an old list is a reader. -/
theorem trim_shown (H : H22.Whole c P m x) (h : a ∈ callers (trim c x)) (h1 : 0 < stopStep c x P m a ∨ H22.Shows (trim c x) a (poolBirth x a)) :
    readsTarget c a := by
  rcases h1 with h1 | h1 | h1
  · exact P1920.step_reads H h1
  · exact trim_reads.1 h1
  · by_contra h2
    obtain ⟨h3, h4⟩ := (trim_callers H).1 h
    obtain ⟨d, hd⟩ := P1920.caller_some H h3
    have hf : ¬ d.fresh = true := fun hf => h1 (by rw [← P1920.freshAt_eq hd, P1920.birth_iff H h3] at hf; exact hf.symm)
    obtain ⟨h5, h6, -⟩ := P1920.birth_up H h3 (by rw [P1920.freshAt_eq hd]; simpa using hf)
    exact h4 ⟨h5, h6, h2, Ne.symm h1⟩

end CriticalFK.P1984
