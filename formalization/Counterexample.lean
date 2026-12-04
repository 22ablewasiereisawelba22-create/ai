import Ordered

namespace DagFormal

open scoped List

abbrev ReplayState := List Nat × Nat

/-- Each row selects predecessor counts by occurrence in the current list.
The counter accumulates one edge per selected occurrence. -/
def replay : List (List Nat) → ReplayState → Option ReplayState
  | [], state => some state
  | picked :: rest, (l, m) =>
      if picked <+ l ∧ picked ≠ [] ∧ l.headD 0 ≤ picked.sum then
        replay rest (picked.sum :: l, m + picked.length)
      else none

theorem replay_sound (rows : List (List Nat)) {initial final : ReplayState}
    (w : OrderedProgram initial.1 initial.2) (h : replay rows initial = some final) :
    OrderedProgram final.1 final.2 := by
  induction rows generalizing initial with
  | nil =>
    have eq : initial = final := Option.some.inj h
    simpa [eq] using w
  | cons picks rest ih =>
    obtain ⟨l, m⟩ := initial
    simp only [replay] at h
    split at h
    · rename_i valid
      exact ih (OrderedProgram.addStep w valid.1 valid.2.1 valid.2.2) h
    · simp at h

def Attains (K budget : Nat) : Prop :=
  ∃ l m, OrderedProgram l m ∧ l.headD 0 = K ∧ 0 < m ∧ m ≤ budget

private theorem witnesses (rows : List (List Nat)) (l : List Nat) (m : Nat)
    (run : replay rows ([1], 0) = some (l, m)) (hm : 0 < m) :
    Attains (l.headD 0) m :=
  ⟨l, m, replay_sound rows OrderedProgram.init run, rfl, hm, Nat.le_refl m⟩

/-- The graph in v1, Section 6. The four nonstandard rows are at vertices
3, 7, 14 and 16, where the older parent's index is i-3. -/
def example1143 : List (List Nat) :=
  [[1], [1, 1], [2, 1], [3, 2], [5, 3], [8, 5], [13, 5], [18, 13],
   [31, 18], [49, 31], [80, 49], [129, 80], [209, 129], [338, 129], [467, 338], [805, 338]]

theorem realizes_1143 : Attains 1143 31 := by
  exact witnesses example1143
    [1143, 805, 467, 338, 209, 129, 80, 49, 31, 18, 13, 8, 5, 3, 2, 1, 1] 31
    (by decide) (by decide)

/-- A two-path gadget followed by a Fibonacci ladder. -/
def example1220 : List (List Nat) :=
  [[1], [1, 1], [2], [2, 2], [4, 2], [6, 4], [10, 6], [16, 10],
   [26, 16], [42, 26], [68, 42], [110, 68], [178, 110], [288, 178], [466, 288], [754, 466]]

theorem realizes_1220 : Attains 1220 30 := by
  exact witnesses example1220
    [1220, 754, 466, 288, 178, 110, 68, 42, 26, 16, 10, 6, 4, 2, 2, 1, 1] 30
    (by decide) (by decide)

/-- The bracket expresses a strict separation from the previous capacity,
and an attainable larger count at the current budget. -/
def CapacityBracket (K budget : Nat) : Prop :=
  (∀ l m, OrderedProgram l m → m < budget → l.headD 0 < K) ∧
  (∃ larger, K < larger ∧ Attains larger budget)

theorem predicted_second_target_fails :
    CapacityBracket (34 * 33 + 21) 30 ∧ Attains (34 * 33 + 21) 31 := by
  refine ⟨⟨?_, ⟨1220, by decide, realizes_1220⟩⟩, realizes_1143⟩
  intro l m p hm
  exact below_1143_at_29 p (by omega)

/-- The claimed second target has baseline 30 and falls short of excess 2. -/
theorem predicted_second_target_not_two_extra :
    CapacityBracket (34 * 33 + 21) 30 ∧
      ¬ (∀ l m, OrderedProgram l m → l.headD 0 = 34 * 33 + 21 → 32 ≤ m) := by
  refine ⟨predicted_second_target_fails.1, ?_⟩
  intro h
  obtain ⟨l, m, p, hK, _, hm⟩ := predicted_second_target_fails.2
  have hl := h l m p hK
  omega

#print axioms OrderedProgram.capacity_bound
#print axioms predicted_second_target_not_two_extra

end DagFormal
