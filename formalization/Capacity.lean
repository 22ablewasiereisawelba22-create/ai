import Lean

/-! Integer potential for sorted path counts. The slight slack in the base
14/11 is useful for a short arithmetic proof checked by the Lean kernel. -/

namespace DagFormal

structure Top where
  x1 : Nat
  x2 : Nat
  x3 : Nat
  x4 : Nat
  x5 : Nat

namespace Top

def ordered (x : Top) : Prop :=
  x.x2 ≤ x.x1 ∧ x.x3 ≤ x.x2 ∧ x.x4 ≤ x.x3 ∧ x.x5 ≤ x.x4

def push (x : Top) (k : Nat) : Top := ⟨k, x.x1, x.x2, x.x3, x.x4⟩

def cap (x : Top) : Nat → Nat
  | 0 => 0
  | 1 => x.x1
  | 2 => x.x1 + x.x2
  | 3 => x.x1 + x.x2 + x.x3
  | 4 => x.x1 + x.x2 + x.x3 + x.x4
  | 5 => x.x1 + x.x2 + x.x3 + x.x4 + x.x5
  | n + 6 => x.x1 + x.x2 + x.x3 + x.x4 + (n + 2) * x.x5

def A (x : Top) : Nat := 207875 * x.x1
def B (x : Top) : Nat := 161803 * x.x1 + 100000 * x.x2
def C (x : Top) : Nat := 102000 * (x.x1 + x.x2 + x.x3)
def D (x : Top) : Nat := 128474 * x.x1 + 79401 * (x.x2 + x.x3)
def E (x : Top) : Nat := 80187 * (x.x1 + x.x2 + x.x3 + x.x4)

def gauge (x : Top) : Nat := max x.A (max x.B (max x.C (max x.D x.E)))

theorem A_le (x : Top) : x.A ≤ x.gauge := Nat.le_max_left _ _

private theorem B_le (x : Top) : x.B ≤ x.gauge :=
  Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)

private theorem C_le (x : Top) : x.C ≤ x.gauge :=
  Nat.le_trans (Nat.le_max_left _ _)
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))

private theorem D_le (x : Top) : x.D ≤ x.gauge :=
  Nat.le_trans (Nat.le_max_left _ _)
    (Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))

private theorem E_le (x : Top) : x.E ≤ x.gauge :=
  Nat.le_trans (Nat.le_max_right _ _)
    (Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))

private theorem scaled_max {f a b c : Nat}
    (ha : f * a ≤ c) (hb : f * b ≤ c) : f * max a b ≤ c := by
  by_cases h : a ≤ b
  · simpa [Nat.max_eq_right h] using hb
  · have h' : b ≤ a := by omega
    simpa [Nat.max_eq_left h'] using ha

private theorem gauge_of_rows {x : Top} {f b : Nat}
    (a : f * x.A ≤ b) (c₁ : f * x.B ≤ b) (c₂ : f * x.C ≤ b)
    (d : f * x.D ≤ b) (e : f * x.E ≤ b) : f * x.gauge ≤ b :=
  scaled_max a (scaled_max c₁ (scaled_max c₂ (scaled_max d e)))

private theorem push_mono (x : Top) {u v : Nat} (h : u ≤ v) :
    (x.push u).gauge ≤ (x.push v).gauge := by
  have h' : 1 * (x.push u).gauge ≤ (x.push v).gauge := by
    apply gauge_of_rows
    · refine Nat.le_trans ?_ (A_le (x.push v))
      simp [A, push]
      omega
    · refine Nat.le_trans ?_ (B_le (x.push v))
      simp [B, push]
      omega
    · refine Nat.le_trans ?_ (C_le (x.push v))
      simp [C, push]
      omega
    · refine Nat.le_trans ?_ (D_le (x.push v))
      simp [D, push]
      omega
    · refine Nat.le_trans ?_ (E_le (x.push v))
      simp [E, push]
      omega
  simpa using h'

private theorem step_1 (x : Top) (h : x.ordered) :
    11 * (x.push (x.cap 1)).gauge ≤ 14 * x.gauge := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  apply gauge_of_rows
  · refine Nat.le_trans ?_ (Nat.mul_le_mul_left 14 (A_le x))
    simp [A, push, cap]
    omega
  · refine Nat.le_trans ?_ (Nat.mul_le_mul_left 14 (A_le x))
    simp [B, A, push, cap]
    omega
  · refine Nat.le_trans ?_ (Nat.mul_le_mul_left 14 (B_le x))
    simp [C, B, push, cap]
    omega
  · have hA := A_le x
    have hB := B_le x
    have hmix : 110 * (x.push (x.cap 1)).D ≤ 14 * (x.A + 9 * x.B) := by
      simp [D, A, B, push, cap]
      omega
    omega
  · refine Nat.le_trans ?_ (Nat.mul_le_mul_left 14 (B_le x))
    simp [E, B, push, cap]
    omega

private theorem step_2 (x : Top) (h : x.ordered) :
    121 * (x.push (x.cap 2)).gauge ≤ 196 * x.gauge := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  apply gauge_of_rows
  · refine Nat.le_trans ?_ (Nat.mul_le_mul_left 196 (B_le x))
    simp [A, B, push, cap]
    omega
  · refine Nat.le_trans ?_ (Nat.mul_le_mul_left 196 (B_le x))
    simp [B, push, cap]
    omega
  · refine Nat.le_trans ?_ (Nat.mul_le_mul_left 196 (B_le x))
    simp [C, B, push, cap]
    omega
  · refine Nat.le_trans ?_ (Nat.mul_le_mul_left 196 (B_le x))
    simp [D, B, push, cap]
    omega
  · refine Nat.le_trans ?_ (Nat.mul_le_mul_left 196 (B_le x))
    simp [E, B, push, cap]
    omega

private theorem step_3 (x : Top) (h : x.ordered) :
    1331 * (x.push (x.cap 3)).gauge ≤ 2744 * x.gauge := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  apply gauge_of_rows
  · refine Nat.le_trans ?_ (Nat.mul_le_mul_left 2744 (C_le x))
    simp [A, C, push, cap]
    omega
  · refine Nat.le_trans ?_ (Nat.mul_le_mul_left 2744 (D_le x))
    simp [B, D, push, cap]
    omega
  · refine Nat.le_trans ?_ (Nat.mul_le_mul_left 2744 (B_le x))
    simp [C, B, push, cap]
    omega
  · refine Nat.le_trans ?_ (Nat.mul_le_mul_left 2744 (C_le x))
    simp [D, C, push, cap]
    omega
  · refine Nat.le_trans ?_ (Nat.mul_le_mul_left 2744 (B_le x))
    simp [E, B, push, cap]
    omega

private theorem step_4 (x : Top) (h : x.ordered) :
    14641 * (x.push (x.cap 4)).gauge ≤ 38416 * x.gauge := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  apply gauge_of_rows
  · refine Nat.le_trans ?_ (Nat.mul_le_mul_left 38416 (E_le x))
    simp [A, E, push, cap]
    omega
  · refine Nat.le_trans ?_ (Nat.mul_le_mul_left 38416 (C_le x))
    simp [B, C, push, cap]
    omega
  · refine Nat.le_trans ?_ (Nat.mul_le_mul_left 38416 (B_le x))
    simp [C, B, push, cap]
    omega
  · refine Nat.le_trans ?_ (Nat.mul_le_mul_left 38416 (B_le x))
    simp [D, B, push, cap]
    omega
  · refine Nat.le_trans ?_ (Nat.mul_le_mul_left 38416 (B_le x))
    simp [E, B, push, cap]
    omega

private theorem step_5 (x : Top) (h : x.ordered) :
    161051 * (x.push (x.cap 5)).gauge ≤ 537824 * x.gauge := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  apply gauge_of_rows
  · refine Nat.le_trans ?_ (Nat.mul_le_mul_left 537824 (E_le x))
    simp [A, E, push, cap]
    omega
  · refine Nat.le_trans ?_ (Nat.mul_le_mul_left 537824 (C_le x))
    simp [B, C, push, cap]
    omega
  · refine Nat.le_trans ?_ (Nat.mul_le_mul_left 537824 (B_le x))
    simp [C, B, push, cap]
    omega
  · refine Nat.le_trans ?_ (Nat.mul_le_mul_left 537824 (B_le x))
    simp [D, B, push, cap]
    omega
  · refine Nat.le_trans ?_ (Nat.mul_le_mul_left 537824 (A_le x))
    simp [E, A, push, cap]
    omega

private theorem step_6 (x : Top) (h : x.ordered) :
    1771561 * (x.push (x.cap 6)).gauge ≤ 7529536 * x.gauge := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  apply gauge_of_rows
  · refine Nat.le_trans ?_ (Nat.mul_le_mul_left 7529536 (C_le x))
    simp [A, C, push, cap]
    omega
  · refine Nat.le_trans ?_ (Nat.mul_le_mul_left 7529536 (B_le x))
    simp [B, push, cap]
    omega
  · refine Nat.le_trans ?_ (Nat.mul_le_mul_left 7529536 (A_le x))
    simp [C, A, push, cap]
    omega
  · refine Nat.le_trans ?_ (Nat.mul_le_mul_left 7529536 (B_le x))
    simp [D, B, push, cap]
    omega
  · refine Nat.le_trans ?_ (Nat.mul_le_mul_left 7529536 (A_le x))
    simp [E, A, push, cap]
    omega

private theorem successive_cap (x : Top) (h : x.ordered) (n : Nat) :
    11 * x.cap (n + 1 + 6) ≤ 14 * x.cap (n + 6) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  have hsum : x.cap (n + 1 + 6) =
      x.cap (n + 6) + x.x5 := by
    simp [cap, Nat.add_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> omega
  have hlo : x.x5 ≤ (n + 2) * x.x5 := by
    have h' := Nat.mul_le_mul_right x.x5 (show 1 ≤ n + 2 by omega)
    simpa using h'
  rw [hsum]
  simp only [cap]
  omega

private theorem push_ratio (x : Top) {u v : Nat} (h : 11 * u ≤ 14 * v) :
    11 * (x.push u).gauge ≤ 14 * (x.push v).gauge := by
  apply gauge_of_rows
  · refine Nat.le_trans ?_ (Nat.mul_le_mul_left 14 (A_le (x.push v)))
    simp [A, push]
    omega
  · refine Nat.le_trans ?_ (Nat.mul_le_mul_left 14 (B_le (x.push v)))
    simp [B, push]
    omega
  · refine Nat.le_trans ?_ (Nat.mul_le_mul_left 14 (C_le (x.push v)))
    simp [C, push]
    omega
  · refine Nat.le_trans ?_ (Nat.mul_le_mul_left 14 (D_le (x.push v)))
    simp [D, push]
    omega
  · refine Nat.le_trans ?_ (Nat.mul_le_mul_left 14 (E_le (x.push v)))
    simp [E, push]
    omega

private theorem large_step (x : Top) (h : x.ordered) (n : Nat) :
    11 ^ (n + 6) * (x.push (x.cap (n + 6))).gauge ≤ 14 ^ (n + 6) * x.gauge := by
  induction n with
  | zero => exact step_6 x h
  | succ n ih =>
    rw [show n + 1 + 6 = n + 6 + 1 by omega, Nat.pow_succ, Nat.pow_succ]
    change (11 ^ (n + 6) * 11) * (x.push (x.cap (n + 1 + 6))).gauge ≤
      (14 ^ (n + 6) * 14) * x.gauge
    have a := Nat.mul_le_mul_left (11 ^ (n + 6)) (push_ratio x (successive_cap x h n))
    have b := Nat.mul_le_mul_left 14 ih
    simp only [Nat.mul_assoc] at a ⊢
    calc
      _ ≤ 11 ^ (n + 6) * (14 * (x.push (x.cap (n + 6))).gauge) := a
      _ = 14 * (11 ^ (n + 6) * (x.push (x.cap (n + 6))).gauge) := by ac_rfl
      _ ≤ 14 * (14 ^ (n + 6) * x.gauge) := b
      _ = _ := by ac_rfl

private theorem cap_step (x : Top) (h : x.ordered) {d : Nat} (hd : 0 < d) :
    11 ^ d * (x.push (x.cap d)).gauge ≤ 14 ^ d * x.gauge := by
  match d with
  | 0 => omega
  | 1 => exact step_1 x h
  | 2 => exact step_2 x h
  | 3 => exact step_3 x h
  | 4 => exact step_4 x h
  | 5 => exact step_5 x h
  | n + 6 => exact large_step x h n

/-- A single step is bounded when its new count is at most the largest
possible sum with that arity. -/
theorem step (x : Top) (h : x.ordered) {d u : Nat} (hd : 0 < d) (hu : u ≤ x.cap d) :
    11 ^ d * (x.push u).gauge ≤ 14 ^ d * x.gauge :=
  Nat.le_trans (Nat.mul_le_mul_left _ (push_mono x hu)) (cap_step x h hd)

end Top

end DagFormal
