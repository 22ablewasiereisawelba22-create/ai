import Ordered

/-! Local loss for binary steps of a descending path-count program. -/

namespace DagFormal

open scoped List

private theorem head_bounds {a u : Nat} {tail : List Nat}
    (h : Descending (a :: tail)) (hu : u ∈ a :: tail) : u ≤ a := by
  rcases List.mem_cons.mp hu with rfl | hu
  · exact Nat.le_refl _
  · exact (List.pairwise_cons.mp h).1 u hu

/-- Any two distinct predecessor occurrences contribute at most twice the head. -/
theorem binary_sum_le_twice_head {a u v : Nat} {tail : List Nat}
    (h : Descending (a :: tail)) (hp : [u, v] <+ a :: tail) : u + v ≤ 2 * a := by
  have hu := head_bounds h (hp.mem (by simp : u ∈ [u, v]))
  have hv := head_bounds h (hp.mem (by simp : v ∈ [u, v]))
  omega

/-- The maximum binary sum uses the two largest occurrences. -/
theorem binary_sum_le_top_two {a b u v : Nat} {tail : List Nat}
    (h : Descending (a :: b :: tail)) (hp : [u, v] <+ a :: b :: tail) : u + v ≤ a + b := by
  have hab : b ≤ a := head_bounds h (by simp)
  have hb : Descending (b :: tail) := (List.pairwise_cons.mp h).2
  cases hp with
  | cons _ hs =>
    have ht := binary_sum_le_twice_head hb hs
    omega
  | cons₂ _ hs =>
    have hv := head_bounds hb (hs.mem (by simp : v ∈ [v]))
    omega

/-- A strictly submaximal binary sum is bounded above by the first plus third
    largest occurrences. Values may coincide even though occurrences differ. -/
theorem nonmaximal_binary_sum_le {a b c u v : Nat} {tail : List Nat}
    (h : Descending (a :: b :: c :: tail)) (hp : [u, v] <+ a :: b :: c :: tail)
    (hStrict : u + v < a + b) : u + v ≤ a + c := by
  have hab : b ≤ a := head_bounds h (by simp)
  have hac : c ≤ a := head_bounds h (by simp)
  have hb : Descending (b :: c :: tail) := (List.pairwise_cons.mp h).2
  have hc : Descending (c :: tail) := (List.pairwise_cons.mp hb).2
  cases hp with
  | cons _ hs =>
    cases hs with
    | cons _ hs =>
      have ht := binary_sum_le_twice_head hc hs
      omega
    | cons₂ _ hs =>
      have hv := head_bounds hc (hs.mem (by simp : v ∈ [v]))
      omega
  | cons₂ _ hs =>
    cases hs with
    | cons _ hs =>
      have hv := head_bounds hc (hs.mem (by simp : v ∈ [v]))
      omega
    | cons₂ _ _ => omega

/-- Indices `a,b,c,d` are the last four counts before a submaximal binary step.
    The earlier binary step at distance two produced `b` from a prefix headed
    by `c,d`. Its gap and the last gap together pay at least `d`. -/
theorem paired_binary_loss {a b c d u v w z : Nat} {tail : List Nat}
    (h : Descending (a :: b :: c :: d :: tail))
    (now : [u, v] <+ a :: b :: c :: d :: tail) (hStrict : u + v < a + b)
    (earlier : [w, z] <+ c :: d :: tail) (hb : b = w + z) :
    d ≤ (a + b - (u + v)) + (c + d - b) := by
  have hNow := nonmaximal_binary_sum_le h now hStrict
  have hC : Descending (c :: d :: tail) :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp h).2).2
  have hEarlier := binary_sum_le_top_two hC earlier
  omega

/-- If the three preceding steps are binary, their factor-two growth turns
    the paired raw loss into a lower bound of one eighth of the current head. -/
theorem paired_binary_scale {a b c d u v s₁ t₁ s₂ t₂ s₃ t₃ : Nat} {tail : List Nat}
    (h : Descending (a :: b :: c :: d :: tail))
    (now : [u, v] <+ a :: b :: c :: d :: tail) (hStrict : u + v < a + b)
    (oneBefore : [s₁, t₁] <+ b :: c :: d :: tail) (ha : a = s₁ + t₁)
    (twoBefore : [s₂, t₂] <+ c :: d :: tail) (hb : b = s₂ + t₂)
    (threeBefore : [s₃, t₃] <+ d :: tail) (hc : c = s₃ + t₃) :
    a ≤ 8 * ((a + b - (u + v)) + (c + d - b)) := by
  have hB : Descending (b :: c :: d :: tail) := (List.pairwise_cons.mp h).2
  have hC : Descending (c :: d :: tail) := (List.pairwise_cons.mp hB).2
  have hD : Descending (d :: tail) := (List.pairwise_cons.mp hC).2
  have hAB := binary_sum_le_twice_head hB oneBefore
  have hBC := binary_sum_le_twice_head hC twoBefore
  have hCD := binary_sum_le_twice_head hD threeBefore
  have hLoss := paired_binary_loss h now hStrict twoBefore hb
  omega

/-- Cross-multiplied normalization: if both denominators are at most
    `scale * (gap₁ + gap₂)`, the sum of the normalized gaps is at least
    `1 / scale` whenever the denominators and scale are positive. The
    statement here is the corresponding denominator-free inequality. -/
theorem binary_charge_cross_mul (gap₁ gap₂ denom₁ denom₂ scale : Nat)
    (h₁ : denom₁ ≤ scale * (gap₁ + gap₂)) (h₂ : denom₂ ≤ scale * (gap₁ + gap₂)) :
    denom₁ * denom₂ ≤ scale * (gap₁ * denom₂ + gap₂ * denom₁) := by
  rcases Nat.le_total denom₁ denom₂ with h | h
  · calc
      denom₁ * denom₂ ≤ denom₁ * (scale * (gap₁ + gap₂)) := Nat.mul_le_mul_left _ h₂
      _ = scale * ((gap₁ + gap₂) * denom₁) := by ac_rfl
      _ = scale * (gap₁ * denom₁ + gap₂ * denom₁) := by rw [Nat.add_mul]
      _ ≤ scale * (gap₁ * denom₂ + gap₂ * denom₁) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)
  · calc
      denom₁ * denom₂ ≤ (scale * (gap₁ + gap₂)) * denom₂ := Nat.mul_le_mul_right _ h₁
      _ = scale * ((gap₁ + gap₂) * denom₂) := by ac_rfl
      _ = scale * (gap₁ * denom₂ + gap₂ * denom₂) := by rw [Nat.add_mul]
      _ ≤ scale * (gap₁ * denom₂ + gap₂ * denom₁) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _)

/-- The paired loss bound with arbitrary integer-scaled normalizers. -/
theorem paired_binary_charge_cross_mul (a gap₁ gap₂ denom₁ denom₂ factor : Nat)
    (hLoss : a ≤ 8 * (gap₁ + gap₂)) (h₁ : denom₁ ≤ factor * a) (h₂ : denom₂ ≤ factor * a) :
    denom₁ * denom₂ ≤ (8 * factor) * (gap₁ * denom₂ + gap₂ * denom₁) := by
  have hCap : factor * a ≤ (8 * factor) * (gap₁ + gap₂) := calc
    factor * a ≤ factor * (8 * (gap₁ + gap₂)) := Nat.mul_le_mul_left _ hLoss
    _ = (8 * factor) * (gap₁ + gap₂) := by ac_rfl
  exact binary_charge_cross_mul _ _ _ _ _ (Nat.le_trans h₁ hCap) (Nat.le_trans h₂ hCap)

private theorem weighted_pair_bound (a gap₁ gap₂ low high : Nat)
    (hLoss : a ≤ 8 * (gap₁ + gap₂)) (hWeight : low ≤ high) :
    low * a ≤ 8 * (gap₁ * low + gap₂ * high) := calc
  low * a ≤ low * (8 * (gap₁ + gap₂)) := Nat.mul_le_mul_left _ hLoss
  _ = 8 * ((gap₁ + gap₂) * low) := by ac_rfl
  _ = 8 * (gap₁ * low + gap₂ * low) := by rw [Nat.add_mul]
  _ ≤ 8 * (gap₁ * low + gap₂ * high) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hWeight) _)

/-- Exact coefficients in the basis `1, φ` of the denominator-cleared golden
    ratio charge. For `φ² = φ + 1`, the left coefficients are those of
    `(φ*a+b)*(φ*c+d)`. The right coefficients are those of
    `8*(φ+1)*(gap₁*(φ*c+d)+gap₂*(φ*a+b))`. -/
theorem paired_golden_charge_coefficients (a b c d gap₁ gap₂ : Nat)
    (hba : b ≤ a) (hca : c ≤ a) (hdb : d ≤ b)
    (hLoss : a ≤ 8 * (gap₁ + gap₂)) :
    a * c + b * d ≤ 8 * ((gap₁ * d + gap₂ * b) + (gap₁ * c + gap₂ * a)) ∧
    a * c + a * d + b * c ≤
      8 * ((gap₁ * d + gap₂ * b) + (gap₁ * c + gap₂ * a) + (gap₁ * c + gap₂ * a)) := by
  constructor
  · calc
      a * c + b * d ≤ a * c + a * d := Nat.add_le_add_left (Nat.mul_le_mul_right _ hba) _
      _ = (c + d) * a := by rw [Nat.add_mul]; ac_rfl
      _ ≤ 8 * (gap₁ * (c + d) + gap₂ * (a + b)) :=
        weighted_pair_bound _ _ _ _ _ hLoss (Nat.add_le_add hca hdb)
      _ = 8 * ((gap₁ * d + gap₂ * b) + (gap₁ * c + gap₂ * a)) := by
        simp only [Nat.mul_add] <;> ac_rfl
  · calc
      a * c + a * d + b * c ≤ a * c + a * d + a * c :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hba) _
      _ = (c + c + d) * a := by simp only [Nat.add_mul] <;> ac_rfl
      _ ≤ 8 * (gap₁ * (c + c + d) + gap₂ * (a + a + b)) :=
        weighted_pair_bound _ _ _ _ _ hLoss (Nat.add_le_add (Nat.add_le_add hca hca) hdb)
      _ = 8 * ((gap₁ * d + gap₂ * b) + (gap₁ * c + gap₂ * a) + (gap₁ * c + gap₂ * a)) := by
        simp only [Nat.mul_add] <;> ac_rfl

#print axioms nonmaximal_binary_sum_le
#print axioms paired_binary_loss
#print axioms paired_binary_scale
#print axioms paired_binary_charge_cross_mul
#print axioms paired_golden_charge_coefficients

end DagFormal
