{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeColumnNull where

-- The obstruction cancels on the first three columns. Write it as
-- (Sq⁴ Sq² Sq¹ + Sq⁷) Sq²v + Sq⁶ Sq³x. After substitution the two
-- summands both reduce to Sq¹⁰ Sq³χ.

open import Cubical.Foundations.Prelude
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (rUnitₖ; lUnitₖ; assocₖ; commₖ)
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (+ₖ≡id-ℤ/2)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺; Sq⁺-additive; Sq⁺-zero)
open import PointwiseAdem using (add; E; first-eight; first-first)
open import ProbeColumnAdem

private
  infixr 22 _+_
  _+_ = add 60
  A : E 53 → E 60
  A u = Sq⁺ 56 4 (Sq⁺ 54 2 (Sq⁺ 53 1 u)) + Sq⁺ 53 7 u
  B : E 51 → E 60
  B x = Sq⁺ 54 6 (Sq⁺ 51 3 x)
  C : E 47 → E 60
  C χ = Sq⁺ 50 10 (Sq⁺ 47 3 χ)
  D : E 51 → E 60
  D v = Sq⁺ 54 6 (Sq⁺ 52 2 (Sq⁺ 51 1 v))
  F : E 51 → E 60
  F v = Sq⁺ 52 8 (Sq⁺ 51 1 v)

  abstract
    combine : (u v w z : E 60) → (u + z + v + w) + z ≡ u + v + w
    combine u v w z = sym (assocₖ 60 u (z + v + w) z) ∙ cong (u +_)
      (sym (assocₖ 60 z (v + w) z) ∙ cong (z +_) (commₖ 60 (v + w) z)
        ∙ assocₖ 60 z z (v + w) ∙ cong (_+ (v + w)) (+ₖ≡id-ℤ/2 60 z) ∙ lUnitₖ 60 _)

    shuffle : (u v w z : E 60) → (w + u + z + v) ≡ (u + v + w) + z
    shuffle u v w z = cong (w +_) (cong (u +_) (commₖ 60 z v) ∙ assocₖ 60 u v z)
      ∙ commₖ 60 w ((u + v) + z)
      ∙ sym (assocₖ 60 (u + v) z w) ∙ cong ((u + v) +_) (commₖ 60 z w)
      ∙ assocₖ 60 (u + v) w z ∙ cong (_+ z) (sym (assocₖ 60 u v w))

    fourth : (v : E 51) → A (Sq⁺ 51 2 v) ≡ D v + F v + Sq⁺ 51 9 v
    fourth v = cong (_+ Sq⁺ 53 7 (Sq⁺ 51 2 v))
      (cong (Sq⁺ 56 4) (cong (Sq⁺ 54 2) (first-two v) ∙ two-three v)
      ∙ Sq⁺-additive 56 4 (Sq⁺ 52 4 (Sq⁺ 51 1 v)) (Sq⁺ 51 5 v)
      ∙ cong₂ _+_ (four-four (Sq⁺ 51 1 v)
        ∙ cong (D v +_) (cong (Sq⁺ 53 7) (first-first v) ∙ Sq⁺-zero 53 7)
        ∙ rUnitₖ 60 _) (four-five v))
      ∙ combine (D v) (F v) (Sq⁺ 51 9 v) (Sq⁺ 53 7 (Sq⁺ 51 2 v))

    first-axis : (χ : E 47) → Sq⁺ 47 1 χ ≡ 0ₖ 48 → Sq⁺ 51 1 (Sq⁺ 47 4 χ) ≡ 0ₖ 52 →
      A (Sq⁺ 49 4 (Sq⁺ 47 2 χ)) ≡ C χ
    first-axis χ a b = cong₂ _+_
      (cong (Sq⁺ 56 4) (cong (Sq⁺ 54 2) (first-four (Sq⁺ 47 2 χ))
        ∙ two-five (Sq⁺ 47 2 χ) ∙ cong (Sq⁺ 50 6) (chi-two χ))
        ∙ four-six (Sq⁺ 47 3 χ)
        ∙ cong (_+ C χ) (cong (Sq⁺ 52 8)
          (chi-three χ ∙ cong₂ (add 52) (cong (Sq⁺ 48 4) a ∙ Sq⁺-zero 48 4)
            (sym (chi-four χ) ∙ b) ∙ lUnitₖ 52 _) ∙ Sq⁺-zero 52 8)
        ∙ lUnitₖ 60 _)
      (seven-four (Sq⁺ 47 2 χ)) ∙ rUnitₖ 60 _

    second-axis : (χ : E 47) → Sq⁺ 47 1 χ ≡ 0ₖ 48 → Sq⁺ 47 12 χ ≡ 0ₖ 59 →
      B (Sq⁺ 47 4 χ) ≡ C χ
    second-axis χ a b = cong (Sq⁺ 54 6) (three-four χ) ∙ six-seven χ
      ∙ cong (C χ +_) (cong₂ _+_ (cong (Sq⁺ 48 12) a ∙ Sq⁺-zero 48 12)
        (sym (first-twelve χ) ∙ cong (Sq⁺ 59 1) b ∙ Sq⁺-zero 59 1) ∙ lUnitₖ 60 _)
      ∙ rUnitₖ 60 _

abstract
  vanishes : (χ : E 47) (x v : E 51) → Sq⁺ 47 1 χ ≡ 0ₖ 48 → Sq⁺ 51 1 x ≡ 0ₖ 52 →
    x ≡ Sq⁺ 47 4 χ → Sq⁺ 51 2 v ≡ Sq⁺ 49 4 (Sq⁺ 47 2 χ) → Sq⁺ 47 12 χ ≡ 0ₖ 59 →
    Sq⁺ 59 1 (Sq⁺ 51 8 v) + D v + B x + F v ≡ 0ₖ 60
  vanishes χ x v a b c e f = cong (_+ (D v + B x + F v)) (first-eight v)
    ∙ shuffle (D v) (F v) (Sq⁺ 51 9 v) (B x)
    ∙ cong₂ _+_ (sym (fourth v) ∙ cong A e ∙ first-axis χ a (cong (Sq⁺ 51 1) (sym c) ∙ b))
      (cong B c ∙ second-axis χ a f)
    ∙ +ₖ≡id-ℤ/2 60 (C χ)

  seventh : (χ : E 47) (x : E 51) → Sq⁺ 47 1 χ ≡ 0ₖ 48 →
    x ≡ Sq⁺ 47 4 χ → Sq⁺ 47 12 χ ≡ 0ₖ 59 →
    Sq⁺ 54 6 (Sq⁺ 51 3 x) ≡ Sq⁺ 50 10 (Sq⁺ 47 3 χ)
  seventh χ x a h b = cong B h ∙ second-axis χ a b

  -- The two separate identities also apply before the final
  -- comparison with the degree-twelve column.
  closed-square : (x : E 51) → Sq⁺ 51 1 x ≡ 0ₖ 52 → A (Sq⁺ 51 2 x) ≡ Sq⁺ 51 9 x
  closed-square x h = fourth x
    ∙ cong₂ _+_ (cong (Sq⁺ 54 6) (cong (Sq⁺ 52 2) h ∙ Sq⁺-zero 52 2) ∙ Sq⁺-zero 54 6)
      (cong (_+ Sq⁺ 51 9 x) (cong (Sq⁺ 52 8) h ∙ Sq⁺-zero 52 8) ∙ lUnitₖ 60 _)
    ∙ lUnitₖ 60 _

  on-integral : (χ : E 47) → Sq⁺ 47 1 χ ≡ 0ₖ 48 → Sq⁺ 51 1 (Sq⁺ 47 4 χ) ≡ 0ₖ 52 →
    A (Sq⁺ 49 4 (Sq⁺ 47 2 χ)) ≡ C χ
  on-integral = first-axis
