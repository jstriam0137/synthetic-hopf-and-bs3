{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module R43PrimaryWords where

-- The primary parts separate. Only the same ninth square occurs
-- in the two nonzero words on a degree-48 input.

open import Cubical.Foundations.Prelude
open import PointwiseAdem using (E; add)

private module R43PrimaryAdem where
  -- Pointwise Adem relations used on the primary summands.
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
  open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺)
  open import PointwiseAdemNormalForm using (adem)

  open import PointwiseRightAdem public using (sq-1-2-48; sq-1-2-52; sq-1-4-50)

  open import ProbeColumnAdem public using (first-four; two-five; seven-four; chi-four)

  abstract
    sq-1-5-48 : (x : E 48) → (Sq⁺ 53 1 (Sq⁺ 48 5 x)) ≡ (0ₖ 54)
    sq-1-5-48 = adem 48 1 5 tt

    sq-7-5-48 : (x : E 48) → (Sq⁺ 53 7 (Sq⁺ 48 5 x)) ≡ (Sq⁺ 51 9 (Sq⁺ 48 3 x))
    sq-7-5-48 = adem 48 7 5 tt

    sq-5-5-50 : (x : E 50) → (Sq⁺ 55 5 (Sq⁺ 50 5 x)) ≡ (Sq⁺ 51 9 (Sq⁺ 50 1 x))
    sq-5-5-50 = adem 50 5 5 tt

    sq-1-6-48 : (x : E 48) → (Sq⁺ 54 1 (Sq⁺ 48 6 x)) ≡ (Sq⁺ 48 7 x)
    sq-1-6-48 = adem 48 1 6 tt

    sq-5-7-48 : (x : E 48) → (Sq⁺ 55 5 (Sq⁺ 48 7 x)) ≡ (0ₖ 60)
    sq-5-7-48 = adem 48 5 7 tt

    sq-1-3-51 : (x : E 51) → (Sq⁺ 54 1 (Sq⁺ 51 3 x)) ≡ (0ₖ 55)
    sq-1-3-51 = adem 51 1 3 tt

    sq-5-3-52 : (x : E 52) → (Sq⁺ 55 5 (Sq⁺ 52 3 x)) ≡ (0ₖ 60)
    sq-5-3-52 = adem 52 5 3 tt

    sq-1-5-49 : (x : E 49) → (Sq⁺ 54 1 (Sq⁺ 49 5 x)) ≡ (0ₖ 55)
    sq-1-5-49 = adem 49 1 5 tt

    sq-1-7-47 : (x : E 47) → (Sq⁺ 54 1 (Sq⁺ 47 7 x)) ≡ (0ₖ 55)
    sq-1-7-47 = adem 47 1 7 tt

    sq-8-5-47 : (x : E 47) → (Sq⁺ 52 8 (Sq⁺ 47 5 x)) ≡ (Sq⁺ 51 9 (Sq⁺ 47 4 x))
    sq-8-5-47 = adem 47 8 5 tt

    sq-2-4-47 : (x : E 47) → (Sq⁺ 51 2 (Sq⁺ 47 4 x)) ≡ (add 53 (Sq⁺ 48 5 (Sq⁺ 47 1 x)) (Sq⁺ 47 6 x))
    sq-2-4-47 = adem 47 2 4 tt

    sq-1-1-48 : (x : E 48) → (Sq⁺ 49 1 (Sq⁺ 48 1 x)) ≡ (0ₖ 50)
    sq-1-1-48 = adem 48 1 1 tt

open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (lUnitₖ; rUnitₖ; assocₖ; commₖ)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺; Sq⁺-zero)
open import R43SecondarySquare using (row)
open R43PrimaryAdem

left : E 53 → E 60
left u = add 60 (Sq⁺ 56 4 (Sq⁺ 54 2 (Sq⁺ 53 1 u))) (Sq⁺ 53 7 u)
right : E 54 → E 60
right u = Sq⁺ 55 5 (Sq⁺ 54 1 u)

abstract
  separate : (u : E 53) (v : E 54) → row u v ≡ add 60 (left u) (right v)
  separate u v = cong (add 60 _) (commₖ 60 (right v) (Sq⁺ 53 7 u)) ∙ assocₖ 60 _ _ _

  closed : (u : E 53) → Sq⁺ 53 1 u ≡ 0ₖ 54 → left u ≡ Sq⁺ 53 7 u
  closed u h = cong (λ z → add 60 z (Sq⁺ 53 7 u))
    (cong (Sq⁺ 56 4) (cong (Sq⁺ 54 2) h ∙ Sq⁺-zero 54 2) ∙ Sq⁺-zero 56 4)
    ∙ lUnitₖ 60 _

  left₄₁ : (r : E 48) → left (Sq⁺ 49 4 (Sq⁺ 48 1 r)) ≡ 0ₖ 60
  left₄₁ r = cong₂ (add 60)
    (cong (Sq⁺ 56 4) (cong (Sq⁺ 54 2) (first-four (Sq⁺ 48 1 r))
      ∙ two-five (Sq⁺ 48 1 r) ∙ cong (Sq⁺ 50 6) (sq-1-1-48 r) ∙ Sq⁺-zero 50 6)
      ∙ Sq⁺-zero 56 4) (seven-four (Sq⁺ 48 1 r)) ∙ rUnitₖ 60 _

  left₅ : (r : E 48) → left (Sq⁺ 48 5 r) ≡ Sq⁺ 51 9 (Sq⁺ 48 3 r)
  left₅ r = closed _ (sq-1-5-48 r) ∙ sq-7-5-48 r

  right₄₂ : (r : E 48) → right (Sq⁺ 50 4 (Sq⁺ 48 2 r)) ≡ Sq⁺ 51 9 (Sq⁺ 48 3 r)
  right₄₂ r = cong (Sq⁺ 55 5) (sq-1-4-50 (Sq⁺ 48 2 r)) ∙ sq-5-5-50 (Sq⁺ 48 2 r)
    ∙ cong (Sq⁺ 51 9) (sq-1-2-48 r)

  right₅₁ : (r : E 48) → right (Sq⁺ 49 5 (Sq⁺ 48 1 r)) ≡ 0ₖ 60
  right₅₁ r = cong (Sq⁺ 55 5) (sq-1-5-49 (Sq⁺ 48 1 r)) ∙ Sq⁺-zero 55 5

  right₆ : (r : E 48) → right (Sq⁺ 48 6 r) ≡ 0ₖ 60
  right₆ r = cong (Sq⁺ 55 5) (sq-1-6-48 r) ∙ sq-5-7-48 r

  right₃ : (v : E 51) → right (Sq⁺ 51 3 v) ≡ 0ₖ 60
  right₃ v = cong (Sq⁺ 55 5) (sq-1-3-51 v) ∙ Sq⁺-zero 55 5

  right₂₁ : (v : E 51) → right (Sq⁺ 52 2 (Sq⁺ 51 1 v)) ≡ 0ₖ 60
  right₂₁ v = cong (Sq⁺ 55 5) (sq-1-2-52 (Sq⁺ 51 1 v)) ∙ sq-5-3-52 (Sq⁺ 51 1 v)

  right₅₂ : (u : E 47) → right (Sq⁺ 49 5 (Sq⁺ 47 2 u)) ≡ 0ₖ 60
  right₅₂ u = cong (Sq⁺ 55 5) (sq-1-5-49 (Sq⁺ 47 2 u)) ∙ Sq⁺-zero 55 5

  right₇ : (u : E 47) → right (Sq⁺ 47 7 u) ≡ 0ₖ 60
  right₇ u = cong (Sq⁺ 55 5) (sq-1-7-47 u) ∙ Sq⁺-zero 55 5

  ninth : (u : E 47) → Sq⁺ 51 1 (Sq⁺ 47 4 u) ≡ 0ₖ 52 →
    Sq⁺ 51 9 (Sq⁺ 47 4 u) ≡ 0ₖ 60
  ninth u a = sym (sq-8-5-47 u) ∙ cong (Sq⁺ 52 8) (sym (chi-four u) ∙ a) ∙ Sq⁺-zero 52 8

  sixth : (u : E 47) → Sq⁺ 47 1 u ≡ 0ₖ 48 → Sq⁺ 47 6 u ≡ Sq⁺ 51 2 (Sq⁺ 47 4 u)
  sixth u a = sym (sq-2-4-47 u
    ∙ cong (λ z → add 53 z (Sq⁺ 47 6 u)) (cong (Sq⁺ 48 5) a ∙ Sq⁺-zero 48 5) ∙ lUnitₖ 53 _)
