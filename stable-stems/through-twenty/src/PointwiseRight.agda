{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PointwiseRight where

-- Realize the degree-64 relation on the degree-48 variable
-- before any set truncation is taken.
open import Cubical.Foundations.Prelude
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (rUnitₖ; lUnitₖ; assocₖ)
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (+ₖ≡id-ℤ/2)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺; Sq⁺-zero)

open import PointwiseAdem

open import PointwiseRightAdem
import PointwiseNinth

M : E 48 → E 60
M x = Sq⁺ 54 6 (Sq⁺ 51 3 (Sq⁺ 48 3 x))
Q : E 48 → E 63
Q x = Sq⁺ 51 12 (Sq⁺ 48 3 x)
T : E 48 → E 54
T x = Sq⁺ 50 4 (Sq⁺ 48 2 x)
R : E 55 → E 64
R x = Sq⁺ 58 6 (Sq⁺ 55 3 x)

private
  X : E 48 → E 64
  X x = Sq⁺ 54 10 (Sq⁺ 51 3 (Sq⁺ 48 3 x))
  abstract
    short : (x : E 48) → Sq⁺ 54 2 (Sq⁺ 51 3 (Sq⁺ 48 3 x)) ≡ Sq⁺ 51 5 (Sq⁺ 48 3 x)
    short x = sq-2-3-51 (Sq⁺ 48 3 x)
      ∙ cong (λ z → add 56 z (Sq⁺ 51 5 (Sq⁺ 48 3 x)))
        (cong (Sq⁺ 52 4) (sq-1-3-48 x) ∙ Sq⁺-zero 52 4)
      ∙ lUnitₖ 56 _

    left : (x : E 48) → Sq⁺ 60 4 (M x) ≡ X x
    left x = four-six (Sq⁺ 51 3 (Sq⁺ 48 3 x))
      ∙ cong (λ z → add 64 z (X x))
        (cong (Sq⁺ 56 8) (short x) ∙ sq-8-5-51 (Sq⁺ 48 3 x)
          ∙ cong (Sq⁺ 55 9) (sq-4-3-48 x) ∙ sq-9-5-50 (Sq⁺ 48 2 x))
      ∙ lUnitₖ 64 _

    right : (x : E 48) → R (Sq⁺ 54 1 (T x)) ≡ add 64 (X x) (Sq⁺ 63 1 (Q x))
    right x = cong (Sq⁺ 58 6)
      (cong (Sq⁺ 55 3) (sq-1-4-50 (Sq⁺ 48 2 x)) ∙ sq-3-5-50 (Sq⁺ 48 2 x)
        ∙ cong (Sq⁺ 51 7) (sq-1-2-48 x))
      ∙ sq-6-7-51 (Sq⁺ 48 3 x) ∙ cong (add 64 (X x))
        (cong (λ z → add 64 z (Sq⁺ 51 13 (Sq⁺ 48 3 x)))
          (cong (Sq⁺ 52 12) (sq-1-3-48 x) ∙ Sq⁺-zero 52 12)
          ∙ lUnitₖ 64 _ ∙ sym (sq-1-12-51 (Sq⁺ 48 3 x)))

abstract
  formula : (x : E 48) → Sq⁺ 60 4 (M x) ≡ add 64 (R (Sq⁺ 54 1 (T x))) (Sq⁺ 63 1 (Q x))
  formula x = left x ∙ sym (rUnitₖ 64 (X x))
    ∙ cong (add 64 (X x)) (sym (+ₖ≡id-ℤ/2 64 (Sq⁺ 63 1 (Q x))))
    ∙ assocₖ 64 (X x) _ _ ∙ cong (λ z → add 64 z (Sq⁺ 63 1 (Q x))) (sym (right x))

  mixed : (x : E 51) → Sq⁺ 55 3 (Sq⁺ 54 1 (Sq⁺ 52 2 (Sq⁺ 51 1 x))) ≡ 0ₖ 58
  mixed x = cong (Sq⁺ 55 3) (sq-1-2-52 (Sq⁺ 51 1 x)) ∙ PointwiseNinth.triple x
