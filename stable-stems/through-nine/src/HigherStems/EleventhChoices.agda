{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HigherStems.EleventhChoices where

-- The fourth stable stem removes dependence on the right defining
-- nullhomotopy. The left nullhomotopy remains specified; this does not
-- establish vanishing of the complete Toda indeterminacy.
open import Cubical.Foundations.Prelude
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import HigherStems.Eleventh as Eleven
import HigherStems.FourthVanishing as Fourth
import HigherStems.NullhomotopyUniqueness as Nulls

private module V = Nulls.FromVanishing (S₊∙ 23) (S₊∙ 20) Fourth.class-zero

abstract
  right-nulls-equal : (q q′ : Eleven.Bracket.RightNull) → PT.∥ q ≡ q′ ∥₁
  right-nulls-equal = V.equal

  same-left : (p : Eleven.Bracket.LeftNull) (q q′ : Eleven.Bracket.RightNull) →
    Eleven.Bracket.value (p , q) ≡ Eleven.Bracket.value (p , q′)
  same-left p q q′ = PT.rec (ST.squash₂ _ _)
    (cong (λ r → Eleven.Bracket.value (p , r))) (right-nulls-equal q q′)
