{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ProjectiveThree where

-- A degree prime to five on CP¹ extends over the next two cells.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; assoc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base
open import StemSeven.ProjectiveExtension
open import SuspendedEtaChain using (four-three-square)
open import StemThree.JamesExponent using (six-three-exponent)

power-add : (a b : ℕ) (x : L) → power a x ∙ power b x ≡ power (a + b) x
power-add 0 b x = sym (lUnit _)
power-add (suc a) b x = sym (assoc x _ _) ∙ cong (x ∙_) (power-add a b x)

power-times : (a b : ℕ) (x : L) → power a (power b x) ≡ power (a · b) x
power-times 0 b x = refl
power-times (suc a) b x = cong (power b x ∙_) (power-times a b x) ∙ power-add b (a · b) x

bottom : CP.HP 1 → CP.HP 3
bottom x = CP.inclusion 2 (CP.inclusion 1 x)

Section : ℕ → Type₀
Section d = Σ[ g ∈ (CP.HP 3 → L) ] ((x : CP.HP 1) → g (bottom x) ≡ power d (basis x))

abstract
  four : E 1 2
  four x = cong (·π' 3 x) (π'-rUnit 3 x) ∙ four-three-square x

  six : E 2 12
  six = six-three-exponent

  build : PT.∥ Section 24 ∥₁
  build = PT.rec PT.squash₁ (λ { (f , path) → PT.map (λ { (g , eq) →
    g , λ x → eq (CP.inclusion 1 x) ∙ cong (power 12) (path x) ∙ power-times 12 2 (basis x) })
    (extend 2 12 six f) }) (extend 1 2 four basis)
