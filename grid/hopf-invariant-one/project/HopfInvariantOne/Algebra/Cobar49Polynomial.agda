{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.Cobar49Polynomial where

-- Interpret the checked finite matrix in the EXISTING Cubical four-variable
-- polynomial ring over F₂. The separating functional is defined on the
-- actual polynomial HIT, not on a surrogate Boolean result type.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Bool.Base
open import Cubical.Data.Bool.Properties using (false≢true; ⊕-identityʳ)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.List.Base using (List; []; _∷_)
import Cubical.Data.Vec as V
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.CommRing.Polynomials.MultivariatePoly
open import Cubical.Algebra.DirectSum.DirectSumHIT.Base
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Ring.Base using (Ring→AbGroup)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import HopfInvariantOne.Algebra.BooleanReflection
open import HopfInvariantOne.Algebra.Cobar49Support
open import HopfInvariantOne.Algebra.Cobar49Enumeration
open import HopfInvariantOne.Algebra.Cobar49Vectors
  using (Word4; word; functional; columnTerms; columnTerms-annihilated;
         sumColumns; sumColumns-annihilated)

PolynomialRing : CommRing ℓ-zero
PolynomialRing = PolyCommRing BoolCR 4

Polynomial : Type
Polynomial = PolynomialRing .fst

module P = CommRingStr (PolynomialRing .snd)
module B = CommRingStr (BoolCR .snd)

exponents : Word4 → V.Vec ℕ 4
exponents (word a b c d) = a V.∷ b V.∷ c V.∷ d V.∷ V.[]

weight : V.Vec ℕ 4 → Bool
weight (a V.∷ b V.∷ c V.∷ d V.∷ V.[]) = support a b c d

evaluate : Polynomial → Bool
evaluate neutral = false
evaluate (base r b) = b and weight r
evaluate (x add y) = evaluate x ⊕ evaluate y
evaluate (addAssoc x y z i) = B.+Assoc (evaluate x) (evaluate y) (evaluate z) i
evaluate (addRid x i) = B.+IdR (evaluate x) i
evaluate (addComm x y i) = B.+Comm (evaluate x) (evaluate y) i
evaluate (base-neutral r i) = false
evaluate (base-add r a b i) = sym (B.·DistL+ a b (weight r)) i
evaluate (trunc x y p q i j) = B.is-set (evaluate x) (evaluate y)
  (cong evaluate p) (cong evaluate q) i j

evaluationHom : AbGroupHom (Ring→AbGroup (CommRing→Ring PolynomialRing))
  (Ring→AbGroup (CommRing→Ring BoolCR))
evaluationHom = evaluate , makeIsGroupHom (λ x y → refl)

monomial : Word4 → Polynomial
monomial w = base (exponents w) true

monomial-evaluation : (w : Word4) → evaluate (monomial w) ≡ functional w
monomial-evaluation (word a b c d) = refl

interpret : List Word4 → Polynomial
interpret [] = neutral
interpret (w ∷ ws) = monomial w add interpret ws

interpret-evaluation : (ws : List Word4)
  → evaluate (interpret ws) ≡ parityList functional ws
interpret-evaluation [] = refl
interpret-evaluation (w ∷ ws) =
  cong₂ _⊕_ (monomial-evaluation w) (interpret-evaluation ws)

column : RelevantColumn → Polynomial
column c = interpret (columnTerms c)

column-annihilated : (c : RelevantColumn) → evaluate (column c) ≡ false
column-annihilated c = interpret-evaluation (columnTerms c) ∙ columnTerms-annihilated c

boundary-sum : List RelevantColumn → Polynomial
boundary-sum cs = interpret (sumColumns cs)

boundary-sum-annihilated : (cs : List RelevantColumn)
  → evaluate (boundary-sum cs) ≡ false
boundary-sum-annihilated cs = interpret-evaluation (sumColumns cs)
  ∙ sumColumns-annihilated cs

target-monomial : Polynomial
target-monomial = monomial (word 1 16 16 16)

target-evaluation : evaluate target-monomial ≡ true
target-evaluation = target-value

target-not-in-boundary-span : (cs : List RelevantColumn)
  → boundary-sum cs ≡ target-monomial → ⊥
target-not-in-boundary-span cs p = false≢true
  (sym (boundary-sum-annihilated cs) ∙ cong evaluate p ∙ target-evaluation)

target-nonzero : target-monomial ≡ P.0r → ⊥
target-nonzero p = false≢true (sym (cong evaluate p) ∙ target-evaluation)

polynomial-characteristic-two : P.1r P.+ P.1r ≡ P.0r
polynomial-characteristic-two =
  base-add (0 V.∷ 0 V.∷ 0 V.∷ 0 V.∷ V.[]) true true
  ∙ base-neutral (0 V.∷ 0 V.∷ 0 V.∷ 0 V.∷ V.[])
