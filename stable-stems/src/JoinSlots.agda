{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JoinSlots where

-- Compare the join with only one moving slot to an iterated suspension.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.HITs.Sn using (S₊)
open import Cubical.HITs.Susp using (Susp; congSuspEquiv)
open import Cubical.HITs.Join using (join; joinAssocDirect)
open import SyntheticGeometry.BS3.Polar.JoinMaps using (map-equiv)
open import JoinFourDegree using (U₁; U₂; U₃; chart₂; chart₃)
import StemSeven.JamesJoin as JJ

Q' : ℕ → Type₀ → Type₀
Q' zero X = X
Q' (suc n) X = Q' n (Susp X)

four J₁ J₂ J₃ J₄ : Type₀ → Type₀
four X = join (join (join X X) X) X
J₁ X = join (join (join X U₁) U₁) U₁
J₂ X = join (join (join U₁ X) U₁) U₁
J₃ X = join (join U₂ X) U₁
J₄ X = join U₃ X

private
  infixr 5 _then_
  _then_ : {X Y Z : Type₀} → X ≃ Y → Y ≃ Z → X ≃ Z
  _then_ = compEquiv

  more : {X Y : Type₀} → X ≃ Y → join X U₁ ≃ Q' 4 Y
  more f = map-equiv f (idEquiv _) then JJ.chart 3 _

abstract
  e₁ : (X : Type₀) → J₁ X ≃ Q' 12 X
  e₁ X = more (more (JJ.chart 3 X))

  e₂ : (X : Type₀) → J₂ X ≃ Q' 12 X
  e₂ X = more (more (JJ.left 3 X))

  e₃ : (X : Type₀) → J₃ X ≃ Q' 12 X
  e₃ X = more (map-equiv chart₂ (idEquiv X) then JJ.left 7 X)

  e₄ : (X : Type₀) → J₄ X ≃ Q' 12 X
  e₄ X = map-equiv chart₃ (idEquiv X) then JJ.left 11 X

  src : (X : Type₀) → Q' 6 X ≃ join U₁ (join (S₊ 1) X)
  src X = invEquiv (map-equiv (idEquiv _) (JJ.left 1 X)
    then JJ.left 3 (Q' 2 X))

-- Pull the outermost suspension off either factor using S⁰ as a join factor.
private
  abstract
    onL : (X Y : Type₀) → join (Susp X) Y ≃ Susp (join X Y)
    onL X Y = map-equiv (invEquiv (JJ.left 0 X)) (idEquiv _)
      then joinAssocDirect then JJ.left 0 _

    onR : (X Y : Type₀) → join X (Susp Y) ≃ Susp (join X Y)
    onR X Y = map-equiv (idEquiv _) (invEquiv (JJ.chart 0 Y))
      then invEquiv joinAssocDirect then JJ.chart 0 _

    pull : (m n : ℕ) (X Y : Type₀) →
      join (JJ.Suspⁿ m X) (JJ.Suspⁿ n Y) ≃ JJ.Suspⁿ m (JJ.Suspⁿ n (join X Y))
    pull zero zero X Y = idEquiv _
    pull zero (suc n) X Y = onR X _ then congSuspEquiv (pull zero n X Y)
    pull (suc m) n X Y = onL _ _ then congSuspEquiv (pull m n X Y)

    three : (X : Type₀) → join (join (Q' 2 X) (Q' 2 X)) (Q' 2 X)
      ≃ Q' 6 (join (join X X) X)
    three X = map-equiv (pull 2 2 X X) (idEquiv _) then pull 4 2 (join X X) X

abstract
  e : (X : Type₀) → Q' 8 (four X) ≃ four (Q' 2 X)
  e X = invEquiv (map-equiv (three X) (idEquiv _)
    then pull 6 2 (join (join X X) X) X)
