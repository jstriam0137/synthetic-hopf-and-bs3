{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixClassification where

-- The two-letter calculation identifies the pullback of the fundamental
-- class on ΩS¹¹. The next comparison works integrally.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq; isEquiv)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (isPropIsEquiv)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import Cubical.ZCohomology.Base using (coHomK)
open import MuClassification using (Candidate; exists)
open import FiveClassification public using (A₅; P; at-five)
open import SixRestriction using (u; encode)
open import SixColumnsWords using (quadratic)
import SixJames
import SixColumnsTest
import SixColumns
import SixRange
import SixFibre

A₆ = π'Gr 14 (S₊∙ 6)
E₅ = suspMapπ'Hom {A = S₊∙ 5} 13

private
  abstract
    along : {X Y : Type₀} (e : X ≃ Y) (f : X → coHomK 10) (g : Y → coHomK 10) →
      S.∣ f ∘ invEq e ∣₂ ≡ S.∣ g ∣₂ → S.∣ f ∣₂ ≡ S.∣ g ∘ fst e ∣₂
    along e f g p = cong S.∣_∣₂ (funExt λ x → cong f (sym (retEq e x)))
      ∙ cong (S.map (_∘ fst e)) p

module On (h : SixJames.James) (p : SixJames.Agreement h) where
  abstract
    pulls : S.∣ u ∘ fst h ∣₂ ≡ S.∣ quadratic ∘ fst encode ∣₂
    pulls = along encode (u ∘ fst h) quadratic
      (SixColumnsTest.two (u ∘ fst h ∘ invEq encode) quadratic
        (λ x y → snd p x y ∙ sym (SixColumnsWords.two x y)))

    comparison : SixFibre.Comparison h
    comparison A = SixRange.On.embedding (fst h) A
      (SixColumns.On.ten h pulls A) (SixColumns.On.fifteen h pulls A)

    complete : isEquiv (fst E₅)
    complete = SixFibre.On.complete h (fst p) comparison

abstract
  complete : isEquiv (fst E₅)
  complete = T.rec (isPropIsEquiv _) (λ { (h , p) → On.complete h p }) SixJames.extension

suspension : GroupEquiv A₅ A₆
suspension = (fst E₅ , complete) , snd E₅

at-six : Candidate → GroupEquiv P A₆
at-six c = compGroupEquiv (at-five c) suspension

coordinates : (c : Candidate) (x : fst P) →
  fst (fst (at-six c)) x ≡ fst E₅ (fst (fst (at-five c)) x)
coordinates c x = refl

abstract
  fifteen-six : T.∥ GroupEquiv P A₆ ∥₁
  fifteen-six = T.map at-six exists
