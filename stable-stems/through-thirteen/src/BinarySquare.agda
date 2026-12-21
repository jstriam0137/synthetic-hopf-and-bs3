{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BinarySquare where

-- In a binary target a nonzero square hits every class.
-- The two suspensions below are the cup suspension isomorphisms.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
import Cubical.Data.Empty as Empty
open import Cubical.Data.Nat using (suc; _+_)
open import Cubical.Data.Sum.Base as Sum
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Susp using (Susp∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import HopfInvariantOne.Geometry.CupSuspensionEquivalence using (cup-suspension-red-equivalence)
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (suspension-zero)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom; SqRed⁺-cup-suspension)
import DoubleLoopColumn
open import SquareLifting using (H)

abstract
  hit : {A B : Type₀} (a : A) (b : B) (f : A → B) → f a ≡ b →
    DoubleLoopColumn.Thin b → (c : B) → (x : A) → ¬ (f x ≡ b) →
    T.∥ Σ[ v ∈ A ] f v ≡ c ∥₁
  hit a b f p thin c x live = T.rec T.squash₁ (Sum.rec (λ q → Empty.rec (live q))
    (Sum.rec (λ q → T.∣ a , p ∙ sym q ∣₁) (λ q → T.∣ x , q ∣₁))) (thin (f x) c)

module On (X : Pointed₀) where
  Y = Susp∙ (typ (Susp∙ (typ X)))
  Target = Σ[ u ∈ H 20 X ] ¬ (SqRed⁺ 20 2 u ≡ 0ₕ∙ 22)

  private
    module Suspension (Z : Pointed₀) (n m : Cubical.Data.Nat.ℕ) (u : H n Z) where
      v : H (suc n) (Susp∙ (typ Z))
      v = fst (cup-suspension-red-equivalence {A = Z} n) u
      abstract
        preserve : ¬ (SqRed⁺ n m u ≡ 0ₕ∙ _) → ¬ (SqRed⁺ (suc n) m v ≡ 0ₕ∙ _)
        preserve nz p = nz (sym (retEq e (SqRed⁺ n m u)) ∙ cong (invEq e)
          (sym (SqRed⁺-cup-suspension n m u) ∙ p ∙ sym (suspension-zero Z _)) ∙ retEq e (0ₕ∙ (n + m)))
          where
          e : H (n + m) Z Cubical.Foundations.Equiv.≃ H (suc (n + m)) (Susp∙ (typ Z))
          e = cup-suspension-red-equivalence {A = Z} (n + m)

  abstract
    read : DoubleLoopColumn.Thin (0ₕ∙ 24 {G = ℤ/2} {A = Y}) →
      (b : H 24 Y) → Target → T.∥ Σ[ x ∈ H 22 Y ] SqRed⁺ 22 2 x ≡ b ∥₁
    read thin b (u , nz) = hit (0ₕ∙ 22 {G = ℤ/2} {A = Y}) (0ₕ∙ 24) (SqRed⁺ 22 2)
      (IsGroupHom.pres1 (snd (SqRed⁺Hom {A = Y} 22 2))) thin b D.v live
      where
      module S = Suspension X 20 2 u
      module D = Suspension (Susp∙ (typ X)) 21 2 S.v
      live : ¬ (SqRed⁺ 22 2 D.v ≡ 0ₕ∙ 24)
      live = D.preserve (S.preserve nz)
