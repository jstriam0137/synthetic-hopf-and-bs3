{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HigherStems.Toda where

-- A threefold Toda construction with its two actual pointed
-- nullhomotopies retained.  This file does not assert independence of
-- those nullhomotopies, nonvanishing, or an order for the result.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.HITs.Susp using (Susp∙; north; south; merid)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST

module Bracket {A B C D : Pointed₀}
  (f : C →∙ D) (g : B →∙ C) (h : A →∙ B) where

  LeftNull RightNull : Type₀
  LeftNull = f ∘∙ g ≡ const∙ B D
  RightNull = g ∘∙ h ≡ const∙ A C

  Choices : Type₀
  Choices = LeftNull × RightNull

  -- The meridian goes backwards along the first nullhomotopy and
  -- forwards along the second. The last path retains f's point path.
  loop : LeftNull → RightNull → (a : typ A) → pt D ≡ pt D
  loop p q a = sym (λ i → p i .fst (h .fst a))
    ∙ cong (f .fst) (λ i → q i .fst a) ∙ f .snd

  representative : LeftNull → RightNull → Susp∙ (typ A) →∙ D
  representative p q .fst north = pt D
  representative p q .fst south = pt D
  representative p q .fst (merid a i) = loop p q a i
  representative p q .snd = refl

  meridian : (p : LeftNull) (q : RightNull) (a : typ A) →
    cong (representative p q .fst) (merid a) ≡ loop p q a
  meridian p q a = refl

  Classes : Type₀
  Classes = ST.∥ Susp∙ (typ A) →∙ D ∥₂

  value : Choices → Classes
  value (p , q) = ST.∣ representative p q ∣₂

  -- Membership, not a secretly selected value of a multivalued bracket.
  Member : Classes → Type₀
  Member x = PT.∥ Σ[ c ∈ Choices ] value c ≡ x ∥₁

  Candidate : Type₀
  Candidate = Σ[ x ∈ Classes ] Member x

  from-choices : Choices → Candidate
  from-choices c = value c , PT.∣ c , refl ∣₁

  inhabited : PT.∥ LeftNull ∥₁ → PT.∥ RightNull ∥₁ → PT.∥ Candidate ∥₁
  inhabited = PT.map2 (λ p q → from-choices (p , q))

  -- Equalities of homotopy classes only give mere nullhomotopies.
  -- They are eliminated into a proposition, so no choice principle is used.
  from-null-classes :
    ST.∣ f ∘∙ g ∣₂ ≡ ST.∣ const∙ B D ∣₂ →
    ST.∣ g ∘∙ h ∣₂ ≡ ST.∣ const∙ A C ∣₂ →
    PT.∥ Candidate ∥₁
  from-null-classes p q = inhabited
    (Iso.fun ST.PathIdTrunc₀Iso p) (Iso.fun ST.PathIdTrunc₀Iso q)

  -- An indeterminacy calculation can subsequently make the class canonical.
  -- This input is deliberately not inferred from mere inhabitation.
  Independent : Type₀
  Independent = (c d : Choices) → value c ≡ value d

  candidate-is-prop : Independent → isProp Candidate
  candidate-is-prop independent (x , px) (y , py) =
    ΣPathP (PT.rec2 (ST.squash₂ x y)
      (λ { (c , p) (d , q) → sym p ∙ independent c d ∙ q }) px py ,
      isProp→PathP (λ _ → PT.squash₁) _ _)

  canonical : Independent → PT.∥ Candidate ∥₁ → Candidate
  canonical independent = PT.rec (candidate-is-prop independent) (λ x → x)
