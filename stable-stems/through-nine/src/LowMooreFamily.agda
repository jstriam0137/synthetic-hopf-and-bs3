{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LowMooreFamily where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import LowMooreAdjoint using (S; s)
import LowMooreAttach as A
import LowMooreBracket as B
import LowMoore

private
  K = LowMoore.Space.M 4 8

module Given
  (η : S₊∙ 4 →∙ S₊∙ 3)
  (two : pos 2 ℤ[ π'Gr 3 (S₊∙ 3) ]· ∣ η ∣₂ ≡ 1π' 4)
  (ν : fst (π'Gr 5 (S₊∙ 3)))
  (X : Type₀) (map : X → S₊∙ 9 →∙ K)
  (kill : (f : S (S (S K)) →∙ S₊∙ 3) (v : S₊∙ 9 →∙ K) → ∣ f ∘∙ s (s (s v)) ∣₂ ≡ 1π' 12)
  where

  record Candidate : Type₀ where
    field
      attaching : A.Extension η ν
      coextension : X
    open A.Extension attaching public
    v = map coextension
    module Cone = B.On K η t v
    field
      choice : Cone.Choice
    open Cone.Choice choice public
    open Cone.Period two (λ f → kill f v) choice public using (twice)

  abstract
    combine : PT.∥ A.Extension η ν ∥₁ → PT.∥ X ∥₁ → PT.∥ Candidate ∥₁
    combine l r = PT.rec PT.squash₁ (λ a → PT.rec PT.squash₁ (λ c →
      let open A.Extension a
          v = map c
      in PT.map (λ b → record { attaching = a ; coextension = c ; choice = b })
        (B.On.construct K η t v left (right v))) r) l
