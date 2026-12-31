{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ColumnCoverage where

-- A section on each basis vector gives a constructive image bound.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool→Type×; _and_)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.List using (_∷_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isSurjective)
open import SteenrodChains
open import SteenrodBasisCoverage
open import BinaryChainEvaluation
open import AdamsContraction
open Family
open IsGroupHom

module At {P Q : Profile} {u : ℕ} (X : Family P u) (Y : Family Q u) (r : Rows)
  (d : AbGroupHom (group X) (group Y)) (action : Maps.Realizes X Y r d) where
  abstract
    send : (l : Chain) → True (all (good P u) l) →
      fst d (read X l) ≡ read Y (apply (column r) l)
    send l h = columns d (term X) (term Y) (column r) (good P u)
      (λ t g → action t (valid P u t g)) l h

  module Section (s : Matrix)
    (test : (t : Key) → Basic Q u t →
      True (all (good P u) (s t) and isEmpty (parity (t ∷ apply (column r) (s t))))) where
    private
      module A = G X
      module B = G Y
      abstract
        letter : (t : Key) → Basic Q u t → fst d (read X (s t)) ≡ term Y t
        letter t h = send (s t) (fst p) ∙ sym (B.+IdL _)
          ∙ cong (B._+ read Y applied) (sym (two Y (term Y t))) ∙ sym (B.+Assoc _ _ _)
          ∙ cong (term Y t B.+_) vanish ∙ B.+IdR _
          where
          applied : Chain
          applied = apply (column r) (s t)
          p : True (all (good P u) (s t)) × True (isEmpty (parity (t ∷ applied)))
          p = Bool→Type× (all (good P u) (s t)) (isEmpty (parity (t ∷ applied))) (test t h)
          vanish : term Y t B.+ read Y applied ≡ B.0g
          vanish = Sum.Parity.cancel (group Y) (two Y) (term Y) (t ∷ applied) (snd p)

    abstract
      onto : Generate Y → isSurjective d
      onto generate = generate (isInIm d) (λ _ → T.squash₁)
        T.∣ A.0g , pres1 (snd d) ∣₁
        (λ x y → T.rec2 T.squash₁ (λ { (v , e) (w , f) → T.∣ v A.+ w ,
          pres· (snd d) v w ∙ cong₂ B._+_ e f ∣₁ }))
        (λ t h → T.∣ read X (s t) , letter t h ∣₁)
