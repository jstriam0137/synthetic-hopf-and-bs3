{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EMTrackPrepend where

-- Precompose a measurement on tracks by an actual path.
-- Its evaluation rule is definitional.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Base
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import EMTrackTest using (module At; module F)
open import AdamsTerms using (H)
import EMTrackMark as Marks

module On (k : ℕ) (X : Pointed₀) (ψ : AbGroupHom (H X (suc k)) Scalars) where
  open Marks.Over k X using (U; join)
  open Marks.Over.AtTest k X ψ using (Mark)
  open At.D.On k X using (Track; before)
  prepend : {a b c : U} → Track b a → Mark b c → Mark a c
  prepend p m = (λ h → fst m (join p h)) ,
    T.map (join (λ x → sym (p x))) (fst (snd m)) ,
    λ h k → snd (snd m) (join p h) (join p k)
      ∙ cong (F._+ fst m (join p k)) (cong (fst ψ) (before p h k))
