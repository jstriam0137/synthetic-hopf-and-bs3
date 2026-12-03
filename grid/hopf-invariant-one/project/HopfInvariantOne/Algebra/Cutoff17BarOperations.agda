{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.Cutoff17BarOperations where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List.Base using ([]; _∷_; _++_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
import HopfInvariantOne.Algebra.PrimaryAdem as Sq

module At {ℓ} (G : AbGroup ℓ) (action : Sq.SquareAction G) where
  End = HomGroup (AbGroup→Group G) G
  op : Word → End .fst
  op [] = idGroupHom
  op (i ∷ w) = compGroupHom (op w) (Sq.SquareAction.Sq action i)
  compose : (a b : Word) → op (a ++ b) ≡ compGroupHom (op b) (op a)
  compose [] b = GroupHom≡ refl
  compose (i ∷ a) b = cong (λ f → compGroupHom f (Sq.SquareAction.Sq action i)) (compose a b) ∙ GroupHom≡ refl
