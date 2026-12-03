{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17TopCoordinateGenerator where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Fin.Base using (fone; fzero≠fone)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Relation.Nullary using (¬_)
import HopfInvariantOne.Geometry.Degree17TopCoordinate as Top
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Five
import HopfInvariantOne.Geometry.FiniteEMHomotopyCoordinates as EM

module At (r : Five.At.Stage.R.RealizationData 59) where
  private
    module T = Top.At r using (read; Middle)
    e = EM.RelativeCoordinates.relative-equivalence (r .fst) 72
  generator : T.Middle .fst
  generator = invEq (e .fst) (λ _ _ → fone)
  read-one : T.read .fst generator ≡ fone
  read-one = cong (λ values → values Top.top refl) (secEq (e .fst) (λ _ _ → fone))
  nonzero : ¬ (generator ≡ AbGroupStr.0g (T.Middle .snd))
  nonzero p = fzero≠fone (sym (IsGroupHom.pres1 (T.read .snd)) ∙ sym (cong (T.read .fst) p) ∙ read-one)
