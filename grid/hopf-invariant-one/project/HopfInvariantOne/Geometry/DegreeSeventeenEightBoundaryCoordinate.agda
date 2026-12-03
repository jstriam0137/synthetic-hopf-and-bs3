{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.DegreeSeventeenEightBoundaryCoordinate where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; suc; _∸_; znots; isSetℕ)
open import Cubical.Data.Fin.Base using (Fin; fzero; fsuc; toℕ-injective)
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)
import HopfInvariantOne.Geometry.FiniteEMHomotopyCoordinates as Coord
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.Degree17ThirdExpression as Rows

private
  d = EM.EMCoordinates.degree Rows.coordinates
  row : Fin 8
  row = fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
  unique : (j : Fin 8) → d j ≡ 74 → row ≡ j
  unique (0 , u) p = Empty.rec (znots (cong (_∸ 60) p))
  unique (1 , u) p = Empty.rec (znots (cong (_∸ 62) p))
  unique (2 , u) p = Empty.rec (znots (cong (_∸ 63) p))
  unique (3 , u) p = Empty.rec (znots (cong (_∸ 66) p))
  unique (4 , u) p = Empty.rec (znots (cong (_∸ 67) p))
  unique (5 , u) p = Empty.rec (znots (cong (_∸ 68) p))
  unique (6 , u) p = toℕ-injective refl
  unique (7 , u) p = Empty.rec (znots (cong (_∸ 74) (sym p)))
  unique (suc (suc (suc (suc (suc (suc (suc (suc n))))))) , ()) p
  indices : isContr (Σ[ j ∈ Fin 8 ] d j ≡ 74)
  indices = (row , refl) , λ { (j , p) → Σ≡Prop (λ i → isSetℕ _ _) (unique j p) }

module At {X : Pointed₀} (obs : EM.Observations X Rows.coordinates) where
  private
    module S = EM.Stage {L = Rows.coordinates} obs using (projection)
    equiv = Coord.RelativeCoordinates.relative-equivalence {L = Rows.coordinates} obs 71
  Middle = πAb 71 (fiber∙ S.projection)
  read : AbGroupHom Middle ℤ/2
  read .fst x = equiv .fst .fst x row refl
  read .snd = makeIsGroupHom λ x y → cong (λ f → f row refl) (IsGroupHom.pres· (equiv .snd) x y)
  faithful : ∀ x y → read .fst x ≡ read .fst y → x ≡ y
  faithful x y eq = isoFunInjective (equivToIso (equiv .fst)) _ _ (funExt λ j → funExt λ p →
    sym (cong (λ z → equiv .fst .fst x (z .fst) (z .snd)) (indices .snd (j , p))) ∙ eq
      ∙ cong (λ z → equiv .fst .fst y (z .fst) (z .snd)) (indices .snd (j , p)))
