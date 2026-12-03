{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17TerminalCoordinate where

-- The sole observation has degree 74, so the actual relative π₇₃
-- admits exactly one mod-two coefficient.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Data.Nat using (isSetℕ)
open import Cubical.Data.Fin.Base using (Fin; fzero)
open import Cubical.Data.Fin.Properties using (isPropFin1)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.FiniteEMHomotopyCoordinates as Coord
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)

coordinates : EM.EMCoordinates
coordinates .EM.EMCoordinates.count = 1
coordinates .EM.EMCoordinates.degree _ = 74

private
  indices : isContr (Σ[ j ∈ Fin 1 ] (EM.EMCoordinates.degree coordinates j ≡ 74))
  indices = (fzero , refl) , λ { (j , p) → Σ≡Prop (λ i → isSetℕ _ _) (isPropFin1 fzero j) }

module At {X : Pointed₀} (obs : EM.Observations X coordinates) where
  private
    module S = EM.Stage obs using (projection)
    equiv = Coord.RelativeCoordinates.relative-equivalence obs 71
  Middle = πAb 71 (fiber∙ S.projection)
  read : AbGroupHom Middle ℤ/2
  read .fst x = equiv .fst .fst x fzero refl
  read .snd = makeIsGroupHom λ x y → cong (λ f → f fzero refl) (IsGroupHom.pres· (equiv .snd) x y)
  faithful : (x y : Middle .fst) → read .fst x ≡ read .fst y → x ≡ y
  faithful x y eq = isoFunInjective (equivToIso (equiv .fst)) _ _
    (funExt λ j → funExt λ p →
      sym (cong (λ z → equiv .fst .fst x (z .fst) (z .snd)) (indices .snd (j , p)))
      ∙ eq ∙ cong (λ z → equiv .fst .fst y (z .fst) (z .snd)) (indices .snd (j , p)))
