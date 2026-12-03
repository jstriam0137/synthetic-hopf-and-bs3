{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17TopCoordinate where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; suc; _∸_; znots; isSetℕ)
open import Cubical.Data.Fin.Base using (Fin; fzero; fsuc; toℕ-injective)
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Five
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.FiniteEMHomotopyCoordinates as Coord
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)

top : Fin 5
top = fsuc (fsuc (fsuc (fsuc fzero)))

private
  d = EM.EMCoordinates.degree (Five.At.L 59)
  unique : (j : Fin 5) → d j ≡ 75 → top ≡ j
  unique (0 , u) p = Empty.rec (znots (cong (_∸ 60) p))
  unique (1 , u) p = Empty.rec (znots (cong (_∸ 61) p))
  unique (2 , u) p = Empty.rec (znots (cong (_∸ 63) p))
  unique (3 , u) p = Empty.rec (znots (cong (_∸ 67) p))
  unique (4 , u) p = toℕ-injective refl
  unique (suc (suc (suc (suc (suc n)))) , ()) p

  indices : isContr (Σ[ j ∈ Fin 5 ] (d j ≡ 75))
  indices = (top , refl) , λ { (j , p) → Σ≡Prop (λ i → isSetℕ _ _) (unique j p) }

module At (r : Five.At.Stage.R.RealizationData 59) where
  private
    module G = Five.At.Stage.R.Chosen 59 r using (module S)
    equiv = Coord.RelativeCoordinates.relative-equivalence (r .fst) 72
  Middle = πAb 72 (fiber∙ G.S.projection)
  read : AbGroupHom Middle ℤ/2
  read .fst x = equiv .fst .fst x top refl
  read .snd = makeIsGroupHom λ x y → cong (λ f → f top refl) (IsGroupHom.pres· (equiv .snd) x y)
  faithful : (x y : Middle .fst) → read .fst x ≡ read .fst y → x ≡ y
  faithful x y eq = isoFunInjective (equivToIso (equiv .fst)) _ _
    (funExt λ j → funExt λ p →
      sym (cong (λ z → equiv .fst .fst x (z .fst) (z .snd)) (indices .snd (j , p)))
      ∙ eq ∙ cong (λ z → equiv .fst .fst y (z .fst) (z .snd)) (indices .snd (j , p)))
