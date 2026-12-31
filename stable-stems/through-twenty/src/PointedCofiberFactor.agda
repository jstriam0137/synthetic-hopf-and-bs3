{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module PointedCofiberFactor where

-- A specified nullhomotopy on the bottom gives a specified factor
-- through the connecting map, for any target. The point path of the
-- factor is the point path of the original map.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Susp using (Susp∙; north; south; merid)
import Cubical.HITs.Pushout.Base as P
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting∙)

module At {A B Y : Pointed₀} (d : A →∙ B) (h : PointedArrow.Cofiber d →∙ Y)
  (p : h ∘∙ PointedArrow.quotient d ≡ const∙ _ _) where
  private
    c = connecting∙ (fst d)
    path : (b : typ B) → fst h (P.inr b) ≡ pt Y
    path b i = fst (p i) b

  factor : Susp∙ (typ A) →∙ Y
  fst factor north = fst h (P.inl tt)
  fst factor south = pt Y
  fst factor (merid a i) = (cong (fst h) (P.push a) ∙ path (fst d a)) i
  snd factor = snd h

  abstract
    triangle : h ≡ factor ∘∙ c
    triangle = ΣPathP (funExt edge , lUnit (snd h))
      where
      edge : (x : typ (PointedArrow.Cofiber d)) → fst h x ≡ fst factor (fst c x)
      edge (P.inl tt) = refl
      edge (P.inr b) = path b
      edge (P.push a i) j = compPath-filler (cong (fst h) (P.push a)) (path (fst d a)) j i
