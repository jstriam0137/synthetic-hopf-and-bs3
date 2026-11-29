{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.NumericNormalization where

-- Generated, source-bound collapse certificate.  The chosen missing
-- chamber is retained as a whole 2-cell throughout normalization.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed.Base
open import Cubical.Data.Sigma
import Cubical.HITs.S2.Base as Sphere
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp.Base using (S²≃SuspS¹)
open import SyntheticGeometry.Cellular.FreeCells
open import SyntheticGeometry.BS3.Octahedral.NumericFlags

private
  variable
    ℓ : Level

open import SyntheticGeometry.BS3.Octahedral.NumericCells

SphereCode : (Y : Type ℓ) → Type ℓ
SphereCode Y = Σ[ y ∈ Y ] Square (refl {x = y}) refl refl refl

reverse-singleton-contractible : {Y : Type ℓ} (y : Y) → isContr (Σ[ x ∈ Y ] x ≡ y)
reverse-singleton-contractible y .fst = y , refl
reverse-singleton-contractible y .snd (x , p) i = p (~ i) , (λ j → p (~ i ∨ j))

module _ {Y : Type ℓ} (y : Y) where
  normalized-long : isContr (LongPair (refl {x = y}) refl)
  normalized-long .fst = refl , refl
  normalized-long .snd z = isContr→isProp (long-pair-contractible refl refl) (refl , refl) z

  normalized-first : isContr (FirstPair (refl {x = y}) refl)
  normalized-first .fst = refl , refl
  normalized-first .snd z = isContr→isProp (first-pair-contractible refl refl) (refl , refl) z

  normalized-last : isContr (LastPair (refl {x = y}) refl)
  normalized-last .fst = refl , refl
  normalized-last .snd z = isContr→isProp (last-pair-contractible refl refl) (refl , refl) z

canonical : {Y : Type ℓ} → SphereCode Y → Code Y
canonical (y , s) =
  y ,
  (y , refl) ,
  (y , refl) ,
  (y , refl) ,
  (y , refl) ,
  (y , refl) ,
  (y , refl) ,
  (y , refl) ,
  (y , refl) ,
  (y , refl) ,
  (y , refl) ,
  (y , refl) ,
  (y , refl) ,
  (y , refl) ,
  (y , refl) ,
  (y , refl) ,
  (y , refl) ,
  (y , refl) ,
  (y , refl) ,
  (y , refl) ,
  (y , refl) ,
  (y , refl) ,
  (y , refl) ,
  (y , refl) ,
  (y , refl) ,
  (y , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  (refl , refl) ,
  s

abstract
  code-normalization-Iso : (Y : Type ℓ) → Iso (Code Y) (SphereCode Y)
  code-normalization-Iso Y = Σ-cong-iso-snd λ y →
    compIso (Σ-contractFstIso (isContrSingl y)) (
    compIso (Σ-contractFstIso (reverse-singleton-contractible y)) (
    compIso (Σ-contractFstIso (isContrSingl y)) (
    compIso (Σ-contractFstIso (reverse-singleton-contractible y)) (
    compIso (Σ-contractFstIso (isContrSingl y)) (
    compIso (Σ-contractFstIso (reverse-singleton-contractible y)) (
    compIso (Σ-contractFstIso (isContrSingl y)) (
    compIso (Σ-contractFstIso (reverse-singleton-contractible y)) (
    compIso (Σ-contractFstIso (isContrSingl y)) (
    compIso (Σ-contractFstIso (isContrSingl y)) (
    compIso (Σ-contractFstIso (isContrSingl y)) (
    compIso (Σ-contractFstIso (reverse-singleton-contractible y)) (
    compIso (Σ-contractFstIso (isContrSingl y)) (
    compIso (Σ-contractFstIso (isContrSingl y)) (
    compIso (Σ-contractFstIso (isContrSingl y)) (
    compIso (Σ-contractFstIso (isContrSingl y)) (
    compIso (Σ-contractFstIso (isContrSingl y)) (
    compIso (Σ-contractFstIso (isContrSingl y)) (
    compIso (Σ-contractFstIso (isContrSingl y)) (
    compIso (Σ-contractFstIso (isContrSingl y)) (
    compIso (Σ-contractFstIso (isContrSingl y)) (
    compIso (Σ-contractFstIso (isContrSingl y)) (
    compIso (Σ-contractFstIso (isContrSingl y)) (
    compIso (Σ-contractFstIso (isContrSingl y)) (
    compIso (Σ-contractFstIso (isContrSingl y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-first y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-first y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-first y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-first y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-first y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-first y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-first y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    compIso (Σ-contractFstIso (normalized-long y)) (
    compIso (Σ-contractFstIso (normalized-last y)) (
    Σ-contractFstIso (normalized-long y))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

  normalization-inverse-beta : {Y : Type ℓ} (s : SphereCode Y)
    → Iso.inv (code-normalization-Iso Y) s ≡ canonical s
  normalization-inverse-beta (y , s) = refl


