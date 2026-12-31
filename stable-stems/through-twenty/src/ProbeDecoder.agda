{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module ProbeDecoder where

-- A short dual family reconstructs all elements of the domain if
-- it reconstructs a generating set. The readers may factor through
-- several different test spaces.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; trivGroupHom; makeIsGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import BinarySubspace
open import BinaryFrames using (Two)
open IsGroupHom

module At (V : AbGroup ℓ-zero) (two : Two V) where
  module A = AbGroupStr (snd V)
  Test = AbGroupHom V Scalars
  Entry = fst V × Test

  scale : fst V → Bool → fst V
  scale x false = A.0g
  scale x true = x
  line : fst V → AbGroupHom Scalars V
  line x = scale x , makeIsGroupHom p
    where
    p : (a b : Bool) → scale x (AbGroupStr._+_ (snd Scalars) a b) ≡ scale x a A.+ scale x b
    p false false = sym (A.+IdL _)
    p false true = sym (A.+IdL x)
    p true false = sym (A.+IdR x)
    p true true = sym (two x)

  decode : List Entry → AbGroupHom V V
  decode [] = trivGroupHom
  decode ((x , c) ∷ xs) = addGroupHom V V (compGroupHom c (line x)) (decode xs)

  correct : List Entry → Subspace V
  has (correct s) x = fst (decode s) x ≡ x
  prop (correct s) x = A.is-set _ _
  base (correct s) = pres1 (snd (decode s))
  add (correct s) x y p q = pres· (snd (decode s)) x y ∙ cong₂ A._+_ p q

  abstract
    skip : {s : List Entry} {x y : fst V} {e : Entry} →
      fst (snd e) x ≡ false → fst (decode s) x ≡ y → fst (decode (e ∷ s)) x ≡ y
    skip {s} {x} {y} {e} p q = cong₂ A._+_ (cong (scale (fst e)) p) q ∙ A.+IdL y

    hit : {s : List Entry} {x : fst V} {c : Test} →
      fst c x ≡ true → fst (decode s) x ≡ A.0g → fst (decode ((x , c) ∷ s)) x ≡ x
    hit {s} {x} p q = cong₂ A._+_ (cong (scale x) p) q ∙ A.+IdR x
