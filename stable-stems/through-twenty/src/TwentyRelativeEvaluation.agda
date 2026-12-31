{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyRelativeEvaluation where

-- Evaluate the relative rows on the universal product. Substitution then gives
-- the same formula on each presentation of the third stage.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Nat using (ℕ; _+_; +-zero)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Nat.Order.Inductive using (<→<ᵗ)
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (_+ₕ∙_)
open import Cubical.Algebra.AbGroup.Base using (AbGroupStr)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
open import SteenrodChains using (_#_; shift; count)
open import StableProfiles using (P3)
open import AdamsTerms using (module At)
open import FreeSteenrodLayer using (module Layer)
open import TwentyRelativeDomain
open import TwentyRelativeCertificate using (module Fixed)
import LayerSubstitution
import TwentyRelativeSquare
open ST using (∣_∣₂)

module L = Layer P 42
module J = Layer P3 42

module With (l : Bool) where
  open TwentyRelativeSquare.With l public using (image; ψ; module Change; module AtSpace)
  module S = Fixed l
  module Sub = LayerSubstitution.Along 42 P P3 S.row ψ S.graded

private
  module V = At J.L using (module R)
  abstract
    bare : (i : ℕ) → J.fundamental i ≡ J.term (shift P3 i) (i # [])
    bare i = V.R.faithful _ _ _ (sym (J.C.actual (shift P3 i) (i # []) (+-zero _)))

    two-one : ∣ On.third false J.L J.at ∣₂ ≡ J.term 20 (5 # (2 ∷ 1 ∷ []))
    two-one = V.R.faithful _ _ _ (V.R.word-agrees 60 (2 ∷ 1 ∷ []) (J.fundamental 5)
      ∙ sym (J.C.actual 20 (5 # (2 ∷ 1 ∷ [])) refl))

    first : ∣ On.first false J.L J.at ∣₂ ≡ J.term 18 (5 # (1 ∷ []))
    first = V.R.faithful _ _ _ (V.R.word-agrees 60 (1 ∷ []) (J.fundamental 5)
      ∙ sym (J.C.actual 18 (5 # (1 ∷ [])) refl))

    fourth : ∣ Sq⁺∙ 60 4 ∘∙ J.at (5 , tt) ∣₂ ≡ J.term 21 (5 # (4 ∷ []))
    fourth = V.R.faithful _ _ _ (V.R.word-agrees 60 (4 ∷ []) (J.fundamental 5)
      ∙ sym (J.C.actual 21 (5 # (4 ∷ [])) refl))

  law : (l : Bool) (i : L.Idx) →
    ∣ With.image l i ∣₂ ≡ J.expression (shift P (fst i)) (Fixed.row l (fst i))
  law l (0 , _) = bare 0 ∙ sym (AbGroupStr.+IdR (snd (coHomRedGr _ ℤ/2 J.L)) _)
  law l (1 , _) = bare 1 ∙ sym (AbGroupStr.+IdR (snd (coHomRedGr _ ℤ/2 J.L)) _)
  law l (2 , _) = bare 2 ∙ sym (AbGroupStr.+IdR (snd (coHomRedGr _ ℤ/2 J.L)) _)
  law l (3 , _) = bare 3 ∙ sym (AbGroupStr.+IdR (snd (coHomRedGr _ ℤ/2 J.L)) _)
  law l (4 , _) = bare 4 ∙ sym (AbGroupStr.+IdR (snd (coHomRedGr _ ℤ/2 J.L)) _)
  law l (5 , _) = two-one ∙ sym (AbGroupStr.+IdR (snd (coHomRedGr _ ℤ/2 J.L)) _)
  law false (6 , _) = bare 6 ∙ sym (AbGroupStr.+IdR (snd (coHomRedGr _ ℤ/2 J.L)) _)
  law true (6 , _) = cong₂ _+ₕ∙_ (bare 6) (first ∙ sym (AbGroupStr.+IdR (snd (coHomRedGr _ ℤ/2 J.L)) _))
  law l (7 , _) = bare 7 ∙ sym (AbGroupStr.+IdR (snd (coHomRedGr _ ℤ/2 J.L)) _)
  law l (8 , _) = bare 8 ∙ sym (AbGroupStr.+IdR (snd (coHomRedGr _ ℤ/2 J.L)) _)
  law l (9 , _) = fourth ∙ sym (AbGroupStr.+IdR (snd (coHomRedGr _ ℤ/2 J.L)) _)

module Pull (l : Bool) where
  open With l
  private
    abstract
      rule : (i : ℕ) (a : i < count P) →
        fst (Sub.map (shift P i)) (L.fundamental i) ≡ J.expression (shift P i) (S.row i)
      rule i a = cong (fst (Sub.map (shift P i))) (L.reads j)
        ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} (43 + shift P i)) refl)
        ∙ law l j
        where j : L.Idx
              j = i , <→<ᵗ a

  open Sub.Rule rule public using (realizes)
