{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BinarySectionPair where

-- A two-dimensional restriction can be split before determining
-- the full kernel of the original map. The two verifications are
-- linear, including when some of the source columns vanish.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (false; true)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import BinarySubspace
open import BinaryFrames using (Two)
import ProbeDecoder
open IsGroupHom

module Along {Y X I : AbGroup ℓ-zero}
    (two : Two Y) (q : AbGroupHom Y X) (p : AbGroupHom X I)
    (a b : fst Y) (u v : AbGroupHom I Scalars)
    (u₁ : fst u (fst p (fst q a)) ≡ true) (u₂ : fst u (fst p (fst q b)) ≡ false)
    (v₁ : fst v (fst p (fst q a)) ≡ false) (v₂ : fst v (fst p (fst q b)) ≡ true) where
  private
    module A = AbGroupStr (snd Y)
    module D = ProbeDecoder.At Y two using (line; scale)
  r = compGroupHom q p
  s = addGroupHom I Y (compGroupHom u (D.line a)) (compGroupHom v (D.line b))
  back = compGroupHom s r
  project = compGroupHom (compGroupHom r s) q

  target : Subspace I
  target = fixedBy back

  source : Subspace Y
  source = equalizer {V = X} project q

  abstract
    first : fst s (fst r a) ≡ a
    first = cong₂ A._+_ (cong (D.scale a) u₁) (cong (D.scale b) v₁) ∙ A.+IdR a
    second : fst s (fst r b) ≡ b
    second = cong₂ A._+_ (cong (D.scale a) u₂) (cong (D.scale b) v₂) ∙ A.+IdL b

    lifts₁ : has target (fst r a)
    lifts₁ = cong (fst r) first
    lifts₂ : has target (fst r b)
    lifts₂ = cong (fst r) second
    fixes₁ : has source a
    fixes₁ = cong (fst q) first
    fixes₂ : has source b
    fixes₂ = cong (fst q) second

    fixes-zero : (x : fst Y) → isInKer q x → has source x
    fixes-zero x h = cong (fst q) (cong (fst s) (cong (fst p) h ∙ pres1 (snd p))
      ∙ pres1 (snd s)) ∙ pres1 (snd q) ∙ sym h

    kernel : ((x : fst Y) → has source x) → (x : fst Y) → isInKer r x → isInKer q x
    kernel l x h = sym (l x) ∙ cong (fst q) (cong (fst s) h ∙ pres1 (snd s)) ∙ pres1 (snd q)
