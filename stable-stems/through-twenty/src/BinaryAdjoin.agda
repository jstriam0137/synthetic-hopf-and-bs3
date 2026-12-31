{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BinaryAdjoin where

-- Adjoin a binary column to a subspace, without choosing coordinates
-- for the existing subspace. The resulting membership is propositional.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import Cubical.HITs.PropositionalTruncation as T
open import BinaryFrames using (Two)
open import BinarySubspace
import ProbeDecoder
open IsGroupHom

module Image {U V : AbGroup ℓ-zero} (f : AbGroupHom U V) where
  private module A = AbGroupStr (snd U)
  space : Subspace V
  has space x = isInIm f x
  prop space x = T.squash₁
  base space = T.∣ A.0g , pres1 (snd f) ∣₁
  add space x y = T.map2 λ { (u , a) (v , b) →
    u A.+ v , pres· (snd f) u v ∙ cong₂ (AbGroupStr._+_ (snd V)) a b }

  point : (u : fst U) → has space (fst f u)
  point u = T.∣ u , refl ∣₁

module Over {V : AbGroup ℓ-zero} (two : Two V) (P : Subspace V) (g : fst V) where
  private
    module A = AbGroupStr (snd V)
    module B = AbGroupStr (snd Scalars)
    line = ProbeDecoder.At.line V two g
    abstract
      swap : (w x y z : fst V) → (w A.+ x) A.+ (y A.+ z) ≡ (w A.+ y) A.+ (x A.+ z)
      swap w x y z = A.+Assoc _ _ _ ∙ cong (A._+ z) (sym (A.+Assoc _ _ _)
        ∙ cong (w A.+_) (A.+Comm x y) ∙ A.+Assoc _ _ _) ∙ sym (A.+Assoc _ _ _)

  space : Subspace V
  has space x = T.∥ Σ[ v ∈ fst V ] Σ[ i ∈ Bool ] has P v × (v A.+ fst line i ≡ x) ∥₁
  prop space x = T.squash₁
  base space = T.∣ A.0g , false , base P , A.+IdR _ ∣₁
  add space x y = T.map2 λ { (v , i , h , s) (w , j , k , t) →
    v A.+ w , i B.+ j , add P v w h k ,
    cong ((v A.+ w) A.+_) (pres· (snd line) i j) ∙ swap _ _ _ _ ∙ cong₂ A._+_ s t }

  abstract
    include : (x : fst V) → has P x → has space x
    include x h = T.∣ x , false , h , A.+IdR x ∣₁
    generator : has space g
    generator = T.∣ A.0g , true , base P , A.+IdL _ ∣₁
