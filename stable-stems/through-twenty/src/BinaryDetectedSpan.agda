{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BinaryDetectedSpan where

-- To exhaust a subspace along a boundary map it suffices to
-- span its target up to a single direction detected off the image.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import Cubical.HITs.PropositionalTruncation as T
open import BinaryFrames using (Two)
open import BinarySubspace
import ProbeDecoder
open IsGroupHom

module Over {V D : AbGroup ℓ-zero} (δ : AbGroupHom V D)
  (two : Two V) (double : Two D) (P : Subspace V)
  (ker : (x : fst V) → isInKer δ x → has P x)
  (a : fst D) (test : AbGroupHom D Scalars)
  (live : fst test a ≡ true) (lands : (v : fst V) → fst test (fst δ v) ≡ false) where

  private
    module A = AbGroupStr (snd V)
    module B = AbGroupStr (snd D)
    module C = AbGroupStr (snd Scalars)
    line = ProbeDecoder.At.line D double a
    value : fst V → Bool → fst D
    value v i = fst δ v B.+ fst line i
    abstract
      swap : (w x y z : fst D) → (w B.+ x) B.+ (y B.+ z) ≡ (w B.+ y) B.+ (x B.+ z)
      swap w x y z = B.+Assoc _ _ _ ∙ cong (B._+ z) (sym (B.+Assoc _ _ _)
        ∙ cong (w B.+_) (B.+Comm x y) ∙ B.+Assoc _ _ _) ∙ sym (B.+Assoc _ _ _)
      reads : (v : fst V) (i : Bool) → fst test (value v i) ≡ i
      reads v i = pres· (snd test) _ _ ∙ cong₂ C._+_ (lands v) (bit i) ∙ C.+IdL i
        where
        bit : (i : Bool) → fst test (fst line i) ≡ i
        bit false = pres1 (snd test)
        bit true = live

  span : Subspace D
  has span x = T.∥ Σ[ v ∈ fst V ] Σ[ i ∈ Bool ] has P v × (value v i ≡ x) ∥₁
  prop span x = T.squash₁
  base span = T.∣ A.0g , false , base P , B.+IdR _ ∙ pres1 (snd δ) ∣₁
  add span x y = T.map2 λ { (v , i , h , s) (w , j , k , t) →
    v A.+ w , i C.+ j , add P v w h k ,
    cong₂ B._+_ (pres· (snd δ) v w) (pres· (snd line) i j) ∙ swap _ _ _ _ ∙ cong₂ B._+_ s t }

  abstract
    detected : has span a
    detected = T.∣ A.0g , true , base P , cong (B._+ a) (pres1 (snd δ)) ∙ B.+IdL a ∣₁

    include : (x : fst V) (y : fst D) → fst δ x ≡ y → has P x → has span y
    include x y h p = T.∣ x , false , p , B.+IdR _ ∙ h ∣₁

    exhaust : ((y : fst D) → has span y) → (x : fst V) → has P x
    exhaust all x = T.rec (prop P x) (λ { (v , i , h , s) →
      image P δ two ker v x
        (sym (cong (value v) (sym (reads v i) ∙ cong (fst test) s ∙ lands x) ∙ B.+IdR _) ∙ s) h })
      (all (fst δ x))
