{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module BinaryJoinedLines where

-- A linear observation removing one possible generator of a plane.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import BinaryFrames using (Two)
open import BinarySubspace using (Subspace; has; prop; base; add)
import BinaryLineKernel as Line
open IsGroupHom

module At (V : AbGroup ℓ-zero) where
  private module A = AbGroupStr (snd V)

  module Join (B C : Subspace V) where
    private
      abstract
        rotate : (a b c d : fst V) → (a A.+ b) A.+ (c A.+ d) ≡ (a A.+ c) A.+ (b A.+ d)
        rotate a b c d = A.+Assoc _ _ _
          ∙ cong (A._+ d) (sym (A.+Assoc _ _ _) ∙ cong (a A.+_) (A.+Comm b c) ∙ A.+Assoc _ _ _)
          ∙ sym (A.+Assoc _ _ _)

    both : Subspace V
    has both x = T.∥ Σ[ b ∈ fst V ] Σ[ c ∈ fst V ] (has B b × has C c × (b A.+ c ≡ x)) ∥₁
    prop both x = T.squash₁
    base both = T.∣ A.0g , A.0g , base B , base C , A.+IdL _ ∣₁
    add both x y = T.rec2 T.squash₁ λ { (a , b , h , i , p) (c , d , j , k , q) →
      T.∣ a A.+ c , b A.+ d , add B a c h j , add C b d i k , rotate a c b d ∙ cong₂ A._+_ p q ∣₁ }

    left : {x : fst V} → has B x → has both x
    left {x} p = T.∣ x , A.0g , p , base C , A.+IdR _ ∣₁

    right : {x : fst V} → has C x → has both x
    right {x} p = T.∣ A.0g , x , base B , p , A.+IdL _ ∣₁

  module Plane (two : Two V) (x y : fst V) where
    module B = Line.At V two x
    module C = Line.At V two y
    module J = Join B.line C.line
    plane = J.both
    first : has plane x
    first = J.left B.on
    last : has plane y
    last = J.right C.on

    abstract
      remove : {Y : AbGroup ℓ-zero} (f : AbGroupHom V Y) → isInKer f x → ¬ isInKer f y →
        (z : fst V) → has plane z → isInKer f z → has B.line z
      remove {Y} f zero nz z p h = T.rec T.squash₁
        (λ { (v , w , t , u , q) → step v w t u q }) p
        where
        module U = AbGroupStr (snd Y)
        step : (v w : fst V) → has B.line v → has C.line w → v A.+ w ≡ z → has B.line z
        step v w t u q = subst (has B.line) (sym (A.+IdR _) ∙ cong (v A.+_) (sym e) ∙ q) t
          where
          off : isInKer f v
          off = T.rec (U.is-set _ _) (λ where
            (inl a) → cong (fst f) a ∙ pres1 (snd f)
            (inr a) → cong (fst f) a ∙ zero) t
          e : w ≡ A.0g
          e = C.detects f nz w u (sym (U.+IdL _) ∙ cong (U._+ fst f w) (sym off)
            ∙ sym (pres· (snd f) v w) ∙ cong (fst f) q ∙ h)

  abstract
    cancel : (two : Two V) (a b : fst V) → a A.+ b ≡ A.0g → a ≡ b
    cancel = BinaryFrames.ZeroSum.cancel V
