{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.SpanEight where

-- Using conjugation instead of squaring for CP³ removes the spurious
-- factor 7 from the bound. The remaining odd part divides 45.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _·_; ·-comm)
open import Cubical.Data.Int.Base using (ℤ; pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
import StemSeven.TorsionTransfer as TT

Span8 : (S : Group₀) → fst S → Type₀
Span8 S y = (x : fst S) → T.∥ Σ[ k ∈ ℤ ]
  (pos 8 ℤ[ S ]· (pos 8 ℤ[ S ]· (pos 24 ℤ[ S ]· x))) ≡
  (pos 8 ℤ[ S ]· (k ℤ[ S ]· y)) ∥₁

private
  many : (S : Group₀) (x : fst S) (m n r s : ℕ) →
    pos (m · (n · (r · s))) ℤ[ S ]· x ≡
    pos m ℤ[ S ]· (pos n ℤ[ S ]· (pos r ℤ[ S ]· (pos s ℤ[ S ]· x)))
  many S x m n r s = multiply S x m (n · (r · s)) ∙ cong (pos m ℤ[ S ]·_)
    (multiply S x n (r · s) ∙ cong (pos n ℤ[ S ]·_) (multiply S x r s))

  binary : (r : ℕ) → TT.Inverse (suc (2 · r)) 1024
  binary r = TT.compose {m = 16} {n = 64} (TT.sixteen r)
    (TT.compose {m = 8} {n = 8} (TT.eight r) (TT.eight r))

module On (S : Group₀) (comm : TT.Comm S) (y : fst S) (span : Span8 S y)
  (period : pos 240 ℤ[ S ]· y ≡ GroupStr.1g (snd S)) where
  private
    module A = GroupStr (snd S)
    module L = TT.Torsion S comm

  abstract
    kill : (x : fst S) →
      pos 30 ℤ[ S ]· (pos 8 ℤ[ S ]· (pos 8 ℤ[ S ]· (pos 24 ℤ[ S ]· x))) ≡ A.1g
    kill x = T.rec (A.is-set _ _) (λ { (k , eq) → cong (pos 30 ℤ[ S ]·_) eq
      ∙ sym (multiply S (k ℤ[ S ]· y) 30 8) ∙ homPresℤ· (L.scale 240) y k
      ∙ cong (k ℤ[ S ]·_) period ∙ rUnitℤ· S k }) (span x)

    exponent : (x : fst S) → pos 46080 ℤ[ S ]· x ≡ A.1g
    exponent x = many S x 30 8 8 24 ∙ kill x

    odd : (r : ℕ) (x : fst S) → pos (suc (2 · r)) ℤ[ S ]· x ≡ A.1g → pos 45 ℤ[ S ]· x ≡ A.1g
    odd r x p = sym (snd (binary r) S (pos 45 ℤ[ S ]· x)
      (homPresℤ· (L.scale (suc (2 · r))) x (pos 45)
      ∙ cong (pos 45 ℤ[ S ]·_) p ∙ rUnitℤ· S (pos 45)))
      ∙ cong (pos (fst (binary r)) ℤ[ S ]·_) (sym (multiply S x 1024 45) ∙ exponent x)
      ∙ rUnitℤ· S (pos (fst (binary r)))
