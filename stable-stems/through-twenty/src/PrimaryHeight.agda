{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PrimaryHeight where

-- For A → B → D exact, the p-parts of exponents of A and D
-- suffice to bound p-divisibility of p-torsion in B.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _·_)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import RelativeMultiple using (Killed)
open IsGroupHom

Threshold : ℕ → ℕ → Group₀ → Type₀
Threshold p n B = (x : fst B) → Period p B x → (z : fst B) → pos n ℤ[ B ]· z ≡ x →
  x ≡ GroupStr.1g (snd B)

abstract
  powers : (A : Group₀) (x : fst A) (m n : ℕ) →
    pos m ℤ[ A ]· (pos n ℤ[ A ]· x) ≡ pos n ℤ[ A ]· (pos m ℤ[ A ]· x)
  powers A x m n = sym (multiply A x m n)
    ∙ cong (λ j → pos j ℤ[ A ]· x) (Cubical.Data.Nat.·-comm m n) ∙ multiply A x n m

  cancel : {B : Group₀} (p r : ℕ) → Inverse p r → (x : fst B) → Period p B x →
    Period r B x → x ≡ GroupStr.1g (snd B)
  cancel {B} p r h x e t = sym (snd h B x e)
    ∙ cong (pos (fst h) ℤ[ B ]·_) t ∙ rUnitℤ· B (pos (fst h))

module Exact {A B D : Group₀} (i : GroupHom A B) (d : GroupHom B D)
  (exact : (x : fst B) → isInKer d x → isInIm i x)
  (p k m r s : ℕ) (u : Inverse p r) (v : Inverse p s)
  (left : Killed (r · k) A) (right : Killed (s · m) D) where
  private module B = GroupStr (snd B)

  abstract
    bound : Threshold p (k · m) B
    bound x e z t = cancel {B} p s v x e (cancel {B} p r u _
      (powers B x p s ∙ cong (pos s ℤ[ B ]·_) e ∙ rUnitℤ· B (pos s))
      (T.rec (B.is-set _ _) (λ { (a , h) →
        cong (pos r ℤ[ B ]·_) (cong (pos s ℤ[ B ]·_) (sym t ∙ multiply B z k m)
          ∙ powers B (pos m ℤ[ B ]· z) s k
          ∙ cong (pos k ℤ[ B ]·_) (sym (multiply B z s m) ∙ sym h))
        ∙ sym (multiply B (fst i a) r k) ∙ send {n = r · k} i a (left a) })
        (exact _ (homPresℤ· d z (pos (s · m)) ∙ right _))))
