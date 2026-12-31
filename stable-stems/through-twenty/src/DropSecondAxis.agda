{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module DropSecondAxis where

-- For a pair (f,g) with a lifting square at p = n+1, the first
-- coordinate descends to another such square after annihilating the
-- second one. It suffices to cover n times the kernel and to have
-- p-saturated image.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (Comm; Inverse; module Torsion)
open import MultipleLift using (Divides)
open import CyclicStabilization using (combine)
open import ThreeByThree using (Reflects)
open import StemThree.TwoPrimaryReadout using (multiply)
open import RelativeMultiple using (Killed)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Algebra.Group.ZAction using (rUnitℤ·)
open IsGroupHom

module Along (n : ℕ) {A B C D : Group₀} (c : Comm C)
    (f : GroupHom A C) (g : GroupHom B C) (h : GroupHom C D)
    (square : Divides (suc n) (combine c f g))
    (zero : (x : fst B) → isInKer h (fst g x))
    (detect : (z : fst C) → isInKer h z → isInIm g (pos n ℤ[ C ]· z))
    (sat : (y : fst D) → isInIm h (pos (suc n) ℤ[ D ]· y) → isInIm h y) where
  private
    module C = GroupStr (snd C)
    module D = GroupStr (snd D)
    p = pos (suc n)
    scale = Torsion.scale C c (suc n)
    left : GroupHom (DirProd A B) A
    left = fst , makeIsGroupHom λ _ _ → refl
    pair = combine c f g
    target = compGroupHom f h

  abstract
    drop : Divides (suc n) target
    drop x y e = T.rec T.squash₁ (λ { (v , t) → correct v t }) (sat y T.∣ fst f x , sym e ∣₁)
      where
      Goal : Type₀
      Goal = T.∥ Σ[ u ∈ fst A ] (p ℤ[ A ]· u ≡ x) × (fst target u ≡ y) ∥₁
      correct : (v : fst C) → fst h v ≡ y → Goal
      correct v t = T.rec T.squash₁ (λ { (b , r) → raise b r }) (detect δ null)
        where
        δ : fst C
        δ = C.inv (fst scale v) C.· fst f x
        null : isInKer h δ
        null = pres· (snd h) _ _ ∙ cong (D._· fst target x)
          (presinv (snd h) _ ∙ cong D.inv
            (homPresℤ· h v p ∙ cong (p ℤ[ D ]·_) t ∙ e)) ∙ D.·InvL _

        raise : (b : fst B) → fst g b ≡ pos n ℤ[ C ]· δ → Goal
        raise b r = T.map (λ { (w , u , q) → fst w ,
          (sym (homPresℤ· left w p) ∙ cong fst u) ,
          (sym (D.·IdR _) ∙ cong (fst target (fst w) D.·_) (sym (zero (snd w)))
            ∙ sym (pres· (snd h) _ _) ∙ cong (fst h) q ∙ pres· (snd h) v δ
            ∙ cong₂ D._·_ t null ∙ D.·IdR _) }) (square (x , b) (v C.· δ) hit)
          where
          hit : fst scale (v C.· δ) ≡ fst pair (x , b)
          hit = pres· (snd scale) v δ ∙ C.·Assoc _ δ _
            ∙ cong₂ C._·_ (C.·Assoc _ _ _ ∙ cong (C._· fst f x) (C.·InvR _) ∙ C.·IdL _) (sym r)

module Test (p : ℕ) {A B C : Group₀} (c : Comm C)
    (f : GroupHom A C) (g : GroupHom B C) (test : Reflects p (combine c f g)) where
  private
    module A = GroupStr (snd A)
    module C = GroupStr (snd C)
    l : GroupHom (DirProd A B) A
    l = fst , makeIsGroupHom λ _ _ → refl
    r : GroupHom (DirProd A B) B
    r = snd , makeIsGroupHom λ _ _ → refl

  abstract
    right : Reflects p g
    right x t k = cong snd (test (A.1g , x) (≡-×
      (homPresℤ· l (A.1g , x) (pos p) ∙ rUnitℤ· A (pos p))
      (homPresℤ· r (A.1g , x) (pos p) ∙ t))
      (cong₂ C._·_ (pres1 (snd f)) k ∙ C.·IdR _))

-- Detect elements in the preceding fibre via the attaching axis.
-- If e·d is prime to p, covering d times the fibre with an axis of
-- exponent p·e suffices for injectivity on p-torsion.
module Fibre (p d e : ℕ) {A B C : Group₀} (r : GroupHom A B) (h : GroupHom B C)
    (g : GroupHom A C) (agrees : (v : fst A) → fst h (fst r v) ≡ fst g v)
    (test : Reflects p g) (period : Killed (p · e) A) (inv : Inverse p (e · d))
    (cover : (z : fst B) → isInIm r (pos d ℤ[ B ]· z)) where
  private module B = GroupStr (snd B)
  abstract
    reflect : Reflects p h
    reflect z t k = T.rec (B.is-set _ _) (λ { (v , q) → close v q }) (cover z)
      where
      close : (v : fst A) → fst r v ≡ pos d ℤ[ B ]· z → z ≡ B.1g
      close v q = sym (snd inv B z t) ∙ cong (pos (fst inv) ℤ[ B ]·_)
        (multiply B z e d ∙ cong (pos e ℤ[ B ]·_) (sym q)
          ∙ sym (homPresℤ· r v (pos e)) ∙ cong (fst r) vanishes ∙ pres1 (snd r))
        ∙ rUnitℤ· B (pos (fst inv))
        where
        vanishes : pos e ℤ[ A ]· v ≡ GroupStr.1g (snd A)
        vanishes = test _ (sym (multiply A v p e) ∙ period v)
          (homPresℤ· g v (pos e) ∙ cong (pos e ℤ[ C ]·_)
            (sym (agrees v) ∙ cong (fst h) q ∙ homPresℤ· h z (pos d)
             ∙ cong (pos d ℤ[ C ]·_) k ∙ rUnitℤ· C (pos d))
            ∙ rUnitℤ· C (pos e))
