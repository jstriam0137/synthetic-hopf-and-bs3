{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TorsionDrop where

-- A bounded multiple carried by a kernel can be removed whenever
-- the kernel is divisible by that multiple.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _·_)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion; Inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import MultipleLift using (Divides)
open import TorsionLifts using (kernel)
open import ThreeByThree using (send; Period)
open IsGroupHom

Bound : ℕ → Group₀ → Type₀
Bound n A = (x : fst A) → Period n A x

module _ {A B : Group₀} (f : GroupHom A B) where
  private module B = GroupStr (snd B)
  abstract
    predicted : (n : ℕ) → Bound n A → (b : fst B) → isInIm f b → Period n B b
    predicted n e b = T.rec (B.is-set _ _) λ { (a , t) → subst (Period n B) t (send {n = n} f a (e a)) }

    raise : (n m : ℕ) → Bound n A →
      ((x : fst B) → isInIm f (pos m ℤ[ B ]· x)) → Bound (n · m) B
    raise n m e h x = multiply B x n m ∙ predicted n e _ (h x)

    remove : (p n m : ℕ) → Inverse p m → Inverse p n → Divides p f → Bound m B → Bound (n · p) A → Bound n A
    remove p n m i j u e b x = T.rec (GroupStr.is-set (snd A) _ _) (λ { (v , t) →
      sym (snd j A y py) ∙ cong (pos (fst j) ℤ[ A ]·_) (cong (pos n ℤ[ A ]·_) (sym t)
        ∙ sym (multiply A v n p) ∙ b v) ∙ rUnitℤ· A (pos (fst j)) })
      (kernel f p u (pos n ℤ[ A ]· x) z)
      where
      y : fst A
      y = pos n ℤ[ A ]· x
      py : Period p A y
      py = sym (multiply A x p n) ∙ cong (λ j → pos j ℤ[ A ]· x) (Cubical.Data.Nat.·-comm p n) ∙ b x
      z : isInKer f y
      z = sym (snd i B (fst f y) (send {n = p} f y py))
        ∙ cong (pos (fst i) ℤ[ B ]·_) (e (fst f y)) ∙ rUnitℤ· B (pos (fst i))

module _ {A B D : Group₀} (f : GroupHom A B) (g : GroupHom B D) where
  abstract
    through : (n : ℕ) → isSurjective (compGroupHom f g) →
      ((x : fst B) → isInKer g x → Period n B x) → Comm B →
      (x : fst B) → T.∥ Σ[ y ∈ fst A ] pos n ℤ[ B ]· fst f y ≡ pos n ℤ[ B ]· x ∥₁
    through n cover test c x = T.map (λ { (y , t) → y , read y t }) (cover (fst g x))
      where
      module B = GroupStr (snd B)
      module D = GroupStr (snd D)
      s : GroupHom B B
      s = Torsion.scale B c n
      read : (y : fst A) → fst g (fst f y) ≡ fst g x → fst s (fst f y) ≡ fst s x
      read y t = GroupTheory.·CancelR B (B.inv (fst s x)) (cong (fst s (fst f y) B.·_)
        (sym (presinv (snd s) x)) ∙ sym (pres· (snd s) (fst f y) (B.inv x))
        ∙ test (fst f y B.· B.inv x)
          (pres· (snd g) (fst f y) (B.inv x) ∙ cong₂ D._·_ t (presinv (snd g) x) ∙ D.·InvR _)
        ∙ sym (B.·InvR _))
