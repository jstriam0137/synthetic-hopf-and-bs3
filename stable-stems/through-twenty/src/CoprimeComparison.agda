{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CoprimeComparison where

-- A map whose kernel and cokernel have exponents coprime to p
-- admits all lifts against multiplication by p.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; Inverse; module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import MultipleLift using (Divides)
open IsGroupHom

module Along (p : ℕ) {A B : Group₀} (c : Comm A) (f : GroupHom A B) where
  private
    module A = GroupStr (snd A)
    module B = GroupStr (snd B)
    scale = Torsion.scale A c p

  Kernel : Type₀
  Kernel = (x : fst A) → isInKer f x →
    T.∥ Σ[ v ∈ fst A ] (pos p ℤ[ A ]· v ≡ x) × isInKer f v ∥₁

  Saturated : Type₀
  Saturated = (y : fst B) → isInIm f (pos p ℤ[ B ]· y) → isInIm f y

  abstract
    kernel : (n : ℕ) → Inverse n p →
      ((x : fst A) → isInKer f x → pos n ℤ[ A ]· x ≡ A.1g) → Kernel
    kernel n i kill x e = T.∣ pos (fst i) ℤ[ A ]· x ,
      sym (homPresℤ· (Torsion.scale A c (fst i)) x (pos p))
        ∙ snd i A x (kill x e) ,
      homPresℤ· f x (pos (fst i)) ∙ cong (pos (fst i) ℤ[ B ]·_) e
        ∙ rUnitℤ· B (pos (fst i)) ∣₁

    saturated : (m i j : ℕ) → i · m ≡ suc (j · p) →
      ((y : fst B) → isInIm f (pos m ℤ[ B ]· y)) → Saturated
    saturated m i j t cover y a = T.map2 (λ { (x , e) (u , l) →
      (pos i ℤ[ A ]· u) A.· A.inv (pos j ℤ[ A ]· x) ,
      pres· (snd f) _ _
        ∙ cong₂ B._·_ (homPresℤ· f u (pos i) ∙ cong (pos i ℤ[ B ]·_) l
          ∙ sym (multiply B y i m) ∙ cong (λ z → pos z ℤ[ B ]· y) t
          ∙ cong (y B.·_) (multiply B y j p))
          (presinv (snd f) _ ∙ cong B.inv (homPresℤ· f x (pos j) ∙ cong (pos j ℤ[ B ]·_) e))
        ∙ sym (B.·Assoc _ _ _) ∙ cong (y B.·_) (B.·InvR _) ∙ B.·IdR y }) a (cover y)

    square : Kernel → Saturated → Divides p f
    square divide sat x y e = T.rec T.squash₁ (λ { (v , t) → adjust v t })
      (sat y T.∣ x , sym e ∣₁)
      where
      adjust : (v : fst A) → fst f v ≡ y →
        T.∥ Σ[ t ∈ fst A ] (pos p ℤ[ A ]· t ≡ x) × (fst f t ≡ y) ∥₁
      adjust v h = T.map (λ { (w , r , q) → w A.· v ,
          pres· (snd scale) _ _ ∙ cong (A._· fst scale v) r
            ∙ sym (A.·Assoc _ _ _) ∙ cong (x A.·_) (A.·InvL _) ∙ A.·IdR _ ,
          pres· (snd f) _ _ ∙ cong₂ B._·_ q h ∙ B.·IdL _ })
        (divide (x A.· A.inv (fst scale v)) (pres· (snd f) _ _
          ∙ cong (fst f x B.·_) (presinv (snd f) _ ∙ cong B.inv
            (homPresℤ· f v (pos p) ∙ cong (pos p ℤ[ B ]·_) h ∙ e)) ∙ B.·InvR _))
