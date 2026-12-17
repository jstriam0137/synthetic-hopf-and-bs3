{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MultipleLift where

-- The square given by multiplication along a homomorphism has
-- lifts. This condition composes, even without finite generation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open IsGroupHom

Divides : (m : ℕ) {A B : Group₀} → GroupHom A B → Type₀
Divides m {A} {B} f = (x : fst A) (y : fst B) → pos m ℤ[ B ]· y ≡ fst f x →
  T.∥ Σ[ t ∈ fst A ] (pos m ℤ[ A ]· t ≡ x) × (fst f t ≡ y) ∥₁

module By (m : ℕ) where
  module _ {A B C : Group₀} (f : GroupHom A B) (g : GroupHom B C) where
    compose : Divides m f → Divides m g → Divides m (compGroupHom f g)
    compose p q x z e = T.rec T.squash₁ (λ { (v , t , r) → T.map
      (λ { (w , u , a) → w , u , cong (fst g) a ∙ r }) (p x v t) }) (q (fst f x) z e)

  module _ {A B : Group₀} where
    identify : (f g : GroupHom A B) → ((x : fst A) → fst f x ≡ fst g x) → Divides m f → Divides m g
    identify f g e a x y p = T.map (λ { (z , u , r) → z , u , sym (e z) ∙ r })
      (a x y (p ∙ sym (e x)))

    equivalence : (e : GroupEquiv A B) → Divides m (GroupEquiv→GroupHom e)
    equivalence e x y p = T.∣ invEq (fst e) y ,
      sym (retEq (fst e) _) ∙ cong (invEq (fst e))
        (homPresℤ· (GroupEquiv→GroupHom e) _ (pos m)
          ∙ cong (pos m ℤ[ B ]·_) (secEq (fst e) y) ∙ p) ∙ retEq (fst e) x ,
      secEq (fst e) y ∣₁

  module Exact {D A B E : Group₀} (i : GroupHom D A) (f : GroupHom A B) (d : GroupHom B E)
    (to : (x : fst A) → isInKer f x → isInIm i x)
    (from : (x : fst A) → isInIm i x → isInKer f x)
    (next : (y : fst B) → isInKer d y → isInIm f y)
    (last : (y : fst B) → isInIm f y → isInKer d y)
    (comm : Comm A)
    (div : (x : fst D) → T.∥ Σ[ y ∈ fst D ] pos m ℤ[ D ]· y ≡ x ∥₁)
    (can : (z : fst E) → pos m ℤ[ E ]· z ≡ GroupStr.1g (snd E) → z ≡ GroupStr.1g (snd E))
    where
    private
      module A = GroupStr (snd A)
      module B = GroupStr (snd B)
      scale = Torsion.scale A comm m

    abstract
      square : Divides m f
      square x y p = T.rec T.squash₁ (λ { (v , r) → adjust v r })
        (next y (can (fst d y)
          (sym (homPresℤ· d y (pos m)) ∙ cong (fst d) p ∙ last _ T.∣ x , refl ∣₁)))
        where
        adjust : (v : fst A) → fst f v ≡ y →
          T.∥ Σ[ t ∈ fst A ] (pos m ℤ[ A ]· t ≡ x) × (fst f t ≡ y) ∥₁
        adjust v r = T.rec T.squash₁ (λ { (u , e) → T.map
          (λ { (w , b) → fst i w A.· v ,
            pres· (snd scale) _ _ ∙ cong (A._· fst scale v)
              (sym (homPresℤ· i w (pos m)) ∙ cong (fst i) b ∙ e)
            ∙ sym (A.·Assoc _ _ _) ∙ cong (x A.·_) (A.·InvL _) ∙ A.·IdR _ ,
            pres· (snd f) _ _ ∙ cong₂ B._·_ (from _ T.∣ w , refl ∣₁) r ∙ B.·IdL _ }) (div u) })
          (to (x A.· A.inv (fst scale v)) (pres· (snd f) _ _
            ∙ cong (fst f x B.·_) (presinv (snd f) _ ∙ cong B.inv
              (homPresℤ· f v (pos m) ∙ cong (pos m ℤ[ B ]·_) r ∙ p)) ∙ B.·InvR _))
