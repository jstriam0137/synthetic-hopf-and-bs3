{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module OddDivision where

-- A square for multiplication by three. Hitting every double is
-- enough on the target. On the source only the kernel needs division.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; Inverse; module Torsion)
open import MultipleLift using (Divides)
open IsGroupHom

Indivisible : (m : ℕ) (A : Group₀) → fst A → Type₀
Indivisible m A x = (z : fst A) → ¬ (pos m ℤ[ A ]· z ≡ x)

module _ {A B : Group₀} (f : GroupHom A B) where
  abstract
    preserve : (m : ℕ) → Divides m f → (x : fst A) →
      Indivisible m A x → Indivisible m B (fst f x)
    preserve m s x p y q = T.rec isProp⊥ (λ { (v , t , _) → p v t }) (s x y q)

    nonzero : (m : ℕ) (y : fst B) → Indivisible m B y → ¬ (y ≡ GroupStr.1g (snd B))
    nonzero m y p q = p (GroupStr.1g (snd B)) (rUnitℤ· B (pos m) ∙ sym q)

module At {A B : Group₀} (comm : Comm A) (f : GroupHom A B) where
  private
    module X = GroupStr (snd A)
    module Y = GroupStr (snd B)
    scale = Torsion.scale A comm 3

  Kernel : Type₀
  Kernel = (x : fst A) → isInKer f x →
    T.∥ Σ[ v ∈ fst A ] (pos 3 ℤ[ A ]· v ≡ x) × isInKer f v ∥₁

  abstract
    from-period : (d : ℕ) → Inverse d 3 →
      ((x : fst A) → isInKer f x → pos d ℤ[ A ]· x ≡ X.1g) → Kernel
    from-period d i period x e = T.∣ pos (fst i) ℤ[ A ]· x ,
      sym (homPresℤ· (Torsion.scale A comm (fst i)) x (pos 3))
        ∙ snd i A x (period x e) ,
      homPresℤ· f x (pos (fst i)) ∙ cong (pos (fst i) ℤ[ B ]·_) e
        ∙ rUnitℤ· B (pos (fst i)) ∣₁

    square : Kernel → ((y : fst B) → isInIm f (pos 2 ℤ[ B ]· y)) → Divides 3 f
    square divide twice x y e = T.rec T.squash₁ (λ { (u , q) →
      adjust (x X.· X.inv u) (pres· (snd f) x _ ∙ cong₂ Y._·_ (sym e)
        (presinv (snd f) u ∙ cong Y.inv q) ∙ sym (Y.·Assoc _ _ _)
        ∙ cong (y Y.·_) (Y.·InvR _) ∙ Y.·IdR y) }) (twice y)
      where
      adjust : (v : fst A) → fst f v ≡ y →
        T.∥ Σ[ t ∈ fst A ] (pos 3 ℤ[ A ]· t ≡ x) × (fst f t ≡ y) ∥₁
      adjust v h = T.map (λ { (w , p , q) → w X.· v ,
          pres· (snd scale) _ _ ∙ cong (X._· fst scale v) p
            ∙ sym (X.·Assoc _ _ _) ∙ cong (x X.·_) (X.·InvL _) ∙ X.·IdR _ ,
          pres· (snd f) _ _ ∙ cong₂ Y._·_ q h ∙ Y.·IdL _ })
        (divide (x X.· X.inv (fst scale v)) (pres· (snd f) _ _
          ∙ cong (fst f x Y.·_) (presinv (snd f) _ ∙ cong Y.inv
            (homPresℤ· f v (pos 3) ∙ cong (pos 3 ℤ[ B ]·_) h ∙ e)) ∙ Y.·InvR _))
