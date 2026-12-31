{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PrimarySummand where

-- Inclusion of the second factor has the lifting property for
-- multiplication by p when the first factor has coprime exponent.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; makeIsGroupHom)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·)
open import StemSeven.TorsionTransfer using (Inverse)
open import RelativeMultiple using (Killed)
open import MultipleLift using (Divides; module By)
open import PrimaryHeight using (cancel)

module At (p : ℕ) {A B : Group₀} where
  private
    module A = GroupStr (snd A)
    module V = By p
    X = DirProd A B
    l : GroupHom X A
    l = fst , makeIsGroupHom (λ _ _ → refl)
    r : GroupHom X B
    r = snd , makeIsGroupHom (λ _ _ → refl)
    i : GroupHom B X
    i = (A.1g ,_) , makeIsGroupHom (λ _ _ → ≡-× (sym (A.·IdR _)) refl)

  abstract
    lift : (n : ℕ) → Inverse p n → Killed n A → Divides p i
    lift n inv k b x t = T.∣ snd x , sym (homPresℤ· r x (pos p)) ∙ cong snd t ,
      ≡-× (sym (cancel {A} p n inv (fst x) (sym (homPresℤ· l x (pos p)) ∙ cong fst t)
        (k (fst x)))) refl ∣₁

    along : {G : Group₀} (n : ℕ) → Inverse p n → Killed n A →
      (e : GroupEquiv X G) (f : GroupHom B G) →
      ((x : fst B) → fst (fst e) (A.1g , x) ≡ fst f x) → Divides p f
    along n inv k e f q = V.identify (compGroupHom i (GroupEquiv→GroupHom e)) f q
      (V.compose i (GroupEquiv→GroupHom e) (lift n inv k) (V.equivalence e))
