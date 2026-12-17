{-# OPTIONS --safe --cubical --guardedness #-}
module Cyclic504 where

-- The prime-power coordinates of the eleventh stem.
-- The diagonal element generates their product.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _·_; snotz)
open import Cubical.Data.Nat.Mod using (_mod_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Sigma using (≡-×; _×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; GroupHom; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; idGroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound using (Bound; pair-label; pair-label-injective)
open import StemThree.TwoPrimaryReadout using (multiply)
open import Order504 using (module Check)
open IsGroupHom

P = DirProd (ℤGroup/ 8) (DirProd (ℤGroup/ 9) (ℤGroup/ 7))
x : fst P
x = (1 , tt) , (1 , tt) , (1 , tt)

private
  module A = GroupStr (snd P)
  module C = Check P x
  label : fst P → Fin 504
  label (a , b) = pair-label {8} {63} (a , pair-label {9} {7} b)

  abstract
    injective : (a b : fst P) → label a ≡ label b → a ≡ b
    injective (v , w) (v' , w') t = ≡-× (cong fst u)
      (pair-label-injective {9} {7} {w} {w'} (cong snd u))
      where
      u : Path (Fin 8 × Fin 63) (v , pair-label {9} {7} w) (v' , pair-label {9} {7} w')
      u = pair-label-injective {8} {63}
        {v , pair-label {9} {7} w} {v' , pair-label {9} {7} w'} t

  module Coordinate (k m : ℕ) (eq : m · suc k ≡ 504) (p : GroupHom P (ℤGroup/ suc k)) where
    private
      G = ℤGroup/ suc k
      module B = GroupStr (snd G)
      module D = Chart k G idGroupEquiv

    abstract
      period : fst p (pos 504 ℤ[ P ]· x) ≡ B.1g
      period = homPresℤ· p x (pos 504)
        ∙ cong (λ n → pos n ℤ[ G ]· fst p x) (sym eq)
        ∙ multiply G (fst p x) m (suc k)
        ∙ cong (pos m ℤ[ G ]·_) (D.period (fst p x)) ∙ rUnitℤ· G (pos m)

      detect : (n : ℕ) → fst p x ≡ D.generator → pos n ℤ[ P ]· x ≡ A.1g → n mod suc k ≡ 0
      detect n r s = D.detect n (cong (pos n ℤ[ G ]·_) (sym r)
        ∙ sym (homPresℤ· p x (pos n)) ∙ cong (fst p) s ∙ pres1 (snd p))

  module U = Coordinate 7 63 refl (fst , makeIsGroupHom λ _ _ → refl)
  module V = Coordinate 8 56 refl ((λ y → fst (snd y)) , makeIsGroupHom λ _ _ → refl)
  module W = Coordinate 6 72 refl ((λ y → snd (snd y)) , makeIsGroupHom λ _ _ → refl)

  tests : C.Tests
  C.Tests.period tests = ≡-× U.period (≡-× V.period W.period)
  C.Tests.two tests t = snotz (U.detect 252 refl t)
  C.Tests.three tests t = snotz (V.detect 168 refl t)
  C.Tests.seven tests t = snotz (W.detect 72 refl t)

abstract
  bound : Bound 504 (fst P)
  bound l f = T.∣ (λ i → label (f i)) , (λ i j → injective (f i) (f j)) ∣₁

  chart : GroupEquiv (ℤGroup/ 504) P
  chart = C.Given.chart tests bound

  one : fst (fst chart) (1 , tt) ≡ x
  one = A.·IdR x
