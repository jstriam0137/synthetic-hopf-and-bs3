{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FifthBinaryImage where

-- The only possible binary direction from S⁴ comes from the
-- isolated order-two summand of π₁₇(S⁷) via the Hopf map.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (suc; snotz)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
open import Cubical.Data.Sigma using (≡-×)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; invGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import ThreeByThree using (send; Period)
open import ThirteenFive using (A)
open import FiveSuspensionReflection using (module Degree)
open Degree 16 using (E₄; E₅)
open import FifthDoubleImage using (Γ; post; drop; double; cancel)
open import ChosenCharts using (C; _⊕_; module All)
import RimSeventeen as R
import FifthBoundaryBinary as F
open IsGroupHom

private
  module X = GroupStr (snd A)
  P = C 8 ⊕ C 2 ⊕ C 3

module At (e : GroupEquiv P R.B) where
  private

    f = compGroupHom (GroupEquiv→GroupHom e) post
    u v w : fst P
    u = (2 , tt) , (0 , tt) , (0 , tt)
    v = (4 , tt) , (0 , tt) , (0 , tt)
    w = (0 , tt) , (1 , tt) , (0 , tt)

  b = fst f w

  private
    Binary : fst A → Type₀
    Binary x = (x ≡ X.1g) ⊎ (x ≡ b)

    abstract
      odd : (i : fst (C 3)) → Period 2 (C 3) i → i ≡ (0 , tt)
      odd (0 , _) p = refl
      odd (1 , _) p = Empty.rec (snotz (cong fst p))
      odd (2 , _) p = Empty.rec (snotz (cong fst p))
      odd (suc (suc (suc n)) , ())

      even : (i : fst (C 8)) → Period 2 (C 8) i → (i ≡ (0 , tt)) ⊎ (i ≡ (4 , tt))
      even (0 , _) p = inl refl
      even (1 , _) p = Empty.rec (snotz (cong fst p))
      even (2 , _) p = Empty.rec (snotz (cong fst p))
      even (3 , _) p = Empty.rec (snotz (cong fst p))
      even (4 , _) p = inr refl
      even (5 , _) p = Empty.rec (snotz (cong fst p))
      even (6 , _) p = Empty.rec (snotz (cong fst p))
      even (7 , _) p = Empty.rec (snotz (cong fst p))
      even (suc (suc (suc (suc (suc (suc (suc (suc n))))))) , ())

      zero : isInKer f v
      zero = cancel (fst f v) (send {n = 2} f v refl)
        (cong (pos 3 ℤ[ A ]·_) (homPresℤ· f u (pos 2)) ∙ double (fst (fst e) u))

      low : (i : fst (C 2)) → Binary (fst f ((0 , tt) , i , (0 , tt)))
      low (0 , _) = inl (pres1 (snd f))
      low (1 , _) = inr refl
      low (suc (suc _) , ())

      high : (i : fst (C 2)) → Binary (fst f ((4 , tt) , i , (0 , tt)))
      high (0 , _) = inl zero
      high (1 , _) = inr (pres· (snd f) v w ∙ cong (X._· b) zero ∙ X.·IdL b)
      high (suc (suc _) , ())

      cases : (x : fst P) → Period 2 P x → Binary (fst f x)
      cases (i , j , k) p = Sum.rec
        (λ a → subst (λ y → Binary (fst f y)) (sym (≡-× a (≡-× refl q))) (low j))
        (λ a → subst (λ y → Binary (fst f y)) (sym (≡-× a (≡-× refl q))) (high j))
        (even i (cong fst p))
        where
        q : k ≡ (0 , tt)
        q = odd k (cong snd (cong snd p))

      top : (x : fst R.B) → Period 2 R.B x → Binary (fst post x)
      top x p = subst (λ y → Binary (fst post y)) (secEq (fst e) x)
        (cases (invEq (fst e) x) (send {n = 2} (GroupEquiv→GroupHom (invGroupEquiv e)) x p))

      split : (x : fst R.B) (y : fst R.D) → Period 2 R.B x → Period 2 R.D y →
        Binary (fst E₄ (fst R.e (x , y)))
      split x y p q = subst Binary (sym (cong (fst E₄) (R.A.formula x y)
        ∙ pres· (snd E₄) (fst R.A.post x) (fst R.E₃ y)
        ∙ cong (fst post x X.·_) (drop y q) ∙ X.·IdR _)) (top x p)

  abstract
    period : Period 2 A b
    period = send {n = 2} f w refl

    image : (z : fst R.G) → Period 2 R.G z → Binary (fst E₄ z)
    image z p = let r = send {n = 2} (GroupEquiv→GroupHom (invGroupEquiv R.A.splitting)) z p
                    m = invEq R.e z
      in subst (λ y → Binary (fst E₄ y)) (secEq R.e z)
        (split (fst m) (snd m) (cong fst r) (cong snd r))

    kernel : (x : fst A) → isInKer E₅ x → T.∥ Binary x ∥₁
    kernel x p = T.map (λ { (v , t , q) → subst Binary q (image v t) }) (F.kernel₂ x p)
