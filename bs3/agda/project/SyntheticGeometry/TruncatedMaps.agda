{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.TruncatedMaps where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat.Base
open import Cubical.Data.Sigma
open import Cubical.Functions.Fibration as Fibration using ()

private
  variable
    ℓ ℓ' ℓ'' : Level

module _ {A : Type ℓ} {B : Type ℓ'} {C : Type ℓ''}
  (f : A → B) (g : B → C) (c : C) where

  private
    rearrange : Iso (Σ[ q ∈ fiber g c ] fiber f (fst q))
      (Σ[ a ∈ A ] Σ[ p ∈ singl (f a) ] g (fst p) ≡ c)
    rearrange .Iso.fun ((b , q) , (a , p)) = a , (b , p) , q
    rearrange .Iso.inv (a , (b , p) , q) = (b , q) , a , p
    rearrange .Iso.sec _ = refl
    rearrange .Iso.ret _ = refl

  composite-fiber : (Σ[ q ∈ fiber g c ] fiber f (fst q)) ≃ fiber (g ∘ f) c
  composite-fiber = compEquiv (isoToEquiv rearrange)
    (Σ-cong-equiv-snd (λ a → Σ-contractFst (isContrSingl (f a))))

truncated-composite : {A : Type ℓ} {B : Type ℓ'} {C : Type ℓ''}
  (n : ℕ) (f : A → B) (g : B → C)
  → isOfHLevelFun n f → isOfHLevelFun n g → isOfHLevelFun n (g ∘ f)
truncated-composite n f g tf tg c =
  isOfHLevelRespectEquiv n (composite-fiber f g c)
    (isOfHLevelΣ n (tg c) (λ q → tf (fst q)))

-- If the composite and the second map have n-truncated fibres, then
-- so does the first.  This is proved from the actual composite fibres.
truncated-left-cancel : {A : Type ℓ} {B : Type ℓ'} {C : Type ℓ''}
  (n : ℕ) (f : A → B) (g : B → C)
  → isOfHLevelFun n g → isOfHLevelFun n (g ∘ f)
  → isOfHLevelFun n f
truncated-left-cancel n f g tg tgf b =
  isOfHLevelRespectEquiv n
    (Fibration.fiberEquiv (λ q → fiber f (fst q)) (b , refl))
    (isOfHLevelΣ n
      (isOfHLevelRespectEquiv n (invEquiv (composite-fiber f g (g b)))
        (tgf (g b)))
      (λ z → isOfHLevelPath n (tg (g b)) _ _))

module _ {B : Type ℓ} (P : B → Type ℓ') (a : B) where

  fiber-inclusion : P a → Σ B P
  fiber-inclusion x = a , x

  inclusion-fiber : (b : B) (y : P b)
    → fiber fiber-inclusion (b , y) ≃ (a ≡ b)
  inclusion-fiber b y = compEquiv
    (Σ-cong-equiv-snd (λ x → invEquiv (ΣPathTransport≃PathΣ (a , x) (b , y))))
    (compEquiv (isoToEquiv swap)
      (Σ-contractSnd (λ p → snd (substEquiv P p) .equiv-proof y)))
    where
    swap : Iso (Σ[ x ∈ P a ] Σ[ p ∈ a ≡ b ] subst P p x ≡ y)
      (Σ[ p ∈ a ≡ b ] fiber (subst P p) y)
    swap .Iso.fun (x , p , q) = p , x , q
    swap .Iso.inv (p , x , q) = x , p , q
    swap .Iso.sec _ = refl
    swap .Iso.ret _ = refl

  inclusion-truncated : (n : ℕ) → isOfHLevel (suc n) B
    → isOfHLevelFun n fiber-inclusion
  inclusion-truncated n truncated (b , y) =
    isOfHLevelRespectEquiv n (invEquiv (inclusion-fiber b y))
      (isOfHLevelPath' n truncated a b)
