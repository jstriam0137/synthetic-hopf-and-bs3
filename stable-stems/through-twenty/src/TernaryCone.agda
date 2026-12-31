{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TernaryCone where

-- The two-term exactness needed for comparisons of rank-one groups.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import TernaryCohomology
open import Cubical.Foundations.Path using (Square→compPath)
open import Cubical.Foundations.GroupoidLaws using (rUnit; assoc; rCancel)
open import Cubical.Functions.Surjection using (isEmbedding×isSurjection→isEquiv; isSurjection)
open import Cubical.Functions.Embedding using (injEmbedding)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM≃ΩEM+1)
open import Cubical.HITs.Pushout using (inl; inr; push; cofib)
open import HopfInvariantOne.Geometry.CofiberCounit using (cofiber-extension)

module Along {X Y : Type₀} (f : X → Y) (n : ℕ) where
  private
    abstract
      mono : Quiet (cofib f) n → (A : Ab) → Small A → {x y : H Y n A} →
        pull {n = n} {A} f x ≡ pull {n = n} {A} f y → x ≡ y
      mono q A a {x} {y} = S.elim2 {C = λ x y → pull {n = n} {A} f x ≡ pull {n = n} {A} f y → x ≡ y}
        (λ _ _ → isSetΠ λ _ → S.isSetPathImplicit) from x y
        where
        Z : Pointed₀
        Z = EM∙ A n
        from : (u v : Y → typ Z) → S.∣ u ∘ f ∣₂ ≡ S.∣ v ∘ f ∣₂ → S.∣ u ∣₂ ≡ S.∣ v ∣₂
        from u v p = T.rec (S.squash₂ _ _) (test u v) (Iso.fun S.PathIdTrunc₀Iso p)
          where
          over : (Y → Pointed₀) → Type₀
          over P = (g : (b : Y) → typ (P b)) → ((t : X) → g (f t) ≡ pt (P (f t))) →
            T.∥ g ≡ (λ b → pt (P b)) ∥₁
          uniform : over (λ _ → Z)
          uniform g h = T.map (λ w → cong (_∘ inr) w) (Iso.fun S.PathIdTrunc₀Iso
            (isContr→isProp (q A a) S.∣ cofiber-extension f (pt Z) g (λ t → sym (h t)) ∣₂ S.∣ (λ _ → pt Z) ∣₂))
          test : (u v : Y → typ Z) → u ∘ f ≡ v ∘ f → S.∣ u ∣₂ ≡ S.∣ v ∣₂
          test u v e = T.rec (S.squash₂ _ _) (cong S.∣_∣₂)
            (subst over (funExt λ y → isHomogeneousEM {G = A} n (v y)) uniform u (funExt⁻ e))

      close : {Z : Type₀} {z : Z} (u v w : z ≡ z) → Square w refl u v → u ∙ sym v ≡ w
      close u v w p = cong (_∙ sym v) (rUnit u ∙ Square→compPath p) ∙ sym (assoc w v (sym v))
        ∙ cong (w ∙_) (rCancel v) ∙ sym (rUnit w)

  abstract
    onto : Quiet (cofib f) (suc n) → (A : Ab) → Small A → isSurjection (pull {n = n} {A} f)
    onto q A a = S.elim (λ _ → isProp→isSet T.squash₁) go
      where
      go : (g : X → EM A n) → T.∥ fiber (pull {n = n} {A} f) S.∣ g ∣₂ ∥₁
      go g = T.map test (Iso.fun S.PathIdTrunc₀Iso
        (isContr→isProp (q A a) S.∣ w ∣₂ S.∣ (λ _ → z) ∣₂))
        where
        e : EM A n ≃ (pt (EM∙ A (suc n)) ≡ pt (EM∙ A (suc n)))
        e = EM≃ΩEM+1 {G = A} n
        z : EM A (suc n)
        z = pt (EM∙ A (suc n))
        w : cofib f → EM A (suc n)
        w = cofiber-extension f z (λ _ → z) (fst e ∘ g)
        test : w ≡ (λ _ → z) → fiber (pull {n = n} {A} f) S.∣ g ∣₂
        test p = S.∣ (λ y → invEq e (u ∙ sym (v y))) ∣₂ ,
          cong S.∣_∣₂ (funExt λ x → cong (invEq e)
            (close u (v (f x)) (fst e (g x)) (λ i j → p i (push x j))) ∙ retEq e (g x))
          where
          u : z ≡ z
          u i = p i (inl tt)
          v : Y → z ≡ z
          v y i = p i (inr y)

    bij : Quiet (cofib f) n → Quiet (cofib f) (suc n) → Bij f n
    bij p q A a = isEmbedding×isSurjection→isEquiv (injEmbedding S.squash₂ (mono p A a) , onto q A a)

    reduce : Quiet X n → Quiet (cofib f) n → Quiet Y n
    reduce p q A a = S.∣ (λ _ → pt (EM∙ A n)) ∣₂ , λ y → mono q A a (isContr→isProp (p A a) _ _)

  right : Bij f n → Line Y n → Line X n
  read (right b l) A a = compEquiv (read l A a) (pull {n = n} {A} f , b A a)
  law (right b l) {A} {B} a c g x = swap (fst (read l A a) x) ∙ cong (pull {n = n} {B} f) (law l a c g x)
    where
    swap : (y : H Y n A) → post {X} {n} g (pull {n = n} {A} f y) ≡ pull {n = n} {B} f (post {Y} {n} g y)
    swap = S.elim (λ _ → S.isSetPathImplicit) λ _ → refl

  left : Bij f n → Line X n → Line Y n
  read (left b l) A a = compEquiv (read l A a) (invEquiv (pull {n = n} {A} f , b A a))
  law (left b l) {A} {B} a c g x = sym (retEq t _) ∙ cong (invEq t)
    (swap _ ∙ cong (post {X} {n} g) (secEq u _) ∙ law l a c g x)
    where
    t = pull {n = n} {B} f , b B c
    u = pull {n = n} {A} f , b A a
    swap : (y : H Y n A) → pull {n = n} {B} f (post {Y} {n} g y) ≡ post {X} {n} g (pull {n = n} {A} f y)
    swap = S.elim (λ _ → S.isSetPathImplicit) λ _ → refl
