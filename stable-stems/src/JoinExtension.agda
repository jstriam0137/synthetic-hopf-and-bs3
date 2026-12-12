{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JoinExtension where

-- An arbitrary self-map at a spherical fibre extends merely to
-- fibrewise self-maps of a pointed family's suspension.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc)
open import Cubical.Data.Sigma using (Σ-syntax)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereToPropElim)
open import Cubical.HITs.Susp using (Susp; Susp∙; north; south; merid; ·Susp)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base using (π'Gr; ·π'; -Π)
open import Cubical.Homotopy.Group.PinSn using (πₙSⁿ-unpointIso; πₙ'Sⁿ-gen-by-idfun)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)

private
  S : Pointed₀ → Pointed₀
  S X = Susp∙ (typ X)

  invert : (X : Pointed₀) → S X →∙ S X
  fst (invert X) north = north
  fst (invert X) south = north
  fst (invert X) (merid a i) = (merid a ∙ sym (merid (pt X))) (~ i)
  snd (invert X) = refl

  pinch : (X : Pointed₀) → ℤ → S X →∙ S X
  pinch X (pos zero) = (λ _ → north) , refl
  pinch X (pos (suc n)) = ·Susp X (idfun∙ _) (pinch X (pos n))
  pinch X (negsuc zero) = invert X
  pinch X (negsuc (suc n)) = ·Susp X (invert X) (pinch X (negsuc n))

  covers : (X : Pointed₀) → Type₀
  covers X = (g : typ (S X) → typ (S X)) →
    PT.∥ Σ[ m ∈ ℤ ] fst (pinch X m) ≡ g ∥₁

  module At (n : ℕ) where
    X = S₊∙ (suc n)
    G = π'Gr (suc n) (S X)
    u = ST.∣ idfun∙ (S X) ∣₂

    inv : -Π {n = suc (suc n)} (idfun∙ (S X)) ≡ invert X
    fst (inv i) north = north
    fst (inv i) south = north
    fst (inv i) (merid x j) = (merid x ∙ sym (merid (pt X))) (~ j)
    snd (inv i) = refl

    abstract
      realizes : (m : ℤ) → (m ℤ[ G ]· u) ≡ ST.∣ pinch X m ∣₂
      realizes (pos zero) = refl
      realizes (pos (suc k)) = cong (·π' (suc n) u) (realizes (pos k))
      realizes (negsuc zero) = cong ST.∣_∣₂ inv
      realizes (negsuc (suc k)) =
        cong₂ (·π' (suc n)) (cong ST.∣_∣₂ inv) (realizes (negsuc k))

      all : covers X
      all g = let
        e = πₙSⁿ-unpointIso (suc n)
        m , h = πₙ'Sⁿ-gen-by-idfun (suc n) (Iso.inv e ST.∣ g ∣₂)
        in PT.map (λ p → m , p) (Iso.fun ST.PathIdTrunc₀Iso
          (cong (Iso.fun e) (sym (realizes m) ∙ sym h) ∙ Iso.sec e ST.∣ g ∣₂))

abstract
  extend-general : {B : Type₀} (n : ℕ) (A : B → Pointed₀) (o : B)
    (a : typ (A o) ≃ S₊ (suc n)) (g : Susp (typ (A o)) → Susp (typ (A o))) →
    PT.∥ Σ[ G ∈ ((x : B) → Susp (typ (A x)) → Susp (typ (A x))) ] G o ≡ g ∥₁
  extend-general n A o a g = PT.rec PT.squash₁ (λ p →
    PT.map (λ { (m , q) → (λ x → fst (pinch (A x) m)) , q })
      (subst covers (sym (ua∙ {A = A o} {B = S₊∙ (suc n)} a p)) (At.all n) g))
    (sphereToPropElim n {A = λ x → PT.∥ x ≡ ptSn (suc n) ∥₁}
      (λ _ → PT.squash₁) PT.∣ refl ∣₁ (fst a (pt (A o))))

  extend : {B : Type₀} (A : B → Pointed₀) (o : B)
    (a : typ (A o) ≃ S₊ 14) (g : Susp (typ (A o)) → Susp (typ (A o))) →
    PT.∥ Σ[ G ∈ ((x : B) → Susp (typ (A x)) → Susp (typ (A x))) ] G o ≡ g ∥₁
  extend = extend-general 13
