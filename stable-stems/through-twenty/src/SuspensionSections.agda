{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SuspensionSections where

-- A section trivializes its two endpoints along every meridian.
-- Consequently the fibre of evaluation on the north pole has
-- the usual loop-space description, even for a dependent family.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; iso)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Sigma using (fiberProjEquiv; Σ-cong-equiv-fst; Σ-cong-equiv-snd)
open import Cubical.HITs.Susp using (Susp; north; south; merid)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; relax→∙Ω-Iso)
open import Cubical.Homotopy.Group.Base using (IsoSphereMapΩ)

module Over (A : Pointed₀) (P : Susp (typ A) → Type₀) (s : (x : Susp (typ A)) → P x) where
  All = (x : Susp (typ A)) → P x
  at : All → P north
  at u = u north
  private
    End : P north → Type
    End a = Σ[ b ∈ P south ] ((x : typ A) → PathP (λ i → P (merid x i)) a b)

    parts : Iso All (Σ (P north) End)
    Iso.fun parts u = u north , u south , λ x i → u (merid x i)
    Iso.inv parts (a , b , h) north = a
    Iso.inv parts (a , b , h) south = b
    Iso.inv parts (a , b , h) (merid x i) = h x i
    Iso.sec parts _ = refl
    Iso.ret parts u = funExt λ { north → refl ; south → refl ; (merid a i) → refl }

    align : End (s north) ≃ (Σ[ b ∈ P south ] (typ A → b ≡ s south))
    align = compEquiv
      (pathToEquiv λ i → Σ[ b ∈ P south ] ((x : typ A) →
        PathP (λ j → P (merid x (i ∨ j))) (s (merid x i)) b))
      (Σ-cong-equiv-snd λ b → isoToEquiv (iso (λ u x → sym (u x))
        (λ u x → sym (u x)) (λ _ → refl) (λ _ → refl)))

  abstract
    fibre : fiber at (s north) ≃ (A →∙ Ω (P north , s north))
    fibre = compEquiv (Σ-cong-equiv-fst {B = λ z → fst z ≡ s north} (isoToEquiv parts))
      (compEquiv (invEquiv (fiberProjEquiv (P north) End (s north)))
        (compEquiv align (compEquiv (isoToEquiv (relax→∙Ω-Iso {A = A} {B = P south , s south}))
          (pathToEquiv λ i → A →∙ Ω (P (merid (pt A) (~ i)) , s (merid (pt A) (~ i)))))))

abstract
  sphere : (n : ℕ) (P : S₊ (2 + n) → Type₀) (s : (x : S₊ (2 + n)) → P x) →
    fiber (λ (u : (x : S₊ (2 + n)) → P x) → u north) (s north)
    ≃ typ ((Ω^ (1 + n)) (Ω (P north , s north)))
  sphere n P s = compEquiv (Over.fibre (S₊∙ (1 + n)) P s)
    (isoToEquiv (IsoSphereMapΩ {A = Ω (P north , s north)} (1 + n)))
