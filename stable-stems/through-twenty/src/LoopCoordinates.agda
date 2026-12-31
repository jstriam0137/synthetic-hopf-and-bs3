{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module LoopCoordinates where

-- Coordinate projections are jointly faithful on every iterated
-- loop space of a product, including products indexed by an
-- unpointed type. Work through based spherical representatives.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω^→)
open import Cubical.Homotopy.Group.Base using (IsoSphereMapΩ; Ω→SphereMap; Ω^→≈post∘∙)

module At (n : ℕ) {I : Type₀} (A : I → Pointed₀) where
  B : Pointed₀
  B = ((i : I) → typ (A i)) , λ i → pt (A i)
  projection : (i : I) → B →∙ A i
  projection i = (λ x → x i) , refl
  private
    S = S₊∙ (suc n)
    read : (S →∙ B) → (i : I) → S →∙ A i
    read f i = (λ s → fst f s i) , (λ j → snd f j i)
    build : ((i : I) → S →∙ A i) → S →∙ B
    build v = (λ s i → fst (v i) s) , (λ j i → snd (v i) j)
    U = (Ω^ (suc n)) B
    iso = IsoSphereMapΩ {A = B} (suc n)

    abstract
      point : (u : typ U) (i : I) → read (Iso.inv iso u) i ≡
        Ω→SphereMap (suc n) {A = A i} (fst (Ω^→ (suc n) (projection i)) u)
      point u i = ΣPathP (refl , rUnit _) ∙ funExt⁻ (cong fst (Ω^→≈post∘∙ n (projection i))) u

  abstract
    joint : (u v : typ U) →
      ((i : I) → fst (Ω^→ (suc n) (projection i)) u ≡ fst (Ω^→ (suc n) (projection i)) v) → u ≡ v
    joint u v e = sym (Iso.sec iso u) ∙ cong (Iso.fun iso)
      (cong build (funExt λ i → point u i ∙ cong (Ω→SphereMap (suc n) {A = A i}) (e i)
        ∙ sym (point v i))) ∙ Iso.sec iso v
