{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreOrientation where

-- The cofiber only depends on the absolute degree. Reverse the source
-- sphere when necessary, as in StemSeven.RimRunCoefficients.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToEquiv)
open import Cubical.Foundations.Equiv using (_≃_; idEquiv)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int using (pos; negsuc; abs→⊎)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; -Π)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; ℤ·-negsuc)
open import HigherStems.ScalarComposition using (degree; pinchMultiple-class)
open import CellObstruction using (Degree)
open IsGroupHom

module At (n k : ℕ) where
  private
    X = S₊∙ (suc n)
    d = degree n (suc k)
    G = π'Gr n X
    module U = GroupStr (snd G)
    v : fst G
    v = ∣ idfun∙ X ∣₂
    r = -Π (idfun∙ X)
    h = π'∘∙Hom n d
    s = π'∘∙Hom n r

    abstract
      twice : ∣ r ∘∙ r ∣₂ ≡ v
      twice = presinv (snd s) v ∙ cong U.inv (cong ∣_∣₂ (∘∙-idˡ r))
        ∙ GroupTheory.invInv G v

      positive : pos (suc k) ℤ[ G ]· v ≡ ∣ d ∣₂
      positive = pinchMultiple-class n (suc k) (idfun∙ X)

      negative : negsuc k ℤ[ G ]· v ≡ ∣ d ∘∙ r ∣₂
      negative = ℤ·-negsuc G k v ∙ cong U.inv (positive ∙ sym (cong ∣_∣₂ (∘∙-idˡ d)))
        ∙ sym (presinv (snd h) v)

      swap : T.∥ P.cofib (fst (d ∘∙ r)) ≃ P.cofib (fst d) ∥₁
      swap = T.map (λ p →
        let q = funExt⁻ (cong fst p)
            e = isoToEquiv (iso (fst r) (fst r) q q)
        in P.pushoutEquiv' (λ _ → tt) (fst (d ∘∙ r)) (λ _ → tt) (fst d) e (idEquiv _) (idEquiv _) refl refl)
        (Iso.fun (ST.PathIdTrunc₀Iso {a = r ∘∙ r} {b = idfun∙ X}) twice)

  abstract
    orient : (u : X →∙ X) → Degree n u (suc k) → T.∥ P.cofib (fst u) ≃ P.cofib (fst d) ∥₁
    orient u (z , p , eq) with abs→⊎ z (suc k) p
    ... | inl t = T.map (λ q → P.pushoutEquiv' (λ _ → tt) (fst u) (λ _ → tt) (fst d)
        (idEquiv _) (idEquiv _) (idEquiv _) refl (cong fst q))
      (Iso.fun (ST.PathIdTrunc₀Iso {a = u} {b = d})
        (eq ∙ cong (_ℤ[ G ]· v) t ∙ positive))
    ... | inr t = T.rec T.squash₁ (λ q → subst (λ f → T.∥ P.cofib (fst f) ≃ P.cofib (fst d) ∥₁)
        (sym q) swap)
      (Iso.fun (ST.PathIdTrunc₀Iso {a = u} {b = d ∘∙ r})
        (eq ∙ cong (_ℤ[ G ]· v) t ∙ negative))
