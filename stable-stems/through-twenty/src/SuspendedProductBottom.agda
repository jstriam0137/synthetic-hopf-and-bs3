{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SuspendedProductBottom where

-- A suspension acting on a split sphere group preserves the
-- suspended summand. If it kills every outer coordinate, the
-- whole composite therefore lies in the lower summand.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; isInIm; isSurjective)
open import HopfLiftDesuspension using (suspend-composite-at)
import StemSeven.EtaPre as Pre
open ST using (∣_∣₂)
open IsGroupHom

module At (d m n : ℕ) {Y : Pointed₀} (a : Y →∙ S₊∙ (suc (suc d))) where
  X = S₊∙ (suc d)
  E = suspMapπ'Hom {A = X} n
  rise = suspMapπ'Hom {A = S₊∙ (suc m)} n
  U = π'Gr (suc m) Y
  D = π'Gr m X
  G = π'Gr (suc m) (S₊∙ (suc (suc d)))
  post = π'∘∙Hom (suc m) a
  module A = GroupStr (snd G)
  module B = GroupStr (snd (π'Gr (suc n) (S₊∙ (suc (suc d)))))
  Product = (f : S₊∙ (suc (suc m)) →∙ Y) (g : S₊∙ (suc (suc n)) →∙ S₊∙ (suc (suc m))) →
    ∣ f ∘∙ g ∣₂ ≡ 1π' (suc (suc n))
  Split = GroupEquiv (DirProd U D) G
  Formula : Split → Type₀
  Formula e = (u : fst U) (v : fst D) → fst (fst e) (u , v) ≡
    fst post u A.· fst (suspMapπ'Hom {A = X} m) v

  module Given (e : Split) (law : Formula e) (null : Product) where
    module With (g : S₊∙ (suc n) →∙ S₊∙ (suc m)) where
      private
        module R = Pre.With g
        f = R.At.by (S₊∙ (suc (suc d)))
        t = π'∘∙Hom (suc n) a
        abstract
          top : (u : fst U) → fst f (fst post u) ≡ 1π' (suc (suc n))
          top u = sym (R.commute a u) ∙ cong (fst t) (vanish u) ∙ pres1 (snd t)
            where
            vanish : (u : fst U) → fst (R.At.by Y) u ≡ 1π' (suc (suc n))
            vanish = ST.elim (λ _ → ST.isSetPathImplicit) λ v → null v (suspMap n g)

          bottom : (v : fst D) → fst E (ST.map (_∘∙ g) v) ≡ fst f (fst (suspMapπ'Hom {A = X} m) v)
          bottom = ST.elim (λ _ → ST.isSetPathImplicit) λ v → cong ∣_∣₂ (suspend-composite-at m n v g)

      abstract
        image : (x : fst G) → isInIm E (fst f x)
        image x = let u , v = invEq (fst e) x in
          T.∣ ST.map (_∘∙ g) v , bottom v ∙ sym (B.·IdL _)
          ∙ cong (B._· fst f (fst (suspMapπ'Hom {A = X} m) v)) (sym (top u))
          ∙ sym (pres· (snd f) (fst post u) (fst (suspMapπ'Hom {A = X} m) v))
          ∙ cong (fst f) (sym (law u v) ∙ secEq (fst e) x) ∣₁

    abstract
      all : isSurjective rise → (v : S₊∙ (suc (suc m)) →∙ S₊∙ (suc (suc d))) →
        (u : π' (suc (suc n)) (S₊∙ (suc (suc m)))) → isInIm E (fst (π'∘∙Hom (suc n) v) u)
      all onto v u = let h = π'∘∙Hom (suc n) v in T.rec T.squash₁ (λ { (z , p) →
        subst (λ y → isInIm E (fst h y)) p (below z) }) (onto u)
        where
        below : (z : π' (suc n) (S₊∙ (suc m))) → isInIm E (fst (π'∘∙Hom (suc n) v) (fst rise z))
        below = ST.elim (λ _ → isProp→isSet T.squash₁) λ g → With.image g ∣ v ∣₂
