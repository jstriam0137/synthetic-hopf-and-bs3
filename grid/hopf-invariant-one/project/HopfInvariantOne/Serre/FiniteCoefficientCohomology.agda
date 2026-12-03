{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.FiniteCoefficientCohomology where

-- Actual coefficient change and finite coefficient decomposition of
-- ordinary EM cohomology.  Both coordinate formulas use the induced
-- coefficient homomorphisms on actual representatives.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupEquiv; idGroupHom; compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (inducedFun-EM; inducedFun-EM-pres+ₖ; inducedFun-EM-comp;
    inducedFun-EM-id; Iso→EMIso; Iso→EMIso∙)
open import Cubical.Cohomology.EilenbergMacLane.Base
  using (coHom; coHomGr; coHomFun)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Trunc
import Cubical.Axiom.Choice as Finite
import HopfInvariantOne.Serre.FiniteCoefficientProducts as Products

module Change {ℓG ℓH ℓB : Level} {G : AbGroup ℓG} {H : AbGroup ℓH}
  (B : Type ℓB) (n : ℕ) (ϕ : AbGroupHom G H) where

  map : coHom n G B → coHom n H B
  map = ST.map (λ f b → inducedFun-EM ϕ n (f b))

  hom : AbGroupHom (coHomGr n G B) (coHomGr n H B)
  hom .fst = map
  hom .snd = makeIsGroupHom (ST.elim2
    (λ _ _ → isSet→isGroupoid ST.isSetSetTrunc _ _)
    (λ f g → cong ST.∣_∣₂ (funExt λ b → inducedFun-EM-pres+ₖ ϕ n (f b) (g b))))

  natural : ∀ {ℓA} {A : Type ℓA} (f : A → B) (x : coHom n G B)
    → coHomFun n f (map x)
      ≡ ST.map (λ g a → inducedFun-EM ϕ n (g a)) (coHomFun n f x)
  natural f = ST.elim (λ _ → isSet→isGroupoid ST.isSetSetTrunc _ _) (λ g → refl)

change-composition : ∀ {ℓG ℓH ℓK ℓB}
  {G : AbGroup ℓG} {H : AbGroup ℓH} {K : AbGroup ℓK}
  (B : Type ℓB) (n : ℕ) (ϕ : AbGroupHom G H) (ψ : AbGroupHom H K)
  (x : coHom n G B)
  → Change.map {G = G} {H = K} B n (compGroupHom ϕ ψ) x
    ≡ Change.map {G = H} {H = K} B n ψ (Change.map {G = G} {H = H} B n ϕ x)
change-composition {G = G} {H = H} {K = K} B n ϕ ψ = ST.elim
  (λ _ → isSet→isGroupoid ST.isSetSetTrunc _ _)
  (λ f → cong ST.∣_∣₂ (funExt λ b → inducedFun-EM-comp ϕ ψ n (f b)))

change-identity : ∀ {ℓG ℓB} (G : AbGroup ℓG) (B : Type ℓB) (n : ℕ)
  (x : coHom n G B) → Change.map B n (idGroupHom {G = AbGroup→Group G}) x ≡ x
change-identity G B n = ST.elim
  (λ _ → isSet→isGroupoid ST.isSetSetTrunc _ _)
  (λ f → cong ST.∣_∣₂ (funExt λ b → inducedFun-EM-id n (f b)))

change-equivalence : ∀ {ℓG ℓH ℓB} {G : AbGroup ℓG} {H : AbGroup ℓH}
  (B : Type ℓB) (n : ℕ) (e : AbGroupEquiv G H)
  → AbGroupEquiv (coHomGr n G B) (coHomGr n H B)
change-equivalence B n e .fst = isoToEquiv
  (ST.setTruncIso (equivToIso (equivΠCod λ (_ : B) → isoToEquiv (Iso→EMIso e n))))
change-equivalence B n e .snd = Change.hom B n (GroupEquiv→GroupHom e) .snd

finite-set-product-equivalence : ∀ {ℓ} (count : ℕ) (A : Fin count → Type ℓ)
  → ST.∥ ((j : Fin count) → A j) ∥₂ ≃ ((j : Fin count) → ST.∥ A j ∥₂)
finite-set-product-equivalence count A = compEquiv Trunc.setTrunc≃Trunc2
  (compEquiv (_ , Finite.FinSatAC 2 count A)
    (equivΠCod λ j → invEquiv Trunc.setTrunc≃Trunc2))

module Construction {ℓG ℓB : Level} (count : ℕ)
  (G : Fin count → AbGroup ℓG) (B : Type ℓB) (n : ℕ) where

  module P = Products.Construction count G

  private
    maps-product-iso : Iso (B → EM P.Product n)
      ((j : Fin count) → B → EM (G j) n)
    maps-product-iso .Iso.fun f j b = P.coordinates n (f b) j
    maps-product-iso .Iso.inv f b = invEq (P.coefficient-product-equivalence n .fst) (λ j → f j b)
    maps-product-iso .Iso.sec f = funExt λ j → funExt λ b →
      cong (λ x → x j) (secEq (P.coefficient-product-equivalence n .fst) (λ j → f j b))
    maps-product-iso .Iso.ret f = funExt λ b →
      retEq (P.coefficient-product-equivalence n .fst) (f b)

  underlying-equivalence : coHom n P.Product B ≃ ((j : Fin count) → coHom n (G j) B)
  underlying-equivalence = compEquiv (isoToEquiv (ST.setTruncIso maps-product-iso))
    (finite-set-product-equivalence count (λ j → B → EM (G j) n))

  cohomology-equivalence : AbGroupEquiv (coHomGr n P.Product B)
    (ΠAbGroup (λ j → coHomGr n (G j) B))
  cohomology-equivalence .fst = underlying-equivalence
  cohomology-equivalence .snd = makeIsGroupHom (ST.elim2
    (λ _ _ → isSet→isGroupoid (isSetΠ λ _ → ST.isSetSetTrunc) _ _)
    (λ f g → funExt λ j → cong ST.∣_∣₂ (funExt λ b →
      inducedFun-EM-pres+ₖ (P.projection j) n (f b) (g b))))

  coordinate-computation : (x : coHom n P.Product B) (j : Fin count)
    → cohomology-equivalence .fst .fst x j ≡ Change.map B n (P.projection j) x
  coordinate-computation = ST.elim
    (λ _ → isSetΠ λ _ → isSet→isGroupoid ST.isSetSetTrunc _ _)
    (λ f j → refl)

module Basis {ℓV ℓB : Level} (V : AbGroup ℓV) (count : ℕ)
  (basis : AbGroupEquiv V (ΠAbGroup {X = Fin count} (λ _ → ℤ/2)))
  (B : Type ℓB) (n : ℕ) where

  module P = Products.Construction count (λ _ → ℤ/2)
  module C = Construction count (λ _ → ℤ/2) B n

  coordinate : (j : Fin count) → AbGroupHom V ℤ/2
  coordinate j = compGroupHom (GroupEquiv→GroupHom basis) (P.projection j)

  coefficient-EM-equivalence : EM∙ V n ≃∙ P.EMProduct n
  coefficient-EM-equivalence = compEquiv∙
    (isoToEquiv (Iso→EMIso basis n) , Iso→EMIso∙ basis n)
    (P.coefficient-product-equivalence n)

  cohomology-equivalence : AbGroupEquiv (coHomGr n V B)
    (ΠAbGroup {X = Fin count} (λ _ → coHomGr n ℤ/2 B))
  cohomology-equivalence = compGroupEquiv (change-equivalence B n basis) C.cohomology-equivalence

  coordinate-computation : (x : coHom n V B) (j : Fin count)
    → cohomology-equivalence .fst .fst x j ≡ Change.map B n (coordinate j) x
  coordinate-computation x j =
    C.coordinate-computation (Change.map {G = V} {H = P.Product} B n (GroupEquiv→GroupHom basis) x) j
    ∙ sym (change-composition {G = V} {H = P.Product} {K = ℤ/2} B n (GroupEquiv→GroupHom basis) (P.projection j) x)
