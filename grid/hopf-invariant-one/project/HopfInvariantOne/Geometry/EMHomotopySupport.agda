{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.EMHomotopySupport where

-- The actual homotopy group of EM(G,d) is supported only in degree d.
-- Its uniform target is the group of coefficient-valued functions on
-- proofs d = n+2, so the coordinate map retains its exact transport.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
import Cubical.Data.Empty as ⊥
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM; isConnectedEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (subst-EM-0ₖ)
open import HopfInvariantOne.Geometry.HomotopyLES
open import HopfInvariantOne.Geometry.EMHomotopyEvaluation
open import HopfInvariantOne.Serre.HomotopyVanishing

private
  variable
    ℓ : Level

  raise-hlevel : {A : Type ℓ} {n m : ℕ} → n ≤ m → isOfHLevel n A → isOfHLevel m A
  raise-hlevel (k , equal) truncated = subst (λ d → isOfHLevel d _) equal (isOfHLevelPlus k truncated)

  lower-connectivity : {A : Type ℓ} (n m : ℕ) → n ≤ m → isConnected m A → isConnected n A
  lower-connectivity n m (k , equal) connected = isConnectedSubtr n k
    (subst (λ d → isConnected d _) (sym equal) connected)

module Support (G : AbGroup ℓ) where
  open Coefficients G

  degree-map : {d e : ℕ} → d ≡ e → EM∙ G d →∙ EM∙ G e
  degree-map p = subst (EM G) p , subst-EM-0ₖ p

  degree-map-refl : (d : ℕ) → degree-map {d = d} refl ≡ idfun∙ (EM∙ G d)
  degree-map-refl d = →∙Homogeneous≡ (isHomogeneousEM d) (funExt transportRefl)

  coefficient-group : (n d : ℕ) → AbGroup ℓ
  coefficient-group n d = ΠAbGroup (λ (_ : d ≡ 2 + n) → G)

  coordinate : (n d : ℕ) → d ≡ 2 + n → AbGroupHom (πAb n (EM∙ G d)) G
  coordinate n d p = compGroupHom (πAbMap n (degree-map p)) (coefficient-hom n)

  degree-hom : (n d : ℕ) → AbGroupHom (πAb n (EM∙ G d)) (coefficient-group n d)
  degree-hom n d .fst x p = coordinate n d p .fst x
  degree-hom n d .snd = makeIsGroupHom λ x y → funExt λ p →
    IsGroupHom.pres· (coordinate n d p .snd) x y

  off-degree-contractible : (n d : ℕ) → ¬ (d ≡ 2 + n) → isContr (πAb n (EM∙ G d) .fst)
  off-degree-contractible n d unequal with d ≟ (2 + n)
  ... | lt smaller = truncated-homotopy-contractible (EM∙ G d) (2 + n)
    (raise-hlevel (suc-≤-suc smaller) (hLevelEM G d))
  ... | eq equal = ⊥.rec (unequal equal)
  ... | gt larger = connected-homotopy-contractible (EM∙ G d) (2 + n)
    (lower-connectivity (2 + (2 + n)) (suc d) (suc-≤-suc larger) (isConnectedEM d))

  private
    diagonal-constant : (n : ℕ) → G .fst ≃ coefficient-group n (2 + n) .fst
    diagonal-constant n = isoToEquiv (iso (λ a _ → a) (λ f → f refl)
      (λ f → funExt λ p → cong f (isSetℕ (2 + n) (2 + n) refl p)) (λ _ → refl))

    diagonal-equivalence : (n : ℕ) → πAb n (EM∙ G (2 + n)) .fst ≃ coefficient-group n (2 + n) .fst
    diagonal-equivalence n = compEquiv (EM-homotopy-equivalence n .fst) (diagonal-constant n)

    diagonal-computation : (n : ℕ) → degree-hom n (2 + n) .fst ≡ diagonal-equivalence n .fst
    diagonal-computation n = funExt λ x → funExt λ p →
      cong (degree-hom n (2 + n) .fst x) (isSetℕ (2 + n) (2 + n) p refl)
      ∙ cong (coefficient-hom n .fst)
        (cong (λ u → πAbMap n u .fst x) (degree-map-refl (2 + n))
          ∙ cong (λ h → h .fst x) (πAbMap-identity n (EM∙ G (2 + n))))

    diagonal-isEquiv : (n : ℕ) → isEquiv (degree-hom n (2 + n) .fst)
    diagonal-isEquiv n = subst isEquiv (sym (diagonal-computation n)) (diagonal-equivalence n .snd)

    degree-isEquiv-from-decision : (n d : ℕ) → Dec (d ≡ 2 + n) → isEquiv (degree-hom n d .fst)
    degree-isEquiv-from-decision n d (yes equal) =
      subst (λ d → isEquiv (degree-hom n d .fst)) (sym equal) (diagonal-isEquiv n)
    degree-isEquiv-from-decision n d (no unequal) = isoToIsEquiv (iso (degree-hom n d .fst) (λ _ → contraction .fst)
      (λ f → funExt λ p → ⊥.rec (unequal p)) (contraction .snd))
      where
      contraction = off-degree-contractible n d unequal

    degree-isEquiv : (n d : ℕ) → isEquiv (degree-hom n d .fst)
    degree-isEquiv n d = degree-isEquiv-from-decision n d (discreteℕ d (2 + n))

  EM-supported-equivalence : (n d : ℕ) → AbGroupEquiv (πAb n (EM∙ G d)) (coefficient-group n d)
  EM-supported-equivalence n d .fst = degree-hom n d .fst , degree-isEquiv n d
  EM-supported-equivalence n d .snd = degree-hom n d .snd
