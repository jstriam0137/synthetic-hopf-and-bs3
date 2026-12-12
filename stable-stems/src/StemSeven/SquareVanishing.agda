{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.SquareVanishing where

-- Sq⁸ acting in degree 9 vanishes on the cofiber of any double
-- suspension. Desuspend the square twice and use instability.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (isoToEquiv; invIso)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.HITs.Susp.Base using (suspFun; Susp∙)
open import Cubical.HITs.Pushout.Base using (cofib∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; coHomHom∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting
  using (SqRed⁺; SqRed⁺-natural; SqRed⁺-cup-suspension)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺-above)
open import HopfInvariantOne.Geometry.CupSuspensionEquivalence
  using (cup-suspension-red; cup-suspension-red-equivalence)
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (suspension-zero)
import HopfInvariantOne.Geometry.SuspensionCofiber as SC

Vanish : Pointed₀ → ℕ → ℕ → Type₀
Vanish X n i = (x : coHomRed n ℤ/2 X) → SqRed⁺ n i x ≡ 0ₕ∙ (n + i)

abstract
  above : (X : Pointed₀) (n i : ℕ) → n < i → Vanish X n i
  above X n i p = ST.elim (λ _ → ST.isSetPathImplicit)
    (λ f → cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM (n + i))
      (funExt λ a → Sq⁺-above n i p (fst f a))))

  transport-along : {A B : Pointed₀} (e : A ≃∙ B) (n i : ℕ)
    → Vanish B n i → Vanish A n i
  transport-along {A} {B} e n i van x =
    cong (SqRed⁺ n i) (sym (secEq ex x))
    ∙ sym (SqRed⁺-natural n i (≃∙map e) (invEq ex x))
    ∙ cong (coHomFun∙ (n + i) (≃∙map e)) (van (invEq ex x))
    ∙ IsGroupHom.pres1 (coHomHom∙ {G = ℤ/2} (n + i) (≃∙map e) .snd)
    where
    ex : coHomRed n ℤ/2 B ≃ coHomRed n ℤ/2 A
    ex = isoToEquiv (ST.setTruncIso (invIso (post∘∙equiv e)))

  on-susp : (A : Pointed₀) (n i : ℕ)
    → Vanish A n i → Vanish (Susp∙ (typ A)) (suc n) i
  on-susp A n i van x =
    cong (SqRed⁺ (suc n) i) (sym (secEq ex x))
    ∙ SqRed⁺-cup-suspension n i (invEq ex x)
    ∙ cong (cup-suspension-red {A = A} (n + i)) (van (invEq ex x))
    ∙ suspension-zero A (n + i)
    where
    ex : coHomRed n ℤ/2 A ≃ coHomRed (suc n) ℤ/2 (Susp∙ (typ A))
    ex = cup-suspension-red-equivalence {A = A} n

  suspend : {A B : Type₀} (f : A → B) (n i : ℕ)
    → Vanish (cofib∙ f) n i → Vanish (cofib∙ (suspFun f)) (suc n) i
  suspend f n i van = transport-along (SC.Construction.equivalence f) (suc n) i
    (on-susp (cofib∙ f) n i van)

  twice : {A B : Type₀} (f : A → B)
    → Vanish (cofib∙ (suspFun (suspFun f))) 9 8
  twice f = suspend (suspFun f) 8 8 (suspend f 7 8 (above (cofib∙ f) 7 8 (0 , refl)))
