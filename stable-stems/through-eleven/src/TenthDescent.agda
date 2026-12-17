{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TenthDescent where

-- At the edge of a James fibre comparison only surjectivity of the
-- bottom inclusion is needed. This saves one degree in the second fibre.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isOfHLevelRetractFromIso)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (toSuspPointed; Susp∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; bot□; botᵣIso)
open import Cubical.Algebra.Group.Morphisms using (isSurjective; isInIm)
open import Cubical.Algebra.Group.MorphismProperties using
  (isPropIsSurjective; compGroupHom; compSurjective)
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
open import StemThree.FiniteFamilyBound using (ImageBound; isPropImageBound; precompose-surjection)
open import StemThree.BoundTransfers using (image-precompose)
import SixFibre
import SixJames
import SixClassification
import SevenFibre
import SevenComparison
open import OctonionicSquare using (module Tenth)

module Edge {X Z : Pointed₀} (h : Ω (Susp∙ (typ X)) →∙ Z)
  (j : X →∙ π'LES.fib h)
  (triangle : (x : typ X) → fst (fst j x) ≡ fst (toSuspPointed X) x)
  (n : ℕ) where
  private
    module F = π'LES h
    module G = π'LES j
    i = suc n
    E = suspMapπ'Hom {A = X} i
    adj = S.setTruncIso (botᵣIso {A = X} (suc i))
    include = G.A→B i
    project = F.fib→A i

    abstract
      square : (x : fst (π'Gr i X)) → fst E x ≡ Iso.fun adj (fst project (fst include x))
      square = S.elim (λ _ → S.isSetPathImplicit) λ u →
        cong S.∣_∣₂ (bot□ {A = X} i u)
        ∙ cong (Iso.fun adj) (cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _)
          (funExt (λ a → sym (triangle (fst u a))))))

  abstract
    factor : isContr (π' (suc n) G.fib) → (z : fst (π'Gr i (Ω (Susp∙ (typ X))))) →
      fst (F.A→B i) z ≡ Cubical.Homotopy.Group.Base.1π' (suc i) →
      isInIm E (Iso.fun adj z)
    factor small z p = T.rec T.squash₁ (λ { (v , q) → T.map
      (λ { (u , r) → u , square u ∙ cong (Iso.fun adj) (cong (fst project) r ∙ q) })
      (G.Ker-B→fib⊂Im-A→B n v (isContr→isProp small _ _)) })
      (F.Ker-A→B⊂Im-fib→A i z p)

    onto : isContr (π' (suc n) G.fib) → isContr (fst (π'Gr i Z)) → isSurjective E
    onto small vanishes x = subst (isInIm E) (Iso.sec adj x)
      (factor small (Iso.inv adj x) (isContr→isProp vanishes _ _))

E₅ = suspMapπ'Hom {A = S₊∙ 5} 14
E₆ = suspMapπ'Hom {A = S₊∙ 6} 15
to-seven = compGroupHom E₅ E₆
to-nine = compGroupHom to-seven Tenth.double

abstract
  onto-five : isSurjective E₅
  onto-five = T.rec (isPropIsSurjective E₅) (λ { (h , p) →
    Edge.onto {X = S₊∙ 5} h (SixFibre.On.j h (fst p)) (λ _ → refl) 13
      (SixFibre.On.fourteen h (fst p) (SixClassification.On.comparison h p))
      (isOfHLevelRetractFromIso 0 (S.setTruncIso (botᵣIso {A = S₊∙ 10} 15))
        (fifth-stem 4)) }) SixJames.extension

  onto-six : isSurjective E₆
  onto-six = T.rec (isPropIsSurjective E₆) (λ { (h , p) →
    Edge.onto {X = S₊∙ 6} h (SevenFibre.On.j h (fst p) (snd p)) (λ _ → refl) 14
      (SevenFibre.On.fifteen h (fst p) (snd p))
      (isOfHLevelRetractFromIso 0 (S.setTruncIso (botᵣIso {A = S₊∙ 12} 16))
        (fourth-stem 7)) }) SevenComparison.extension

  onto-seven : isSurjective to-seven
  onto-seven = compSurjective E₅ E₆ onto-five onto-six

  image : (k : ℕ) → ImageBound k (fst Tenth.double) ≡ ImageBound k (fst to-nine)
  image k = hPropExt (isPropImageBound k _) (isPropImageBound k _)
    (image-precompose (fst Tenth.double) (fst to-seven))
    (precompose-surjection (fst Tenth.double) (fst to-seven) onto-seven)
