{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module LoopBoundaryAction where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Algebra.Group.Morphisms
open import HopfInvariantOne.Geometry.FiberSquareNaturality using (boundary; projection)
import LoopFibreClasses as F
open ST using (∣_∣₂)

-- Compute the boundary on a prescribed double suspension. This
-- formula does not require the entire double suspension to be onto.
open import Cubical.Foundations.Equiv using (isEquiv; invEq; secEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Algebra.Group.MorphismProperties using
  (GroupIso→GroupHom; GroupEquiv→GroupHom; compGroupHom; invGroupEquiv)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.HITs.Susp using (Susp∙)
import DoubleUnit
open IsGroupHom

module At {A X : Pointed₀} (r : ℕ) where
  D = S₊∙ (suc r)
  private module U = DoubleUnit.On D using (module At; R; j)
  module Over (h : X →∙ Ω U.R) (i : A →∙ fiber∙ h)
    (c : isConnected 3 (typ (fiber∙ h))) (low : isSurjective (π'∘∙Hom r i))
    (n : ℕ) (upper : isEquiv (fst (π'∘∙Hom n i))) where

    module T₀ = U.At n using (E; a; down; e; h)
    include = π'∘∙Hom n i
    project = π'∘∙Hom n (projection h)
    private
      chart : GroupEquiv (π'Gr n A) (π'Gr n (fiber∙ h))
      chart = (fst include , upper) , snd include
      back = GroupEquiv→GroupHom (invGroupEquiv chart)
      d = boundary h
      B = π'∘∙Hom n d

    edge : GroupHom (π'Gr (suc (suc n)) U.R) (π'Gr n A)
    edge = compGroupHom (GroupIso→GroupHom T₀.e) (compGroupHom B back)

    abstract
      kernel : (x : π' (suc n) A) → isInKer project (fst include x) → isInIm edge x
      kernel = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁)) λ x z →
        T.map (λ { (v , t) → fst T₀.h ∣ v ∣₂ , cong (fst back)
          (cong (fst B) (Iso.sec (fst T₀.e) ∣ v ∣₂) ∙ t) ∙ retEq (fst chart) ∣ x ∣₂ })
          (F.factors h c (i ∘∙ x) z)

      killed : (x : π' (suc (suc (suc n))) U.R) →
        isInKer project (fst include (fst edge x))
      killed x = cong (fst project) (secEq (fst chart) (fst B (Iso.fun (fst T₀.e) x)))
        ∙ zero (Iso.fun (fst T₀.e) x)
        where
        zero : (y : π' (suc n) (Ω (Ω U.R))) → isInKer project (fst B y)
        zero = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
          cong ∣_∣₂ (constantPointed≡ (projection h ∘∙ (d ∘∙ g)) refl)

      vanishes : (y : π' (suc n) D) →
        ((v : D →∙ A) → isInKer (π'∘∙Hom n v) y) → isInKer edge (fst T₀.E y)
      vanishes y all = T.rec (ST.squash₂ _ _) (λ { (v , t) → use v t }) (low ∣ d ∘∙ U.j ∣₂)
        where
        use : (v : π' (suc r) A) → fst (π'∘∙Hom r i) v ≡ ∣ d ∘∙ U.j ∣₂ →
          isInKer edge (fst T₀.E y)
        use = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _)) λ v q →
          cong (fst back) (cong (fst B) (T₀.down y) ∙ factor v q y)
          ∙ retEq (fst chart) _ ∙ all v
          where
          factor : (v : D →∙ A) → ∣ i ∘∙ v ∣₂ ≡ ∣ d ∘∙ U.j ∣₂ →
            (z : π' (suc n) D) → fst B (fst T₀.a z) ≡ fst include (fst (π'∘∙Hom n v) z)
          factor v q = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
            cong ∣_∣₂ (sym (∘∙-assoc d U.j g)) ∙ cong (ST.map (_∘∙ g)) (sym q)
            ∙ cong ∣_∣₂ (∘∙-assoc i v g)
