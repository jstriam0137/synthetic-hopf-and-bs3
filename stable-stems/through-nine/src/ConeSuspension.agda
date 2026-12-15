{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ConeSuspension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv using (compEquiv; invEq; retEq)
open import Cubical.Foundations.Isomorphism using (isoToEquiv; Iso)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Bool.Base using (Bool; false; true; not)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (cofib∙; cofib; inr; inl; push)
open import Cubical.HITs.Susp using (Susp; Susp∙; north; south; merid; suspFun; invSusp; invSusp²;
  suspFunIdFun; suspFunComp; invSuspIso; congSuspEquiv)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'Iso; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isMono; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting; connecting-natural; connecting∙)
open import HopfInvariantOne.Geometry.CofiberRotation using (module Rotation)
import HopfInvariantOne.Geometry.CofiberEquivalence as Change
open import SyntheticGeometry.BS3.SuspensionInversion using (module Stable)
open import StableStems.Vanishing using (fifth-stem)
open import StemSeven.JamesJoin using (Suspⁿ; up)
import StemSeven.EtaPre as Pre
open import StemSeven.CellCollapse using () renaming (collapse to top-cell)
open import StemSeven.CircleExponents using (Exponent)
import StemSeven.LowExcision as Excision
open import SuspendedClasses using (S; up∙)

-- Compare Σ C(f) with C(Σ f), keeping both the inclusion and collapse.
-- With our convention for the cofiber, each suspension introduces one
-- reflection on the top cell. Triple rotation makes the sign explicit.
private
  reflect : {A B : Type₀} (f : A → B) (x : Susp A) →
    suspFun f (invSusp x) ≡ invSusp (suspFun f x)
  reflect f north = refl
  reflect f south = refl
  reflect f (merid a i) = refl

  module Step {A B : Pointed₀} (f : A →∙ B) where
    module C = PointedArrow f
    module D = PointedArrow C.quotient
    module E = PointedArrow D.quotient
    module F = PointedArrow E.quotient
    module U = Rotation f
    module V = Rotation C.quotient
    module W = Rotation D.quotient

    -- The twice-rotated inclusion represents the reflected suspension of f.
    square : (d : typ D.Cofiber) →
      invSusp (V.to-suspension (fst E.quotient d)) ≡ suspFun (fst f) (U.to-suspension d)
    square d = cong invSusp
      (V.quotient-computation d
        ∙ cong (connecting (fst C.quotient)) (sym (U.from-to d))
        ∙ U.next-connecting-from (U.to-suspension d))
      ∙ invSusp² _

    module M = Change.Construction (fst E.quotient) (suspFun (fst f))
      (fst U.rotation-equivalence) (compEquiv (fst V.rotation-equivalence) (isoToEquiv invSuspIso)) square

    m : typ F.Cofiber → cofib (suspFun (fst f))
    m = fst (fst M.cofiberEquiv)

    abstract
      equiv : Susp∙ (typ C.Cofiber) ≃∙ cofib∙ (suspFun (fst f))
      equiv = compEquiv∙ W.inverse-equivalence M.cofiberEquiv

      bottom : (x : Susp (typ B)) →
        fst (fst equiv) (suspFun (fst C.quotient) x) ≡ inr x
      bottom x = cong (m ∘ W.from-suspension) (sym side)
        ∙ cong m (W.from-to z)
        ∙ cong inc
            (cong invSusp (V.to-from (invSusp x)) ∙ invSusp² x)
        where
        inc : Susp (typ B) → cofib (suspFun (fst f))
        inc = inr
        z : typ F.Cofiber
        z = fst F.quotient (V.from-suspension (invSusp x))

        side : W.to-suspension z ≡ suspFun (fst C.quotient) x
        side = W.quotient-computation (V.from-suspension (invSusp x))
          ∙ V.next-connecting-from (invSusp x)
          ∙ cong invSusp (reflect (fst C.quotient) x)
          ∙ invSusp² _

      top : (x : Susp (typ C.Cofiber)) →
        connecting (suspFun (fst f)) (fst (fst equiv) x) ≡ invSusp (suspFun (connecting (fst f)) x)
      top x = funExt⁻ (connecting-natural (fst E.quotient) (suspFun (fst f))
            U.to-suspension (invSusp ∘ V.to-suspension) square) (W.from-suspension x)
        ∙ cong (suspFun U.to-suspension) (W.next-connecting-from x)
        ∙ reflect U.to-suspension (suspFun (fst D.quotient) x)
        ∙ cong invSusp (sym (funExt⁻ (suspFunComp U.to-suspension (fst D.quotient)) x)
          ∙ cong (λ h → suspFun h x) (funExt U.quotient-computation))

  signed : {A : Type₀} → Bool → Susp A → Susp A
  signed false x = x
  signed true x = invSusp x

  next : {A : Type₀} (s : Bool) (x : Susp (Susp A)) →
    invSusp (suspFun (signed s) x) ≡ signed (not s) x
  next false x = cong invSusp (funExt⁻ suspFunIdFun x)
  next {A} true x = Stable.negative-identity A x

  record Comparison {A B : Type₀} (f : A → B) (Z : Pointed₀)
    (j : B → typ Z) (p : typ Z → Susp A) (s : Bool) : Type₀ where
    field
      equiv : Z ≃∙ cofib∙ f
      bottom : (x : B) → fst (fst equiv) (j x) ≡ inr x
      top : (x : typ Z) → connecting f (fst (fst equiv) x) ≡ signed s (p x)

  module Advance {A B Z : Pointed₀} (f : A →∙ B)
    (j : typ B → typ Z) (p : typ Z → Susp (typ A)) (s : Bool)
    (e : Comparison (fst f) Z j p s) where
    module T = Step f
    module D = Comparison e

    private
      inc : typ B → cofib (fst f)
      inc = inr

      E : Susp∙ (typ Z) ≃∙ Susp∙ (cofib (fst f))
      E = congSuspEquiv (fst D.equiv) , refl

      Result : (Susp (typ A) → Susp (typ B)) → Type₀
      Result h = Comparison h (Susp∙ (typ Z)) (suspFun j) (suspFun p) (not s)

      literal : Result (suspFun (fst f))
      Comparison.equiv literal = compEquiv∙ E T.equiv
      Comparison.bottom literal x = cong (fst (fst T.equiv))
          (sym (funExt⁻ (suspFunComp (fst (fst D.equiv)) j) x)
          ∙ cong (λ h → suspFun h x) (funExt D.bottom)) ∙ T.bottom x
      Comparison.top literal x = T.top (suspFun (fst (fst D.equiv)) x)
        ∙ cong invSusp (sym (funExt⁻ (suspFunComp (connecting (fst f)) (fst (fst D.equiv))) x)
          ∙ cong (λ h → suspFun h x) (funExt D.top)
          ∙ funExt⁻ (suspFunComp (signed s) p) x)
        ∙ next s (suspFun p x)

    abstract
      raise : {h : Susp (typ A) → Susp (typ B)} → suspFun (fst f) ≡ h → Result h
      raise r = subst Result r literal

  odd : ℕ → Bool
  odd zero = false
  odd (suc k) = not (odd k)

module At {n : ℕ} (f : S₊∙ (suc (suc n)) →∙ S₊∙ (suc n)) where
  private
    module C = PointedArrow f

  map : (k : ℕ) → S₊∙ (suc (suc (k + n))) →∙ S₊∙ (suc (k + n))
  map zero = f
  map (suc k) = suspMap (suc (k + n)) (map k)

  source : ℕ → Pointed₀
  source zero = C.Cofiber
  source (suc k) = Susp∙ (typ (source k))

  include : (k : ℕ) → S₊ (suc (k + n)) → typ (source k)
  include zero = inr
  include (suc k) = suspFun (include k)

  collapse : (k : ℕ) → typ (source k) → S₊ (suc (suc (suc (k + n))))
  collapse zero = connecting (fst f)
  collapse (suc k) = suspFun (collapse k)

  private
    compare : (k : ℕ) →
      Comparison (fst (map k)) (source k) (include k) (collapse k) (odd k)
    compare zero .Comparison.equiv = idEquiv∙ _
    compare zero .Comparison.bottom x = refl
    compare zero .Comparison.top x = refl
    compare (suc k) = Advance.raise {Z = source k} (map k) (include k) (collapse k)
      (odd k) (compare k) (cong fst (Pre.With.to-normal (map k)))

  abstract
    equiv : (k : ℕ) → source k ≃∙ cofib∙ (fst (map k))
    equiv k = Comparison.equiv (compare k)

    bottom : (k : ℕ) (x : S₊ (suc (k + n))) → fst (fst (equiv k)) (include k x) ≡ inr x
    bottom k = Comparison.bottom (compare k)

    top : (k : ℕ) (x : typ (source k)) →
      connecting (fst (map k)) (fst (fst (equiv k)) x) ≡ signed (odd k) (collapse k x)
    top k = Comparison.top (compare k)

-- The ninth suspension of the top collapse detects π₂₀. Excision puts
-- its kernel in the image of the fifth stable stem. The sign of the
-- collapse does not affect the test for nullity.
private
  trivial : Exponent 1 (π'Gr 19 (S₊∙ 15))
  trivial x = isContr→isProp (fifth-stem 8) _ _

  module Detect (X : Pointed₀) (p : X →∙ S₊∙ 17) (h : S₊∙ 16 →∙ S₊∙ 15)
    (e : X ≃∙ PointedArrow.Cofiber h)
    (top : (x : typ X) → connecting (fst h) (fst (fst e) x) ≡ invSusp (fst p x)) where
    module C = PointedArrow h
    module L = Excision.On 15 14 (S₊∙ 15) (fst h) (sphereConnected 15)
    module K = L.At 19 1 (10 , refl) trivial
    module G = GroupStr (snd K.G)
    map = π'Iso 19 e

    agree : (x : typ C.Cofiber) → top-cell x ≡ connecting (fst h) x
    agree (inl tt) = refl
    agree (inr _) = refl
    agree (push _ t) = refl

    abstract
      kernel : (u : S₊∙ 20 →∙ X) → p ∘∙ u ≡ const∙ _ _ → ∣ u ∣₂ ≡ 1π' 20
      kernel u null = sym (retEq (fst map) ∣ u ∣₂) ∙ cong (invEq (fst map))
        (sym (G.·IdR ∣ ≃∙map e ∘∙ u ∣₂)
          ∙ K.free (≃∙map e ∘∙ u) south
            (λ x → agree _ ∙ top (fst u x) ∙ cong invSusp (cong (λ f → fst f x) null))
          ∙ sym (IsGroupHom.pres1 (snd map)))
        ∙ retEq (fst map) (1π' 20)

      inject : isInjective (π'∘∙Hom 19 p)
      inject = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _))
        (λ u z → PT.rec (ST.squash₂ _ _) (kernel u) (Iso.fun ST.PathIdTrunc₀Iso z))

abstract
  mono : (η : S₊∙ 7 →∙ S₊∙ 6) → isMono (π'∘∙Hom 19 (up∙ 9 (connecting∙ (fst η))))
  mono η = isInjective→isMono (π'∘∙Hom 19 p)
    (Detect.inject (S 9 (PointedArrow.Cofiber η)) p (C.map 9) (C.equiv 9) (C.top 9))
    where
    module C = At η
    p : S 9 (PointedArrow.Cofiber η) →∙ S₊∙ 17
    p = up∙ 9 (connecting∙ (fst η))
