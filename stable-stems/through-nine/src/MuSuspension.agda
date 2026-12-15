{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MuSuspension where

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
open import LowMooreAdjoint using (S; s)
import LowMoore
import SuspendedClasses

-- Compare Σ C(f) with C(Σ f), keeping both the inclusion and collapse.
-- With our convention for the cofiber, each suspension introduces one
-- reflection on the top cell. Triple rotation makes the sign explicit.
-- Adapt the rotation argument of ConeSuspension to self-maps. The
-- second reflection cancels the first, so the top square has sign +1.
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


module A = LowMoore.Space 4 8
module B = LowMoore.Space 5 8
module M = LowMoore.Space 6 8
X = S (S A.M)
ι : S₊∙ 7 →∙ X
ι = s (s A.bottom)
ρ : X →∙ S₊∙ 8
ρ = s (s A.top)

record Comparison₈ : Type₀ where
  field
    equiv : X ≃∙ M.M
    bottom : (x : S₊ 7) → fst (fst equiv) (fst ι x) ≡ inr x
    top : (x : typ X) → fst M.top (fst (fst equiv) x) ≡ fst ρ x

private
  start : Comparison (fst A.degree) A.M (fst A.bottom) (fst A.top) false
  Comparison.equiv start = idEquiv∙ _
  Comparison.bottom start _ = refl
  Comparison.top start _ = refl

  build : s A.degree ≡ B.degree → s B.degree ≡ M.degree → Comparison₈
  build p q = record { equiv = C.equiv ; bottom = C.bottom ; top = C.top }
    where
    first = Advance.raise {Z = A.M} A.degree (fst A.bottom) (fst A.top) false start (cong fst p)
    second = Advance.raise {Z = S A.M} B.degree (fst (s A.bottom)) (fst (s A.top)) true first (cong fst q)
    module C = Comparison second

abstract
  comparison : PT.∥ Comparison₈ ∥₁
  comparison = PT.map2 build
    (Iso.fun ST.PathIdTrunc₀Iso (A.suspended ∙ sym B.mark))
    (Iso.fun ST.PathIdTrunc₀Iso (B.suspended ∙ sym M.mark))
