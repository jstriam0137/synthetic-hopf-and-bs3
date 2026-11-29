{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.CayleyPlane where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Pointed.Base
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Pushout.Base
open import Cubical.HITs.Susp.Base
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)

private
  variable
    ℓA ℓB : Level

-- The direct cofiber-of-inclusion argument follows the pinned Cubical
-- Papers.CellularMethods Lemma-2-[1], generalized to separate universes.
-- We expose both maps and the full push coherence here so the chosen
-- outer apex can be calibrated to the north pole.
module Quotient {A : Type ℓA} {B : Type ℓB} (f : A → B) where
  fold : cofib f → Susp A
  fold (inl tt) = north
  fold (inr b) = south
  fold (push a i) = merid a i

  to-suspension : cofib (cfcod f) → Susp A
  to-suspension (inl tt) = south
  to-suspension (inr x) = fold x
  to-suspension (push b i) = south

  private
    enter : cofib f → cofib (cfcod f)
    enter = inr
    inner-cone : (a : A) → Path (cofib f) (inl tt) (inr (f a))
    inner-cone a = push a
    outer-cone : (b : B) → Path (cofib (cfcod f)) (inl tt) (inr (inr b))
    outer-cone b = push b

  from-suspension : Susp A → cofib (cfcod f)
  from-suspension north = inr (inl tt)
  from-suspension south = inl tt
  from-suspension (merid a i) =
    (cong enter (inner-cone a) ∙ sym (outer-cone (f a))) i

  suspension-Iso : Iso (cofib (cfcod f)) (Susp A)
  suspension-Iso .Iso.fun = to-suspension
  suspension-Iso .Iso.inv = from-suspension
  suspension-Iso .Iso.sec north = refl
  suspension-Iso .Iso.sec south = refl
  suspension-Iso .Iso.sec (merid a i) j =
    (cong-∙ to-suspension (cong enter (inner-cone a)) (sym (outer-cone (f a)))
      ∙ sym (rUnit (merid a))) j i
  suspension-Iso .Iso.ret (inl tt) = refl
  suspension-Iso .Iso.ret (inr (inl tt)) = refl
  suspension-Iso .Iso.ret (inr (inr b)) = push b
  suspension-Iso .Iso.ret (inr (push a i)) j =
    compPath-filler (cong enter (inner-cone a)) (sym (outer-cone (f a))) (~ j) i
  suspension-Iso .Iso.ret (push b i) j = push b (i ∧ j)

  flip : Susp A → Susp A
  flip north = south
  flip south = north
  flip (merid a i) = merid a (~ i)

  flip-involutive : (x : Susp A) → flip (flip x) ≡ x
  flip-involutive north = refl
  flip-involutive south = refl
  flip-involutive (merid a i) = refl

  line-quotient : cofib (cfcod f) ≃ Susp A
  line-quotient = compEquiv (isoToEquiv suspension-Iso)
    (isoToEquiv (iso flip flip flip-involutive flip-involutive))

  pointed-quotient : cofib∙ (cfcod f) ≃∙ (Susp A , north)
  pointed-quotient = line-quotient , refl

-- This supplemental construction accepts the actual pointed projection.
-- The separate octonionic Hopf producer must supply that map; the quotient
-- theorem alone does not assert the projection has the desired fiber.
module OctonionicAttachment (projection : S₊∙ 15 →∙ S₊∙ 8) where
  Plane : Pointed ℓ-zero
  Plane = cofib (fst projection) , inr (pt (S₊∙ 8))

  line : S₊∙ 8 →∙ Plane
  line = inr , refl

  attaching-cone : (x : S₊ 15)
    → fst line (fst projection x) ≡ inl tt
  attaching-cone x = sym (push x)

  quotient-by-line : cofib∙ (fst line) ≃∙ S₊∙ 16
  quotient-by-line = Quotient.pointed-quotient (fst projection)
