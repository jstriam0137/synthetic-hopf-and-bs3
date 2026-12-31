{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenMarkedProducts where

-- The two product classes give a marked copy of the Klein group.
-- Record an injection before attempting the upper bound.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import StemSeven.TorsionTransfer using (Comm)
open import EighthClassification using (Klein)
open import CyclicDyadicPair using (Independent; module Pair)
import EtaStarSection as Eta

private module SeventeenProducts where
  -- The two product classes give a marked copy of the Klein group.
  -- Record an injection before attempting the upper bound.
  open import Cubical.Foundations.Equiv using (invEq; retEq)
  open import Cubical.Data.Sigma using (_×_)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInjective)
  open import KappaNuSection using (κν; Y; target; independent; nonzero; period)
  open IsGroupHom

  Plane : Type₀
  Plane = Σ[ x ∈ fst Eta.X ] Eta.Member x × (Σ[ f ∈ GroupHom Klein Y ]
    isInjective f × (fst f ((1 , tt) , (0 , tt)) ≡ fst Eta.product x)
      × (fst f ((0 , tt) , (1 , tt)) ≡ κν))

  private
    module Model = Pair 0 0 0 0 refl refl
    abstract
      comm : Comm Y
      comm x y = sym (retEq e _) ∙ cong (invEq e)
        (pres· (snd target) x y ∙ π'-comm 61 {A = S₊∙ 46} (fst e x) (fst e y)
          ∙ sym (pres· (snd target) y x)) ∙ retEq e _
        where
        open import Cubical.Foundations.Equiv using (_≃_)
        import KappaNuSphere as K
        e : fst Y ≃ fst K.Y
        e = fst target

    module At (x : fst Eta.X) (m : Eta.Member x)
      (sep : Independent Y 0 0 (fst Eta.product x) κν) where
      module A = Model.With Y comm (fst Eta.product x) κν sep using (f; injective; first; second)
      abstract
        point : Plane
        point = x , m , A.f , A.injective , A.first , A.second

  abstract
    subgroup : T.∥ Plane ∥₁
    subgroup = T.map (λ { (x , m , nz , different) →
      At.point x m (Eta.order x , period , nz , nonzero , different) }) independent

open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInjective; isInKer)
open import KappaNuSection using (κν; Y; target; nonzero; period)
open IsGroupHom

open import Cubical.Relation.Nullary using (¬_)
open import SixteenMarked using (η*; module Section)
open SeventeenProducts using (Plane)
import SixteenMarked as M
import EtaStarStable
import KappaNuSection as Nu

-- Work in the section of the sphere spectrum retaining degree 17.
star = Section.star 1
product = fst Eta.product star

abstract
  member : Eta.Member star
  member = subst EtaStarStable.InBracket (sym (secEq (fst Eta.up) η*)) M.member

  live : ¬ isInKer Eta.product star
  live p = M.product (sym (Eta.read-product η*) ∙ cong (fst (fst target)) p ∙ pres1 (snd target))

  different : ¬ (product ≡ κν)
  different p = M.distinct (sym (Eta.read-product η*) ∙ cong (fst (fst target)) p ∙ Nu.marked)

  independent : Independent Y 0 0 product κν
  independent = Eta.order star , period , live , nonzero , different

private
  module Model = Pair 0 0 0 0 refl refl
  abstract
    comm : Comm Y
    comm x y = sym (retEq e _) ∙ cong (invEq e)
      (pres· (snd target) x y ∙ π'-comm 61 {A = S₊∙ 46} (fst e x) (fst e y)
        ∙ sym (pres· (snd target) y x)) ∙ retEq e _
      where
      open import Cubical.Foundations.Equiv using (_≃_)
      import KappaNuSphere as K
      e : fst Y ≃ fst K.Y
      e = fst target

  module A = Model.With Y comm product κν independent

inclusion : GroupHom Klein Y
inclusion = A.f

abstract
  injective : isInjective inclusion
  injective = A.injective

  first : fst inclusion ((1 , tt) , (0 , tt)) ≡ product
  first = A.first

  second : fst inclusion ((0 , tt) , (1 , tt)) ≡ κν
  second = A.second

subgroup : Plane
subgroup = star , member , inclusion , injective , first , second
