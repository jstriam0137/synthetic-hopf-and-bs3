{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.SphereAxisGhost where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; ⋀comm→∙)
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀comm-sq')
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.SphereSmashProjectionNull as Restrict
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact

module At {A B : Pointed₀} (g : A →∙ B) (p d : ℕ) (kill : Restrict.Kills g d) where
  private
    S = S₊∙ p
    D = p + d
    v = g ⋀→∙ idfun∙ S
    f = idfun∙ S ⋀→∙ g
    sw : S ⋀∙ A →∙ A ⋀∙ S
    sw = ⋀comm→∙
    sw′ : B ⋀∙ S →∙ S ⋀∙ B
    sw′ = ⋀comm→∙
    module E = Exact.Functor ℤ/2 D
    vanishes : Restrict.Kills v D
    vanishes = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      Iso.inv ST.PathIdTrunc₀Iso
        (Restrict.Restrict.sphere g p d kill u)
  kills : Restrict.Kills f D
  kills u = cong (λ j → coHomFun∙ D j u) (⋀comm-sq' (idfun∙ S) g)
    ∙ sym (E.compose (v ∘∙ sw) sw′ u) ∙ sym (E.compose sw v (coHomFun∙ D sw′ u))
    ∙ cong (coHomFun∙ D sw) (vanishes (coHomFun∙ D sw′ u)) ∙ IsGroupHom.pres1 (coHomHom∙ {G = ℤ/2} D sw .snd)
