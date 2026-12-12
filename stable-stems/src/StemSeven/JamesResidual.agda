{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.JamesResidual where

-- The remaining quotient at S⁵ must be taken after realizing the
-- James stage. Taking the connecting map before realization would
-- retain extra third-cell classes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.Data.Fin.Base
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as SQ
open import Cubical.Relation.Binary.Base using (module BinaryRelation)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
  using (compGroupHom; invGroupEquiv; makeIsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Subgroup using (imNormalSubgroup)
open import Cubical.Algebra.Group.QuotientGroup using (_/_)
open import StemThree.FiniteFamilyBound
open import StemThree.GroupImageBound using (extension-from-lift; extension; kernel-read)
open import StemThree.BoundTransfers using (group-equiv-bound)
open import StemSeven.JamesBound using (module Four)
import StemSeven.JamesDescent as D
import StemSeven.JamesEta as Eta

module Cokernel {A G : Group₀} (f : GroupHom A G)
  (comm : (x y : fst G) → GroupStr._·_ (snd G) x y ≡ GroupStr._·_ (snd G) y x)
  where
  Q : Group₀
  Q = G / imNormalSubgroup f comm

  project : GroupHom G Q
  project = SQ.[_] , makeIsGroupHom (λ _ _ → refl)

  private
    module T = GroupStr (snd G)
    module S = GroupStr (snd A)
    module U = GroupTheory G
    open BinaryRelation

    R : fst G → fst G → Type₀
    R x y = isInIm f (x T.· T.inv y)

    equiv : isEquivRel R
    isEquivRel.reflexive equiv x =
      PT.∣ S.1g , IsGroupHom.pres1 (snd f) ∙ sym (T.·InvR x) ∣₁
    isEquivRel.symmetric equiv x y = PT.map λ { (a , p) →
      S.inv a , IsGroupHom.presinv (snd f) a ∙ cong T.inv p
        ∙ U.invDistr x (T.inv y) ∙ cong (T._· T.inv x) (U.invInv y) }
    isEquivRel.transitive equiv x y z = PT.map2 λ { (a , p) (b , q) →
      a S.· b , IsGroupHom.pres· (snd f) a b ∙ cong₂ T._·_ p q
      ∙ T.·Assoc _ y (T.inv z)
      ∙ cong (T._· T.inv z)
        (sym (T.·Assoc x (T.inv y) y)
        ∙ cong (x T.·_) (T.·InvL y) ∙ T.·IdR x) }

  abstract
    kernel : (x : fst G) → isInKer project x → isInIm f x
    kernel x p = PT.map (λ { (a , q) → a ,
        q ∙ cong (x T.·_) U.inv1g ∙ T.·IdR x })
      (SQ.effective {R = R} (λ _ _ → PT.squash₁) equiv x T.1g p)

    kills : (x : fst G) → isInIm f x → isInKer project x
    kills x = SQ.eq/ x T.1g ∘ PT.map λ { (a , q) → a ,
        q ∙ sym (cong (x T.·_) U.inv1g ∙ T.·IdR x) }

triple : GroupHom (π'Gr 10 (S₊∙ 4)) (π'Gr 13 (S₊∙ 7))
triple = compGroupHom Four.suspension D.double
module C = Cokernel triple (π'-comm 12)

-- cosets of E³π₁₁(S⁴) seen by E²π₁₂(S⁵)
residual = compGroupHom D.double C.project
TwoCosets = ImageBound 2 (fst residual)

abstract
  from-four : TwoCosets → ImageBound 15 (fst triple) → ImageBound 30 (fst D.double)
  from-four two lower = extension D.double residual two
    (image-via (kernel-read D.double residual) (fst triple)
      (λ { (x , p) → C.kernel (fst D.double x) p }) lower)

  bound-from-four : TwoCosets → Bound 15 (π' 11 (S₊∙ 4)) → Bound 120 (π' 14 (S₊∙ 7))
  bound-from-four two lower = D.bound (from-four two (source-bound (fst triple) lower))

-- The only Hopf data needed for this further reduction are a quaternionic
-- pointed map and a merely spherical pointed fibre.
module On (q : S₊∙ 7 →∙ S₊∙ 4) where
  module L = π'LES q
  module Tests = Eta.On q
  Chart = PT.∥ L.fib ≃∙ S₊∙ 3 ∥₁
  after-post = compGroupHom (L.A→B 10) triple

  abstract
    from-three : Chart → Bound 15 (π' 10 (S₊∙ 3))
      → ((x : π' 11 (S₊∙ 7)) → isInKer after-post x)
      → ImageBound 15 (fst triple)
    from-three chart lower vanishes =
      extension-from-lift triple (L.B→fib 9) {m = 15} {n = 1} (fst (L.A→B 10))
        (λ l f → bound-fibre l (fst (L.B→fib 9) ∘ f))
        (L.Ker-B→fib⊂Im-A→B 9)
        (λ l f → PT.∣ (λ _ → Cubical.Data.Fin.Base.fzero) ,
          (λ i j _ → vanishes (f i) ∙ sym (vanishes (f j))) ∣₁)
      where
      bound-fibre : Bound 15 (π' 10 L.fib)
      bound-fibre = PT.rec (isPropBound 15 (π' 10 L.fib))
        (λ e → group-equiv-bound (invGroupEquiv (π'Iso 9 e)) lower) chart

    bound-from-three : TwoCosets → Chart → Bound 15 (π' 10 (S₊∙ 3))
      → Tests.BoundaryTest → Tests.CompositionTest → Bound 120 (π' 14 (S₊∙ 7))
    bound-from-three two chart lower small test =
      D.bound (from-four two (from-three chart lower
        (λ x → cong (fst after-post)
          (isContr→isProp (Tests.vanishing small test) x (1π' 11))
          ∙ IsGroupHom.pres1 (snd after-post))))
