{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module QuaternionicComparison where

-- Compare the right action to the original marked Cayley–Dickson
-- projection. On the flattened bundle the edge (a,b) joins a to ab.
-- Swapping the ends and inverting a makes its right product a⁻¹(ab)
-- equal b. The swap reverses the suspension coordinate.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed using (invEquiv∙)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; idEquiv;
  invEq; retEq; secEq)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (Σ-cong-equiv-fst)
open import Cubical.HITs.Sn.Base using (S₊)
open import Cubical.HITs.Sn.Multiplication using (joinSphereEquiv∙)
open import Cubical.HITs.Susp using (Susp; north; south; merid; suspFun; invSusp;
  invSuspIso; congSuspEquiv)
open import Cubical.HITs.Join using (join; join-comm)
import Cubical.HITs.Pushout as P
import SyntheticGeometry.BS3.Polar.JoinMaps as JM
import SyntheticGeometry.BS3.Selected.Closed as Closed
import SyntheticGeometry.BS3.Selected.HopfStage as Stage
import SyntheticGeometry.BS3.Octahedral.SupplementsFromAgreement as Supplements
import SyntheticGeometry.BS3.Octahedral.PolarAgreement as Polar
open import HopfAction using (hopf)
open import TorsorDouble using (Q; module Octonions)
open import StemSeven.JamesJoin using (Suspⁿ; up)
import CayleyDicksonPointedProjection as Mark
open Mark public using () renaming (projection-pointed to projection)
import QuaternionicAction as Action

private
  module D = Supplements.Construction Polar.agreement
  module U = Mark.Q.Hopf.Uniform
  module N = U.Endpoint.N
  module F = U.Endpoint.F
  module H = F.H
  open D using (multiply; reciprocal; unit-left; unit-right; associator; inverse-left; inverse-right)

  abstract
    -- Normalization at the unit has no effect on a unital product.
    normalized : (x y : Q) → U.multiply x y ≡ multiply x y
    normalized x y = sym (Stage.sphere3-unit-left (U.multiply x y))
      ∙ secEq N.L _ ∙ cong (λ z → Stage.sphere3-multiply z y)
        (sym (Stage.sphere3-unit-right (invEq N.R (fst N.L x))) ∙ secEq N.R _
          ∙ Stage.sphere3-unit-left x)
      ∙ Closed.multiplication-agrees x y

    cancel : (x y : Q) → multiply (reciprocal x) (multiply x y) ≡ y
    cancel x y = associator (reciprocal x) x y
      ∙ cong (λ z → multiply z y) (inverse-left x) ∙ unit-left y

    involutive : (x : Q) → reciprocal (reciprocal x) ≡ x
    involutive x = sym (unit-right (reciprocal (reciprocal x)))
      ∙ cong (multiply (reciprocal (reciprocal x))) (sym (inverse-left x))
      ∙ cancel (reciprocal x) x

    recover : (a b : Q) → Action.right (U.multiply a b) (reciprocal a) ≡ b
    recover a b = cong (multiply (reciprocal a)) (normalized a b) ∙ cancel a b

  inverse : Q ≃ Q
  inverse = isoToEquiv (iso reciprocal reciprocal involutive involutive)

  read : H.TotalSpaceHopfPush ≃ join Q Q
  read = compEquiv (isoToEquiv H.joinIso₁)
    (compEquiv (JM.map-equiv inverse (idEquiv Q)) (isoToEquiv join-comm))

  flat : H.TotalSpaceHopfPush ≃ Σ (Susp Q) H.family
  flat = H.TotalSpaceHopfPush→TotalSpace , H.isEquivTotalSpaceHopfPush→TotalSpace

  abstract
    triangle : (z : H.TotalSpaceHopfPush) →
      hopf Action.right (fst read z) ≡ invSusp (fst (fst flat z))
    triangle (P.inl a) = refl
    triangle (P.inr x) = refl
    triangle (P.push (a , b) i) j = merid (recover a b j) (~ i)

  change : Σ (S₊ 4) U.family ≃ Σ (Susp Q) H.family
  change = Σ-cong-equiv-fst {B = H.family} (invEquiv F.baseEquiv)

  chart = fst (invEquiv∙ (joinSphereEquiv∙ 3 3))
  q = fst Mark.projection-pointed
  r = fst Action.projection

  abstract
    from-mark : S₊ 7 ≃ S₊ 7
    from-mark = compEquiv (invEquiv U.totalEquiv)
      (compEquiv change (compEquiv (invEquiv flat) (compEquiv read (invEquiv chart))))

    reverse : S₊ 4 ≃ S₊ 4
    reverse = compEquiv (invEquiv F.baseEquiv) (isoToEquiv invSuspIso)

    compare : (x : S₊ 7) → r (fst from-mark x) ≡ fst reverse (q x)
    compare x = cong (hopf Action.right) (secEq chart (fst read u))
      ∙ triangle u ∙ cong (invSusp ∘ fst) (secEq flat y)
      where
      y : Σ (Susp Q) H.family
      y = fst change (invEq U.totalEquiv x)
      u : H.TotalSpaceHopfPush
      u = invEq flat y

    to-mark : S₊ 7 ≃ S₊ 7
    to-mark = invEquiv from-mark

    orient : S₊ 4 ≃ S₊ 4
    orient = invEquiv reverse

    identify : (x : S₊ 7) → fst orient (r x) ≡ q (fst to-mark x)
    identify x = cong (fst orient) (cong r (sym (secEq from-mark x)) ∙ compare (fst to-mark x))
      ∙ retEq reverse (q (fst to-mark x))

  suspend : (n : ℕ) {X Y : Type₀} → X ≃ Y → Suspⁿ n X ≃ Suspⁿ n Y
  suspend 0 p = p
  suspend (suc n) p = congSuspEquiv (suspend n p)

  lifted : (n : ℕ) (x : Suspⁿ n (S₊ 7)) →
    fst (suspend n orient) (up n r x) ≡ up n q (fst (suspend n to-mark) x)
  lifted 0 x = identify x
  lifted (suc n) north = refl
  lifted (suc n) south = refl
  lifted (suc n) (merid x i) j = merid (lifted n x j) i

-- The unsuspended comparison also keeps track of the exact change
-- of coordinates between the two quaternionic Hopf maps.
module Unsuspended where
  source : S₊ 7 ≃ S₊ 7
  source = to-mark
  target : S₊ 4 ≃ S₊ 4
  target = orient
  square : (x : S₊ 7) → fst target (fst Action.projection x) ≡ fst projection (fst source x)
  square = identify

abstract
  source : join Q (S₊ 8) ≃ S₊ 12
  source = compEquiv Action.source (suspend 5 to-mark)

  target : S₊ 9 ≃ S₊ 9
  target = compEquiv Action.target (suspend 5 orient)

  square : (z : join Q (S₊ 8)) → fst target (hopf (λ t → suspFun (Octonions.rotate t)) z)
    ≡ up 5 (fst Mark.projection-pointed) (fst source z)
  square z = cong (fst (suspend 5 orient)) (Action.square z) ∙ lifted 5 (fst Action.source z)
