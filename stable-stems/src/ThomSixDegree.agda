{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThomSixDegree where

-- Collapsing CP² in CP³ does not introduce a factor in the integral
-- degree. We determine this without fixing the orientation of S⁶.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos; abs; ℤ)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊)
open import Cubical.HITs.Susp using (Susp; merid; congSuspEquiv)
import Cubical.HITs.Join as Jn
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected using (isConnectedSubtr; isConnectedPath)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using
  (1∈Im→isEquivℤ; absℤEquiv; homPresℤ·; _ℤ[_]·_; rUnitℤ·ℤ)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
import StemThree.MixedCoverSphereDegree as Sphere
open import StemSeven.ProjectiveExtension using (line; total)
open import ProjectiveThom using (module CP; module Block)
open import DiagonalTorus using (o)
import HigherLoopCell as Factor
open import TensorCoordinates using (coordinate₃; coordinate₃-one; cube₃; cube₇)

module A = Block 2
Six = Susp (A.D o)
G = coHomGr 6 Six
K = coHomGr 6 (CP.HP 3)

private
  plane : Dim.Dimension ℓ-zero 4 (CP.HP 2)
  plane = Dim.along-equiv (invEquiv (CP.Successor.successor 1))
    (Dim.pushout 3 (CP.projection 1) (λ _ → tt)
      (Dim.along-equiv (invEquiv (total 1)) (Dim.sphere 3))
      (Dim.weaken (Dim.weaken (Dim.along-equiv (invEquiv line) (Dim.sphere 2))))
      (Dim.weaken (Dim.weaken (Dim.weaken (Dim.weaken Dim.unit)))))

  sphere : Six ≃ S₊ 6
  sphere = congSuspEquiv (compEquiv (invEquiv (CP.total-coordinates 2)) (total 2))

  pull = coHomMorph 6 A.collapse

  module At (f : CP.HP 3 → coHomK 6) (n : (z : CP.HP 2) → f (CP.inclusion 2 z) ≡ 0ₖ 6) where
    module C = Factor.Factor 2 {coHomK-ptd 6} f n

    match : (z : CP.HP 3) → C.quotient z ≡ fst sphere (A.collapse z)
    match (x , Jn.inl a) = refl
    match (x , Jn.inr p) = refl
    match (x , Jn.push a p i) j =
      (cong (cong (λ u → fst C.sphere (C.collapse u))) (sym (doubleCompPath-filler refl r refl))
        ∙ cong (λ z → merid (fst (total 2) z)) (sym (retEq (CP.total-coordinates 2) w))) j i
      where
      w : CP.Total 2
      w = (x , a) , p
      r : Path C.cell (P.inl (x , a)) (P.inr tt)
      r = P.push w

    preimage : fiber (fst pull) ST.∣ f ∣₂
    preimage = ST.∣ (λ z → C.through (fst sphere z)) ∣₂ ,
      cong ST.∣_∣₂ (funExt λ x → sym (C.triangle x ∙ cong C.through (match x)))

  abstract
    onto : isSurjective pull
    onto = ST.elim (λ _ → isProp→isSet PT.squash₁)
      (λ f → PT.map (At.preimage f) (plane (λ z → f (CP.inclusion 2 z) ≡ 0ₖ 6)
        (λ z → isConnectedSubtr 5 1 (isConnectedPath 6 (isConnectedKn 5) _ _))))

    read : GroupEquiv G ℤGroup
    read = compGroupEquiv (invGroupEquiv (GroupIso→GroupEquiv (coHomIso 6 (equivToIso sphere))))
      (GroupIso→GroupEquiv (Sphere.degree 5))

    read-chart : read ≡ compGroupEquiv
      (invGroupEquiv (GroupIso→GroupEquiv (coHomIso 6 (equivToIso sphere))))
      (GroupIso→GroupEquiv (Sphere.degree 5))
    read-chart = refl

  test = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv read))
    (compGroupHom pull (GroupEquiv→GroupHom coordinate₃))

  auto : GroupEquiv ℤGroup ℤGroup
  auto = (fst test , 1∈Im→isEquivℤ test (PT.map
    (λ { (v , p) → read .fst .fst v , cong (λ u → coordinate₃ .fst .fst (pull .fst u))
      (retEq (fst read) v) ∙ cong (coordinate₃ .fst .fst) p ∙ coordinate₃-one })
    (onto cube₃))) , snd test

coordinate : GroupEquiv G ℤGroup
coordinate = read

chart : Six ≃ S₊ 6
chart = sphere

chart-law : coordinate ≡ compGroupEquiv
  (invGroupEquiv (GroupIso→GroupEquiv (coHomIso 6 (equivToIso chart))))
  (GroupIso→GroupEquiv (Sphere.degree 5))
chart-law = read-chart

abstract
  magnitude : (v : fst G) → abs (coordinate .fst .fst v) ≡ abs (coordinate₃ .fst .fst (pull .fst v))
  magnitude v = absℤEquiv auto (read .fst .fst v)
    ∙ cong (λ u → abs (coordinate₃ .fst .fst (pull .fst u))) (retEq (fst read) v)
