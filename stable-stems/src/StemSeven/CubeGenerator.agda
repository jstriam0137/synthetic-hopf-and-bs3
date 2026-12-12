{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.CubeGenerator where

-- Twice the universal Euler cube on CP³ cannot be a multiple of
-- three. This is an integral test independent of any operation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Data.Int using (ℤ; pos; _+_; abs; abs·)
open import Cubical.Data.Nat using (ℕ; zero; suc; snotz; injSuc)
import Cubical.Data.Nat as N
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.HITs.Sn using (sphereConnected)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Tr
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
import TorusEulerSquare as Euler
open import TorusSmallRestriction using (BT)
open import StemSeven.ProjectiveExtension using (module CP; line; total)
open import StemSeven.CubeSuspension using (Div)

X = CP.HP 3
f = CP.classifier 3
c : coHom 2 X
c = coHomFun 2 f Euler.c
cube : {A : Type₀} → coHom 2 A → coHom 6 A
cube u = u ⌣ (u ⌣ u)

private
  D : ℕ → Type₀ → Type₁
  D = Dim.Dimension ℓ-zero

  plane : D 4 (CP.HP 2)
  plane = Dim.along-equiv (invEquiv (CP.Successor.successor 1))
    (Dim.pushout 3 (CP.projection 1) (λ _ → tt)
      (Dim.along-equiv (invEquiv (total 1)) (Dim.sphere 3))
      (Dim.weaken (Dim.weaken (Dim.along-equiv (invEquiv line) (Dim.sphere 2))))
      (Dim.weaken (Dim.weaken (Dim.weaken (Dim.weaken Dim.unit)))))

  conn : isConnectedFun 8 f
  conn b = Tr.rec isPropIsContr (λ p → subst (λ u → isConnected 8 (fiber f u)) p
    (isConnectedRetractFromIso 8 iso (isConnectedRetractFromIso 8 (equivToIso (total 3))
      (sphereConnected 7)))) (fst (isConnectedPath 1
        (isConnectedSubtr 2 1 (isConnectedEM {G' = ℤAbGroup} 2)) (pt BT) b))
    where
    iso : Iso (fiber f (pt BT)) (CP.Total 3)
    Iso.fun iso (x , p) = x , sym p
    Iso.inv iso (x , p) = x , sym p
    Iso.sec iso _ = refl
    Iso.ret iso _ = refl

  pull : GroupEquiv (coHomGr 6 (typ BT)) (coHomGr 6 X)
  fst pull = isoToEquiv (ST.setTruncIso (elim.isIsoPrecompose f 8
    (λ _ → coHomK 6 , Tr.isOfHLevelTrunc 8) conn))
  snd pull = snd (coHomMorph 6 f)
  measure : GroupHom (coHomGr 6 X) ℤGroup
  measure = GroupEquiv→GroupHom (compGroupEquiv (invGroupEquiv pull) Euler.cube-coordinate)
  ev = fst measure
  natural : (u : coHom 2 (typ BT)) → cube (coHomFun 2 f u) ≡ fst (fst pull) (cube u)
  natural = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)

  small : (n : ℕ) → n N.· 3 ≡ 2 → ⊥
  small zero p = snotz (sym p)
  small (suc n) p = snotz (injSuc (injSuc p))
  impossible : (z : ℤ) → z + (z + z) ≡ pos 2 → ⊥
  impossible z p = small (abs z) (N.·-comm (abs z) 3 ∙ sym (abs· (pos 3) z) ∙ cong abs p)
  split = IsGroupHom.pres· (snd measure)

abstract
  dimension : D 6 X
  dimension = Dim.along-equiv (invEquiv (CP.Successor.successor 2))
    (Dim.pushout 5 (CP.projection 2) (λ _ → tt)
      (Dim.along-equiv (invEquiv (total 2)) (Dim.sphere 5))
      (Dim.weaken (Dim.weaken plane))
      (Dim.weaken (Dim.weaken (Dim.weaken (Dim.weaken (Dim.weaken (Dim.weaken Dim.unit)))))))

  unit : ev (cube c) ≡ pos 1
  unit = cong ev (natural Euler.c) ∙ cong (fst (fst Euler.cube-coordinate))
    (retEq (fst pull) (cube Euler.c)) ∙ Euler.cube-at-one

  survives : Div 6 (cube c +ₕ cube c) → ⊥
  survives = PT.rec isProp⊥ λ { (a , p) → impossible (ev a)
    (sym (split a (a +ₕ a) ∙ cong (ev a +_) (split a a))
      ∙ cong ev p ∙ split (cube c) (cube c) ∙ cong₂ _+_ unit unit) }
