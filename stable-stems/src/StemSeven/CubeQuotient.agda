{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.CubeQuotient where

-- The CP³ coordinate and detection by the top-cell quotient.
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


open import Cubical.HITs.Susp using (congSuspEquiv)
open import Cubical.HITs.Sn using (S₊)
import StemSeven.TopQuotient as Q
open import StemSeven.CubeGenerator using (X; c; f; cube)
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

chart : GroupEquiv (coHomGr 6 X) ℤGroup
chart = compGroupEquiv (invGroupEquiv pull) Euler.cube-coordinate
private
  ev = fst (fst chart)
  natural : (u : coHom 2 (typ BT)) → cube (coHomFun 2 f u) ≡ fst (fst pull) (cube u)
  natural = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)


  module Top = Q.Cell 4 (CP.HP 2) (CP.Total 2) (CP.projection 2) plane
  e : X ≃ Top.C
  e = CP.Successor.successor 2
  w = congSuspEquiv (total 2)

q : X → S₊ 6
q x = fst w (Top.Q (fst e x))

abstract
  unit : ev (cube c) ≡ pos 1
  unit = cong ev (natural Euler.c) ∙ cong (fst (fst Euler.cube-coordinate))
    (retEq (fst pull) (cube Euler.c)) ∙ Euler.cube-at-one


  detect : (Y : Type₀) (k : isConnected 7 Y) (g h : S₊ 6 → Y) →
    ((x : X) → g (q x) ≡ h (q x)) → PT.∥ ((z : S₊ 6) → g z ≡ h z) ∥₁
  detect Y k g h agree = PT.map
    (λ a z → cong g (sym (secEq w z)) ∙ a (invEq w z) ∙ cong h (secEq w z))
    (Top.In.detect Y k (λ t → g (fst w t)) (λ t → h (fst w t))
      (λ x → cong (λ t → g (fst w (Top.Q t))) (sym (secEq e x))
        ∙ agree (invEq e x) ∙ cong (λ t → h (fst w (Top.Q t))) (secEq e x)))
