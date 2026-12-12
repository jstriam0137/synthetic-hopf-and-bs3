{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TensorCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Foundations.Pointed using (typ; pt)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.HITs.Sn using (S₊; sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (joinSphereEquiv∙)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
import Cubical.Functions.Fibration as Fib
import SyntheticGeometry.BS3.Polar.JoinMaps as J
import SmallProjectiveDesuspension as Stage
open import TorusSmallRestriction using (BT)
import TorusEulerSquare as Euler

module CP = Stage.CP
X = CP.HP 3

-- The fibre is an iterated join of circles. Keep the dimension in
-- the order used by joinSphereEquiv∙ to avoid arithmetic transports.
dimension : ℕ → ℕ
dimension zero = 1
dimension (suc n) = suc (dimension n + 1)

private
  chart : (n : ℕ) → CP.coordinates n (pt BT) ≃ S₊ (dimension n)
  chart zero = Stage.circle
  chart (suc n) = compEquiv (J.map-equiv (chart n) Stage.circle)
    (fst (joinSphereEquiv∙ (dimension n) 1))

abstract
  connected : (n : ℕ) → isConnectedFun (suc (dimension n)) (CP.classifier n)
  connected n b = Tr.rec isPropIsContr
    (λ p → subst (λ u → isConnected (suc (dimension n)) (fiber (CP.classifier n) u)) p
      (isConnectedRetractFromIso (suc (dimension n))
        (equivToIso (compEquiv (Fib.fiberEquiv (CP.coordinates n) _) (chart n)))
        (sphereConnected (dimension n)))) (fst (isConnectedPath 1
          (isConnectedSubtr 2 1 (isConnectedEM {G' = ℤAbGroup} 2)) (pt BT) b))

cube : {A : Type₀} → coHom 2 A → coHom 6 A
cube u = u ⌣ (u ⌣ u)

private
  module At (n : ℕ) (conn : isConnectedFun 8 (CP.classifier n)) where
    f = CP.classifier n
    pull6 : GroupEquiv (coHomGr 6 (typ BT)) (coHomGr 6 (CP.HP n))
    fst pull6 = isoToEquiv (ST.setTruncIso (elim.isIsoPrecompose f 8
      (λ _ → coHomK 6 , Tr.isOfHLevelTrunc 8) conn))
    snd pull6 = snd (coHomMorph 6 f)

    coordinate : GroupEquiv (coHomGr 6 (CP.HP n)) ℤGroup
    coordinate = compGroupEquiv (invGroupEquiv pull6) Euler.cube-coordinate

    abstract
      natural : (u : coHom 2 (typ BT)) → cube (coHomFun 2 f u) ≡ fst (fst pull6) (cube u)
      natural = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)

      unit : fst (fst coordinate) (cube (coHomFun 2 f Euler.c)) ≡ pos 1
      unit = cong (fst (fst coordinate)) (natural Euler.c)
        ∙ cong (fst (fst Euler.cube-coordinate)) (retEq (fst pull6) (cube Euler.c))
        ∙ Euler.cube-at-one

  module Three = At 3 (connected 3)
  module Seven = At 7 (isConnectedFunSubtr 8 8 (CP.classifier 7) (connected 7))

c₃ : coHom 2 X
c₃ = coHomFun 2 (CP.classifier 3) Euler.c
c₇ : coHom 2 (CP.HP 7)
c₇ = coHomFun 2 (CP.classifier 7) Euler.c

cube₃ : coHom 6 X
cube₃ = cube c₃
cube₇ : coHom 6 (CP.HP 7)
cube₇ = cube c₇

coordinate₃ : GroupEquiv (coHomGr 6 X) ℤGroup
coordinate₃ = Three.coordinate
coordinate₇ : GroupEquiv (coHomGr 6 (CP.HP 7)) ℤGroup
coordinate₇ = Seven.coordinate

coordinate₃-one : fst (fst coordinate₃) cube₃ ≡ pos 1
coordinate₃-one = Three.unit
coordinate₇-one : fst (fst coordinate₇) cube₇ ≡ pos 1
coordinate₇-one = Seven.unit
