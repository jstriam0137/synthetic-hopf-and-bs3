{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SigmaIndivisible where

-- The marked square cannot factor through a right map that vanishes
-- on H³² provided the four lower degrees below are absent. In
-- particular, σ² is not twice any element, at any stable sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Nat.Order using (<→≢)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Data.Int.Base using (pos)
import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
open import Cubical.Relation.Nullary using (¬_)
import BS3OctonionicProjection as Hopf
import StemSeven.SqEight as Sq
open import HigherStems.SigmaSquare using (σ²; representative; value; stabilizes; class; module R)
open import JoinCompositionClass using (mark-path)
open import Cubical.HITs.Susp using (suspFun; suspFunComp)
import StemSeven.EtaPre as Pre
open import SqEightAdem using (sq88)
open import HigherStems.ScalarComposition using (degree; source-degree)
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import EvenPullback
import SqEightFactor

private
  module W = Sq.On Hopf.projection Hopf.spherical
  module Test = SqEightFactor.Test (W.S.pointed 9) (W.S.pointed 16)
    (W.suspended 10) (W.suspended 17)
  other = Sphere.Initial.other-degree 31

  abstract
    mark : class 2 ≡ ST.∣ W.S.pointed 9 ∘∙ W.S.pointed 16 ∣₂
    mark = mark-path 30 15 (representative 2) (W.S.pointed 9 ∘∙ W.S.pointed 16)
      (sym (cong fst (Pre.With.to-normal (representative 1)))
       ∙ cong suspFun (sym (cong fst (Pre.With.to-normal σ²)))
       ∙ cong suspFun (suspFunComp (fst (W.S.pointed 7)) (fst (W.S.pointed 14)))
       ∙ suspFunComp (fst (W.S.pointed 8)) (fst (W.S.pointed 15)))

EmptyAt : Pointed₀ → ℕ → Type₀
EmptyAt A n = (x : coHomRed n ℤ/2 A) → x ≡ 0ₕ∙ n

abstract
  no-factor : {A : Pointed₀} (a : S₊∙ 32 →∙ A) (u : A →∙ S₊∙ 18) →
    ((x : coHomRed 32 ℤ/2 A) → coHomFun∙ 32 a x ≡ 0ₕ∙ 32) →
    EmptyAt A 18 → EmptyAt A 19 → EmptyAt A 21 → EmptyAt A 25 →
    ¬ class 2 ≡ ST.∣ u ∘∙ a ∣₂
  no-factor a u kill h i j k e = T.rec isProp⊥
    (λ p → Test.Through.impossible a u (λ x → cong (λ z → fst z x) p) kill h i j k sq88)
    (Iso.fun ST.PathIdTrunc₀Iso (sym mark ∙ e))

  no-half : (x : fst (R.G 2)) → ¬ class 2 ≡ pos 2 ℤ[ R.G 2 ]· x
  no-half = ST.elim (λ _ → isProp→isSet (Cubical.Relation.Nullary.isProp¬ _)) λ u e →
    no-factor (degree 31 2) u (EvenPullback.At.zero 30)
      (other 17 (<→≢ (13 , refl))) (other 18 (<→≢ (12 , refl)))
      (other 20 (<→≢ (10 , refl))) (other 24 (<→≢ (6 , refl)))
      (e ∙ sym (source-degree 31 2 u))

  indivisible : (x : fst (R.G 0)) → ¬ value ≡ pos 2 ℤ[ R.G 0 ]· x
  indivisible x e = no-half (fst (fst (R.stabilize 2)) x)
    (sym (stabilizes 2) ∙ cong (fst (fst (R.stabilize 2))) e
      ∙ homPresℤ· (GroupEquiv→GroupHom (R.stabilize 2)) x (pos 2))

  indivisible-at : (k : ℕ) (x : fst (R.G k)) → ¬ class k ≡ pos 2 ℤ[ R.G k ]· x
  indivisible-at k x e = indivisible (fst down x)
    (sym (retEq (fst (R.stabilize k)) value)
      ∙ cong (fst down) (stabilizes k ∙ e)
      ∙ homPresℤ· down x (pos 2))
    where
    down : Cubical.Algebra.Group.Morphisms.GroupHom (R.G k) (R.G 0)
    down = GroupEquiv→GroupHom (invGroupEquiv (R.stabilize k))
