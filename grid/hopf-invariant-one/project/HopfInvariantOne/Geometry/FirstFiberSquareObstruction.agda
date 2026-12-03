{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.FirstFiberSquareObstruction where

-- Given positive Sq detection on the actual attaching cone, an actual
-- mod-two coordinate of the first fiber detects EVERY first lift. No
-- factorization through the second fiber cut out by that coordinate is
-- possible. The class is not here identified with an Ext basis vector.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Pushout.Base using (cofib∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (rCancelₖ; _-ₖ_)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomFun; 0ₕ; coHom≅coHomRed)
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness)
open import HopfInvariantOne.Geometry.FiberSquareNaturality using (projection)
import HopfInvariantOne.Geometry.FunctionalSphereDetection as Functional
import HopfInvariantOne.Geometry.InitialLiftUniqueness as Unique

module At (k m j : ℕ) (above : 2 + k ≤ 2 + m) (bound : suc j ≤ 2 + k)
  (f : S₊∙ (2 + m) →∙ S₊∙ (2 + k)) where
  module D = Functional.Sphere k (suc m) j above bound f
  module U = Unique.At.Choices k m (λ p → <-irrefl (subst (_≤ (2 + m)) p above)) f
  open D using (A; F; d; module I)
  Coordinate = F →∙ EM∙ ℤ/2 d
  All : Coordinate → Type₀
  All c = (w : D.LiftData) → ¬ (coHomFun d (w .fst .fst) ST.∣ c .fst ∣₂ ≡ 0ₕ d)
  Factors : {Z : Pointed₀} → Z →∙ F → Type₀
  Factors {Z} v = Σ[ h ∈ (A →∙ Z) ] (I.S.projection ∘∙ (v ∘∙ h) ≡ f)
  Result = Σ[ w ∈ D.LiftData ] Σ[ c ∈ Coordinate ] (All c × (¬ Factors (projection c)))

  private
    upgrade : D.Result → Result
    upgrade (w , χ , nz) = w , c , all , no-lift
      where
      c : Coordinate
      c = (λ x → χ x -ₖ χ (pt F)) , rCancelₖ d (χ (pt F))
      norm : ST.∣ c .fst ∣₂ ≡ ST.∣ χ ∣₂
      norm = retEq (coHom≅coHomRed (j + suc k) ℤ/2 F .fst) ST.∣ χ ∣₂
      all : All c
      all v h = nz (cong (coHomFun d (w .fst .fst)) (sym norm)
        ∙ cong (ST.map (λ u x → c .fst (u .fst x))) (U.same-class w v) ∙ h)
      no-lift : ¬ Factors (projection c)
      no-lift (h , e) = all (projection c ∘∙ h , e) (cong ST.∣_∣₂ (funExt λ x → h .fst x .snd))

  detects : Witness (cofib∙ (f .fst)) (2 + k) (suc j) bound → PT.∥ Result ∥₁
  detects witness = PT.map upgrade (D.detects witness)

  -- Any second-stage projection killing mod-two cohomology in this
  -- particular degree also obstructs the attaching map.
  no-second-lift : {Z : Pointed₀} (v : Z →∙ F)
    → ((x : coHom d ℤ/2 (typ F)) → coHomFun d (v .fst) x ≡ 0ₕ d)
    → PT.∥ Result ∥₁ → ¬ Factors v
  no-second-lift v kills result (h , e) = PT.rec (λ ())
    (λ { (w , c , all , _) → all (v ∘∙ h , e) (cong (coHomFun d (h .fst)) (kills ST.∣ c .fst ∣₂)) }) result
