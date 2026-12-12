{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.Main where

private
  module SquareCharacter where
    -- Identify the coefficient of a lifted map on the sphere with
    -- detection by Sq⁸ on its mapping cone.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Data.Fin.Base using (fone; fzero)
    open import Cubical.Data.Fin.Properties using (isSetFin)
    open import Cubical.Data.Nat.Order using (<→≢)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    open import Cubical.HITs.Pushout.Base using (cofib∙)
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.PropositionalTruncation as PT
    open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
    open import Cubical.Relation.Nullary using (¬_)
    import HopfInvariantOne.Geometry.SphereFundamentalCross as Sphere
    import HopfInvariantOne.Geometry.FiniteEMPointedSphereLifts as Lifts
    import HopfInvariantOne.Geometry.SphereInitialEMStage as Init
    import HopfInvariantOne.Geometry.SteenrodConnecting as Sq
    import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
    import HopfInvariantOne.Geometry.CohomologyConnectingSquare as Square
    import HopfInvariantOne.Geometry.SuspendedSqWitness as W
    import HopfInvariantOne.Geometry.BoundedSquareDetectionTransport as Comparison
    open import HopfInvariantOne.SteenrodSource.SqExtended using (square-output-degree)
    import StemSeven.SquareObservations as First
    import StemSeven.SecondClass as Second
    import StemSeven.NinthRelation as R
    import StemSeven.DoubleDetection as Detection
    import StemSeven.LiftCharacter as Lift
    import StemSeven.SquareVanishing as Van

    module At (r : First.Stage.R.RealizationData) where
      open Lift.At r using (read; e8; on-lift)
      module I = First.I
      module T = Sphere.Top 16

      module On (f : S₊∙ 16 →∙ S₊∙ 9)
        (y : S₊∙ 16 →∙ I.S.next) (q : I.S.projection ∘∙ y ≡ f) where
        private
          C = cofib∙ (fst f)
          module M = Square.At f I.S.projection y (idfun∙ (S₊∙ 9))
            (λ x → cong (λ z → z .fst x) (sym q))
          module E = LES.Sequence f ℤ/2 16
          v : coHomRed 9 ℤ/2 C
          v = coHomFun∙ 9 M.map First.u

          abstract
            transgress : Sq.SqRed⁺ 9 8 v ≡ E.connecting .fst (coHomFun∙ 16 y e8)
            transgress = sym (Sq.SqRed⁺-natural 9 8 M.map First.u)
              ∙ cong (coHomFun∙ 17 M.map) (sym (r .snd R.i₈))
              ∙ M.In.connecting-square ℤ/2 16 e8

        abstract
          zero : Sq.SqRed⁺ 9 8 v ≡ 0ₕ∙ 17 → fst read ST.∣ f ∣₂ ≡ fzero
          zero van = on-lift f y q ∙ cong T.read
            (E.connecting-injective-if-restriction-zero (λ x →
              cong (coHomFun∙ 16 f) (Init.Initial.other-degree 8 15 (λ p → <→≢ (6 , refl) (sym p)) x)
              ∙ IsGroupHom.pres1 (LES.Sequence.E.restriction f ℤ/2 16 .snd))
              (coHomFun∙ 16 y e8) (sym transgress ∙ van))
            ∙ T.read-zero

          vanish : Van.Vanish C 9 8 → fst read ST.∣ f ∣₂ ≡ fzero
          vanish van = zero (van v)

          detects : ¬ (fst read ST.∣ f ∣₂ ≡ fzero)
            → W.Witness C 9 8 (1 , refl)
          fst (detects nz) = v
          snd (detects nz) z = nz (zero
            (Comparison.At.commutes C 9 8 (1 , refl) v
              ∙ cong (Iso.fun (W.degree-iso C (square-output-degree 9 8))) z
              ∙ W.degree-zero C (square-output-degree 9 8)))

          one : W.Witness C 9 8 (1 , refl) → fst read ST.∣ f ∣₂ ≡ fone
          one w = PT.rec (isSetFin {k = 2} _ _) (λ s → on-lift f y q
            ∙ cong T.read (T.nonzero→generator (coHomFun∙ 16 y e8)
                (Detection.At.Initial.detects r s f w y q))
            ∙ T.read-one) (Second.At.exists r)

      abstract
        one : (f : S₊∙ 16 →∙ S₊∙ 9) → W.Witness (cofib∙ (fst f)) 9 8 (1 , refl)
          → fst read ST.∣ f ∣₂ ≡ fone
        one f w = PT.rec (isSetFin {k = 2} _ _) (λ { (y , q) → On.one f y q w })
          (Lifts.At.off I.observations 14 f (λ _ → <→≢ (6 , refl)))

        vanish : (f : S₊∙ 16 →∙ S₊∙ 9) → Van.Vanish (cofib∙ (fst f)) 9 8
          → fst read ST.∣ f ∣₂ ≡ fzero
        vanish f van = PT.rec (isSetFin {k = 2} _ _) (λ { (y , q) → On.vanish f y q van })
          (Lifts.At.off I.observations 14 f (λ _ → <→≢ (6 , refl)))

        detects : (f : S₊∙ 16 →∙ S₊∙ 9) → ¬ (fst read ST.∣ f ∣₂ ≡ fzero)
          → PT.∥ W.Witness (cofib∙ (fst f)) 9 8 (1 , refl) ∥₁
        detects f nz = PT.map (λ { (y , q) → On.detects f y q nz })
          (Lifts.At.off I.observations 14 f (λ _ → <→≢ (6 , refl)))

private
  module ParityDetector where
    -- A primitive Sq⁸ witness determines a binary character that annihilates
    -- both involutions and all double suspensions. No order assumption enters.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.HLevels using (isPropΠ)
    open import Cubical.Data.Fin.Base using (Fin; fzero; fone; fzero≠fone)
    open import Cubical.Data.Fin.Properties using (isSetFin)
    open import Cubical.Data.Empty using (isProp⊥)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Nat.Order using (isProp≤; ≤-refl)
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.HITs.Sn.Base using (S₊∙)
    open import Cubical.HITs.Susp.Base using (suspFun∙)
    open import Cubical.HITs.Pushout.Base using (cofib∙)
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.PropositionalTruncation as PT
    open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
    open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
    open import StemThree.QuaternionicSuspension using (literal-is-pointed)
    import HopfInvariantOne.Geometry.SuspendedSqWitness as W
    import HopfInvariantOne.Geometry.IteratedTopSquare as Iter
    import StemSeven.SquareObservations as First
    import StemSeven.DoubleObstruction as Double
    import StemSeven.LiftCharacter as L

    import StemSeven.SquareVanishing as Van
    import StemSeven.SqEight as Sq
    open import StemSeven.Projection using (Projection; SphereFibre; G; D₇)
    open import StemSeven.DetectorAPI public

    private
      zero-by-contradiction : (i : Fin 2) → ¬ ¬ (i ≡ fzero) → i ≡ fzero
      zero-by-contradiction = ℤ/2-elim (λ _ → refl)
        (λ contra → Cubical.Data.Empty.rec (contra (λ p → fzero≠fone (sym p))))

      E = suspMapπ'Hom {A = S₊∙ 8} 14
      E₀ = suspMapπ'Hom {A = S₊∙ 7} 13

    module FromSquare (h : Projection) (sq : W.Witness (cofib∙ (fst h)) 8 8 ≤-refl) where
      private
        module S = Iter.SphereMap 14 7 (fst h)
        module D = S.Square 8 8 ≤-refl sq
        top : W.Witness (cofib∙ (fst (S.pointed 0))) 9 8 (1 , refl)
        top = subst (W.Witness (cofib∙ (fst (S.pointed 0))) 9 8)
          (isProp≤ (D.bound 1) (1 , refl)) (D.persists 1)

        module At (r : First.Stage.R.RealizationData) where
          open L.At r using (read)
          module T = SquareCharacter.At r

          abstract
            at-hopf : fst read ST.∣ suspMap 14 h ∣₂ ≡ fone
            at-hopf = cong (λ f → fst read ST.∣ f ∣₂) (sym (literal-is-pointed 14 h))
              ∙ T.one (S.pointed 0) top

            twice-class : (t : S₊∙ 14 →∙ S₊∙ 7) → fst read ST.∣ suspMap 14 (suspMap 13 t) ∣₂ ≡ fzero
            twice-class t = cong (λ f → fst read ST.∣ f ∣₂)
              (cong (suspMap 14) (sym (literal-is-pointed 13 t))
                ∙ sym (literal-is-pointed 14 (suspFun∙ (fst t))))
              ∙ T.vanish (suspFun∙ (fst (suspFun∙ (fst t)))) (Van.twice (fst t))

            twice : (t : fst D₇) → fst read (fst E (fst E₀ t)) ≡ fzero
            twice = ST.elim (λ _ → isProp→isSet (isSetFin {k = 2} _ _)) twice-class

            killed-class : (f : S₊∙ 16 →∙ S₊∙ 9) → pos 2 ℤ[ G ]· ST.∣ f ∣₂ ≡ 1π' 16
              → fst read ST.∣ f ∣₂ ≡ fzero
            killed-class f null = zero-by-contradiction _ (λ nz →
              PT.rec isProp⊥ (λ w → Double.stable f w 1 refl null) (T.detects f nz))

            killed : (z : fst G) → pos 2 ℤ[ G ]· z ≡ 1π' 16 → fst read z ≡ fzero
            killed = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → isSetFin {k = 2} _ _))) killed-class

          result : Detector h
          Detector.read result = read
          Detector.at-hopf result = at-hopf
          Detector.twice-suspended result = twice
          Detector.kills-involution result = killed

      abstract
        exists : PT.∥ Detector h ∥₁
        exists = PT.map At.result First.exists

    abstract
      exists : (h : Projection) → SphereFibre h → PT.∥ Detector h ∥₁
      exists h q = FromSquare.exists h (Sq.On.witness h q)

private
  module Comparison where
    open import Cubical.Foundations.Prelude hiding (lift)
    open import Cubical.Data.Int.Base using (pos)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Relation.Nullary using (¬_)
    open import Cubical.HITs.SetTruncation using (∣_∣₂)
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
    open import StemSeven.Projection using (G; D₇; Projection; SphereFibre; module W)
    open import StemSeven.Reduction using (NoHalf; module GG)
    open import StemSeven.Parity using (double; χ; vanishes)
    open import StemSeven.Criteria using (FibreCalculation; Stem)
    import StemSeven.Criteria as C
    import StemSeven.Parity as P
    import StemSeven.BoundarySuspension as BS
    import StemSeven.EvenPart as Even
    import StemSeven.Cyclic120 as F
    open import StemThree.TwoPrimaryReadout using (multiply)

    module On (f : Projection) (s : SphereFibre f) where
      private
        module Q = C.On f s
        module B = BS.On f s
        module M = P.On f s
      open Q using (x; b; D; module DD) public

      module FromStem (e : Stem) where
        private
          module E = Even.On G D₇ e double M.mono M.doubles x
          parity-witness : T.∥ E.Witness ∥₁
          parity-witness = T.∣ χ , M.hit , vanishes ∣₁

        abstract
          fibre : FibreCalculation
          fibre = E.equivalence parity-witness

          two : ¬ pos 120 ℤ[ G ]· x ≡ GG.1g
          two = E.nonzero parity-witness

          no-half : NoHalf
          no-half w = two (Q.boundary→stable 60 (twice-killed (Q.half-down w)))
            where
            twice-killed : Q.SD.Half b → pos 60 ℤ[ D ]· b ≡ DD.1g
            twice-killed (z , p) = cong (pos 60 ℤ[ D ]·_) (sym p)
              ∙ sym (multiply D z 60 2) ∙ F.From.period D (compGroupEquiv fibre B.equivalence) z

        -- Once the abstract stem is known, only the odd-prime tests remain.
        module AtProjection
          (three : ¬ pos 80 ℤ[ G ]· x ≡ GG.1g)
          (five : ¬ pos 48 ℤ[ G ]· x ≡ GG.1g) where
          module Result = Q.Cyclic (compGroupEquiv fibre B.equivalence) no-half
          open Result.ProjectionGenerator (λ p → three (Q.boundary→stable 40 p))
            (λ p → five (Q.boundary→stable 24 p)) public

      module FromFibre (d : FibreCalculation) (nh : NoHalf) where
        open Q.Cyclic (compGroupEquiv d B.equivalence) nh public

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary.Base using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.Projection public using (Projection; SphereFibre; G; D₇; module W)
open import StemSeven.Reduction public using (NoHalf; module GG)
open import StemSeven.Criteria public using (FibreCalculation; Stem)
import StemSeven.NoHalf as Half

import StemSeven.BoundarySuspension as Boundary

import StemSeven.DoubleObstruction as Double
import StemSeven.Stable as Stable

StableStem = GroupEquiv (ℤGroup/ 240) (Stable.π₇ˢ Stable.sphere≤7)

module On (h : Projection) (s : SphereFibre h) where
  private
    module Q = Comparison.On h s
  open Q using (x; b; D; module DD) public
  open Double.On h s public using (two-nonzero; thirty-nonzero)

  -- The two-primary extension is nonsplit. This computation precedes
  -- every cardinality or cyclicity assumption.
  abstract
    no-half : NoHalf
    no-half = Half.On.conclude h s (Boundary.On.onto h s) (ParityDetector.exists h s)

    from-fibre : FibreCalculation → Stem
    from-fibre d = Q.FromFibre.equivalence d no-half

    to-fibre : Stem → FibreCalculation
    to-fibre = Q.FromStem.fibre

    from-fibre-stable : FibreCalculation → StableStem
    from-fibre-stable d = Stable.to-spectrum (from-fibre d)

    to-fibre-stable : StableStem → FibreCalculation
    to-fibre-stable e = to-fibre (Stable.from-spectrum e)

    merely-from-fibre : T.∥ FibreCalculation ∥₁ → T.∥ StableStem ∥₁
    merely-from-fibre = T.map from-fibre-stable

    merely-to-fibre : T.∥ StableStem ∥₁ → T.∥ FibreCalculation ∥₁
    merely-to-fibre = T.map to-fibre-stable

  module WithFibre (d : FibreCalculation) where
    open Q.FromFibre d no-half public using
      (generator; equivalence; at-one; period; two-primary; module ProjectionGenerator)

  module WithStem (e : Stem) where
    open Q.FromStem e public using (two; fibre)
    module Tested (three : ¬ pos 80 ℤ[ G ]· x ≡ GG.1g)
                  (five : ¬ pos 48 ℤ[ G ]· x ≡ GG.1g) where
      private module Gen = Q.FromStem.AtProjection e three five
      equivalence : Stem
      equivalence = Gen.specified
      at-one : fst (fst equivalence) (1 , tt) ≡ ∣ suspMap 14 h ∣₂
      at-one = Gen.specified-at-one

      stable : StableStem
      stable = Stable.to-spectrum equivalence
      stable-at-one : fst (fst stable) (1 , tt) ≡ Stable.stabilize h
      stable-at-one = Stable.at-one h equivalence at-one
