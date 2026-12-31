{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeNinthComparison where

-- Apply the upper-track comparison to an arbitrary low observation.
-- This includes the value of the rotated degree-60 nullhomotopy.

open import Cubical.Foundations.Pointed
import Cubical.HITs.PropositionalTruncation as T
open import SuspendedProjectiveClass using (K)

private module ProbeLowerIntegral where
  -- Put the integral Bockstein and the auxiliary relation on the
  -- same footing as natural integral lifts of degree-62 classes.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
  open import Cubical.Algebra.AbGroup.Base
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.HITs.SetTruncation using (∣_∣₂)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural)
  open import AdamsTerms using (H; module At)
  open IsGroupHom

  open import SteenrodOnClasses using (first-word)
  import SphereReductionDomain
  import IntegralFirstSquare
  import IntegralModTwoSum

  module Z = SphereReductionDomain.At 61
  private
    module B = IntegralFirstSquare.Degree 59 using (reads; β)
    module Sum = IntegralModTwoSum.At 61 using (reads; sum)
    module A = At (K 61) using (module R)
    ι : fst (H (K 61) 61)
    ι = ∣ idfun∙ (K 61) ∣₂
    abstract
      reads : ∣ Z.s ∘∙ B.β ∣₂ ≡ SqRed⁺ 61 1 ι
      reads = B.reads ∙ A.R.faithful 62 _ _
        (first-word {X = K 61} {n = 61} ι ∙ sym (A.R.square 61 1 ι))

      pull : {X : Pointed₀} (f : X →∙ K 61) → ∣ Z.s ∘∙ (B.β ∘∙ f) ∣₂ ≡ SqRed⁺ 61 1 ∣ f ∣₂
      pull f = cong ∣_∣₂ (sym (∘∙-assoc Z.s B.β f)) ∙ cong (coHomFun∙ 62 f) reads
        ∙ SqRed⁺-natural 61 1 f ι ∙ cong (SqRed⁺ 61 1) (cong ∣_∣₂ (∘∙-idʳ f))

  module On (X : Pointed₀) where
    module V = AbGroupStr (snd (H X 62))
    Lifts : fst (H X 62) → Type
    Lifts x = T.∥ Σ[ h ∈ (X →∙ Z.Z) ] ∣ Z.s ∘∙ h ∣₂ ≡ x ∥₁

    abstract
      zero-lift : Lifts (0ₕ∙ 62)
      zero-lift = T.∣ const∙ X Z.Z , cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 62)
        (funExt λ _ → snd Z.s)) ∣₁

      change : {x y : fst (H X 62)} → Lifts x → x ≡ y → Lifts y
      change a p = T.map (λ { (f , e) → f , e ∙ p }) a

      sum : {x y : fst (H X 62)} → Lifts x → Lifts y → Lifts (x V.+ y)
      sum a b = T.map2 (λ { (f , e) (g , d) →
        Sum.sum f g , Sum.reads f g ∙ cong₂ V._+_ e d }) a b

      exact : (x : fst (H X 61)) → Lifts (SqRed⁺ 61 1 x)
      exact = ST.elim (λ _ → isProp→isSet T.squash₁) λ f → T.∣ B.β ∘∙ f , pull f ∣₁

  abstract
    along : {X Y : Pointed₀} (u : X →∙ Y) {y : fst (H Y 62)} →
      On.Lifts Y y → On.Lifts X (coHomFun∙ 62 u y)
    along u = T.map λ { (f , e) → f ∘∙ u ,
      cong ∣_∣₂ (sym (∘∙-assoc Z.s f u)) ∙ cong (coHomFun∙ 62 u) e }

private module ProbeLowerAll where
  -- The first Bockstein is the only integral obstruction in degree 62.

  open import Cubical.HITs.SetTruncation using (∣_∣₂)

  private module ProbeLowerAuxiliary where
    -- A closed class on the auxiliary fibre is a sum of first squares
    -- and the class with the specified integral null in the definition
    -- of the fibre.

    private module ProbeLowerAux where
      open import Cubical.Foundations.Prelude
      open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
      open ProbeLowerIntegral using (module Z; module On)
      import SphereReductionDomain
      import IntegralReductionFibre
      import MappedFibreProjection
      open import TowerProbeFibres using (V′; t; j)
      open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
      module D = SphereReductionDomain.At 62 using (Z)
      module I₀ = IntegralReductionFibre.At 60 using (e; reads; β)

      module Choice (β : K 62 →∙ D.Z) (e : Z.Z ≃∙ fiber∙ β)
          (reads : T.∥ MappedFibreProjection.At.j {X = K 62} β e ≡ Z.s ∥₁)
          {Y : Pointed₀} (q : Y →∙ K 62) (h : β ∘∙ q ≡ const∙ _ _) where
        private
          extension : Σ[ u ∈ (Y →∙ Z.Z) ] MappedFibreProjection.At.j {X = Y} β e ∘∙ u ≡ q
          extension = MappedFibreProjection.At.factors β e q h

        abstract
          chosen : Y →∙ Z.Z
          chosen = fst extension

          reduced : On.Lifts Y ∣ q ∣₂
          reduced = T.map (λ w → chosen , cong ∣_∣₂
            (cong (_∘∙ chosen) (sym w) ∙ snd extension)) reads

      abstract
        auxiliary : On.Lifts V′ (coHomFun∙ 62 j ∣ t ∣₂)
        auxiliary = Choice.reduced I₀.β I₀.e I₀.reads (t ∘∙ j)
          (constantPointed≡ _ (funExt λ x i → snd (snd x i)))

    open import Cubical.Foundations.Prelude hiding (fill)
    open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.Algebra.AbGroup.Base
    open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; 0ₕ∙)
    open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
    open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; SqRed⁺Hom)
    open import AdamsTerms using (H; module At)
    open IsGroupHom

    open import Cubical.Data.Sum.Base using (inl; inr)
    open import SteenrodCoefficient using (module Window)
    open import TowerProbeFibres using (V′; t; q; j; target)
    open import TowerProbeFibreReadings using (pull62)

    import ProbeLowerContraction
    import ProbeSingleBit
    import SingleEMBasis

    private
      module A = ProbeLowerIntegral.On V′
      module W = ProbeSingleBit.Over (SingleEMBasis.Window.generate 61 1 (60 , refl))
        (SingleEMBasis.Window.extend 50 12 (38 , refl))
        using (module M; module Range; a; b; cases; left; pr; read; res; right)
      module B = ProbeLowerContraction.On51 (SingleEMBasis.Window.generate 50 11 (39 , refl))
        (SingleEMBasis.Window.extend 50 11 (39 , refl))
        (SingleEMBasis.Window.extend 50 12 (38 , refl)) using (module F; fill)
      module X = AbGroupStr (snd (H (K 51) 62))
      module R = AbGroupStr (snd (H (K 51) 63))
      module V = AbGroupStr (snd (H target 63))
      module Y = AbGroupStr (snd (H (K 62) 63))
      module D = AbGroupStr (snd (H V′ 62))
      pull = coHomHom∙ {G = ℤ/2} 62 j
      Sq = SqRed⁺Hom {A = K 51} 62 1
      Lifts : fst (H target 63) → Type
      Lifts y = T.∥ Σ[ x ∈ fst (H (K 51) 62) ] (fst W.read y ≡ fst Sq x)
        × A.Lifts (fst pull x) ∥₁

      abstract
        base : Lifts V.0g
        base = T.∣ X.0g , pres1 (snd W.read) ∙ sym (pres1 (snd Sq)) ,
          A.change A.zero-lift (sym (pres1 (snd pull))) ∣₁

        first : Lifts (fst W.pr W.a)
        first = T.∣ ∣ q ∣₂ , W.left ∙ cong (fst Sq) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 62) refl)) , A.change A.zero-lift
          (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 62)
            (funExt λ y i → fst (snd y (~ i))))) ∣₁

        second : Lifts W.b
        second = T.∣ ∣ t ∣₂ , W.right ∙ cong (fst Sq) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 62) refl)) , ProbeLowerAux.auxiliary ∣₁

        plus : (a b : fst (H target 63)) → Lifts a → Lifts b → Lifts (a V.+ b)
        plus a b = T.map2 λ { (x , e , h) (y , p , u) → x X.+ y ,
          pres· (snd W.read) a b ∙ cong₂ R._+_ e p ∙ sym (pres· (snd Sq) x y) ,
          A.change (A.sum h u) (sym (pres· (snd pull) x y)) }

        small : (y : fst (H target 63)) → fst W.res y ≡ Y.0g → Lifts y
        small y p = T.rec T.squash₁ (λ where
          (inl h) → subst Lifts (sym h) base
          (inr h) → subst Lifts (sym h) second) (W.M.kernel y p)

        all : (y : fst (H target 63)) → Lifts y
        all y = T.rec T.squash₁ (λ where
          (inl p) → small y p
          (inr p) → subst Lifts (sym (V.+Assoc y a a) ∙ cong (y V.+_) (At.red-two target 63 a) ∙ V.+IdR _)
            (plus (y V.+ a) a (small (y V.+ a)
              (pres· (snd W.res) y a ∙ cong₂ Y._+_ p read ∙ At.red-two (K 62) 63 W.a)) first))
            (W.cases (fst W.res y))
          where
          a : fst (H target 63)
          a = fst W.pr W.a
          read : fst W.res a ≡ W.a
          read = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 63) refl)

        fill : (x : fst (H (K 51) 62)) → SqRed⁺ 62 1 (fst pull x) ≡ 0ₕ∙ 63 → A.Lifts (fst pull x)
        fill x p = T.rec T.squash₁ (λ { (v , t′) → T.rec T.squash₁ (λ { (y , u , d) →
          let b = x X.+ y in
          A.change (A.sum (ProbeLowerIntegral.along j (ProbeLowerIntegral.On.exact (K 51) (fst B.F.m b))) d)
            (cong (D._+ fst pull y) (cong (fst pull)
              (B.fill b (pres· (snd Sq) x y ∙ cong (fst Sq x R.+_) (sym u ∙ t′)
                ∙ At.red-two (K 51) 63 _)))
             ∙ sym (pres· (snd pull) b y)
             ∙ cong (fst pull) (sym (X.+Assoc x y y) ∙ cong (x X.+_) (At.red-two (K 51) 62 y) ∙ X.+IdR _)) })
          (all v) }) (W.Range.from-target (fst Sq x) (SqRed⁺-natural 62 1 j x ∙ p))

    abstract
      lifts : (x : fst (H V′ 62)) → SqRed⁺ 62 1 x ≡ 0ₕ∙ 63 → A.Lifts x
      lifts x p = T.rec T.squash₁ (λ { (y , r) → A.change (fill y (cong (SqRed⁺ 62 1) r ∙ p)) r }) (pull62 x)

  open import Cubical.Foundations.Prelude
  open import Cubical.Data.Nat using (ℕ; suc; zero)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Algebra.AbGroup.Base
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
  open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural)
  open import AdamsTerms using (H; module At)
  open IsGroupHom

  open import TowerProbeEquations using (module I; module C)
  open import TowerProbe using (G; P)
  open import TowerProbeFibres using (V′; U₀)
  import SingleEMBasis

  open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr; isConnectedZero; isConnectedSusp)
  open import HopfInvariantOne.Geometry.DeloopConnectivity using (connected-sigma)
  open import TowerProbe using (module L)
  import ProbeLowerContraction as Primitive

  import ProbePlusCohomology
  import ProbeClosedLift
  import ProbeHighRestriction
  import TowerProbeLines
  import RelativeFifthSquares
  import StablePrimitiveClass
  import TowerProbeRange

  R = Product∙ V′ (K 48)
  left : U₀ →∙ P
  left = fst , refl
  l : P →∙ U₀
  l = (λ y → y , pt R) , refl
  private
    module A = Primitive.On48 (SingleEMBasis.Window.generate 47 14 (33 , refl))
      (SingleEMBasis.Window.extend 47 14 (33 , refl))
      (SingleEMBasis.Window.extend 47 15 (32 , refl)) using (module F; fill)
    module N (d : ℕ) = AbGroupStr (snd (H R d))
    module M = AbGroupStr (snd (H U₀ 63))
    module F = StablePrimitiveClass.Split ℤ/2 62 50 47 {A = V′} {B = K 48}
      TowerProbeRange.S.connected (isConnectedEM 48) (35 , refl)
    abstract
      rising : (n : ℕ) → isConnected n (typ (L.U n))
      rising zero = isConnectedZero _
      rising (suc n) = isConnectedSusp n (rising n)

      connected : isConnected 42 (typ R)
      connected = connected-sigma {A = typ V′} {B = λ _ → typ (K 48)} 42
        (isConnectedSubtr 42 10 TowerProbeRange.S.connected)
        (λ _ → isConnectedSubtr 42 7 (isConnectedEM 48))

    module Z = StablePrimitiveClass.Split ℤ/2 62 41 40 {A = P} {B = R}
      (rising 43) connected (19 , refl) using (combine; l; p; q; r)

    bound : {X Y : Pointed₀} (f : X →∙ Y) (z : fst (H Y 62)) → SqRed⁺ 62 1 z ≡ 0ₕ∙ 63 →
      SqRed⁺ 62 1 (coHomFun∙ 62 f z) ≡ 0ₕ∙ 63
    bound f z q = sym (SqRed⁺-natural 62 1 f z) ∙ cong (coHomFun∙ 63 f) q ∙ pres1 (snd (coHomHom∙ 63 f))

    abstract
      at-k : (z : fst (H (K 48) 62)) → SqRed⁺ 62 1 z ≡ 0ₕ∙ 63 → ProbeLowerIntegral.On.Lifts (K 48) z
      at-k z p = ProbeLowerIntegral.On.change (K 48) (ProbeLowerIntegral.On.exact (K 48) (fst A.F.m z)) (A.fill z p)
      at-r : (z : fst (H R 62)) → SqRed⁺ 62 1 z ≡ 0ₕ∙ 63 → ProbeLowerIntegral.On.Lifts R z
      at-r z p = ProbeLowerIntegral.On.change R (ProbeLowerIntegral.On.sum R
        (ProbeLowerIntegral.along F.p (ProbeLowerAuxiliary.lifts (coHomFun∙ 62 F.l z) (bound F.l z p)))
        (ProbeLowerIntegral.along F.q (at-k (coHomFun∙ 62 F.r z) (bound F.r z p))))
        (sym (F.combine z (coHomFun∙ 62 F.l z) (coHomFun∙ 62 F.r z) refl refl))

  abstract
    base : (z : fst (H U₀ 62)) → SqRed⁺ 62 1 z ≡ 0ₕ∙ 63 → ProbeLowerIntegral.On.Lifts U₀ z
    base z p = ProbeLowerIntegral.On.change U₀ (ProbeLowerIntegral.On.sum U₀
      (ProbeLowerIntegral.along Z.p (ProbeLowerIntegral.On.change P (ProbeLowerIntegral.On.zero-lift P) (sym (TowerProbeLines.gap62 _))))
      (ProbeLowerIntegral.along Z.q (at-r (coHomFun∙ 62 Z.r z) (bound Z.r z p))))
      (sym (Z.combine z (coHomFun∙ 62 Z.l z) (coHomFun∙ 62 Z.r z) refl refl))

  module On (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ C.h) where
    open ProbePlusCohomology.On c e using (U; U⁺; d; p₀; low; injective)
    module H₀ = ProbeHighRestriction.Over c e using (pull62)
    module Closed = ProbeClosedLift.Over c e using (kernel)

    abstract
      base-lift : (x : fst (H U 62)) → SqRed⁺ 62 1 x ≡ 0ₕ∙ 63 → ProbeLowerIntegral.On.Lifts U x
      base-lift x p = T.rec T.squash₁ (λ { (z , a) → ProbeLowerIntegral.On.change U
        (ProbeLowerIntegral.along p₀ (base z (Closed.kernel (SqRed⁺ 62 1 z)
          (SqRed⁺-natural 62 1 p₀ z ∙ cong (SqRed⁺ 62 1) a ∙ p)
          (RelativeFifthSquares.On.twice U₀ z)))) a }) (H₀.pull62 x)

      integral : (x : fst (H U⁺ 62)) → SqRed⁺ 62 1 x ≡ 0ₕ∙ 63 → ProbeLowerIntegral.On.Lifts U⁺ x
      integral x p = T.rec T.squash₁ (λ { (z , a) → ProbeLowerIntegral.On.change U⁺
        (ProbeLowerIntegral.along d (base-lift z (injective (SqRed⁺ 62 1 z)
          (SqRed⁺-natural 62 1 d z ∙ cong (SqRed⁺ 62 1) a ∙ p)))) a }) (low 62 (0 , refl) x)

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import StableTower using (T₁₂)
open import AdamsTerms using (H)
open import ChosenProbe using (c; reads)
open import ProbeWideMark using (W)
import ProbePlusMeasurements

open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
import ProbeNinthLift
import ProbePlusComparison

import RelativeFifthSquares
import ProbeEighthReading
import ProbeNinthAction
import EMTrackClass
import MarkedLowStage
import FibreLiftTracks

open import ProbeContext using (U⁺; module Reading)

module Over (tower : T₁₂) where
  open ProbeContext.Over tower using (X₃; o₃; ready; presented; Realization; Y)

  open MarkedLowStage.Over X₃ o₃ using (cut; low; module C)
  open ProbeEighthReading.Over X₃ o₃ public using (Hit)
  private
    module A₀ = ProbePlusMeasurements.On c reads using (bockstein)
    abstract
      third : (x : fst (H U⁺ 60)) → fst Reading.character (SqRed⁺ 60 3 x) ≡ false
      third x = cong (fst Reading.character) (RelativeFifthSquares.On.third U⁺ x)
        ∙ A₀.bockstein (SqRed⁺ 60 2 x)
  Base = fiber∙ low
  open ProbeNinthAction.On C.F.q public using (Core)
  module Change (g g′ : U⁺ →∙ Y) (e : (x : typ U⁺) → Core (fst g x) (fst g′ x)) where
    module A (x : typ U⁺) = ProbeNinthAction.On.Along C.F.q (fst g x) (fst g′ x) (e x) using (p; p′)
    Quiet = fst Reading.character (EMTrackClass.At.On.difference ℤ/2 62 U⁺ A.p A.p′) ≡ false

  module With (v : Realization) where
    module K₀ = ProbeNinthLift.Over X₃ o₃ ready presented v
      using (module S; F; base; route; module At-map)
    open K₀ using (F; route; base)
    q = K₀.S.q
    module At (hit : Hit) (g g′ : U⁺ →∙ Y)
        (e : (x : typ U⁺) → Core (fst g x) (fst g′ x))
        (fifth : ∣ fst (v (5 , tt)) ∘∙ g′ ∣₂ ≡ 0ₕ∙ 63)
        (bit : fst Reading.character (coHomFun∙ 63 g (SqRed⁺ 61 2 ∣ fst (v (4 , tt)) ∣₂)) ≡ false)
        (bit′ : fst Reading.character (coHomFun∙ 63 g′ (SqRed⁺ 61 2 ∣ fst (v (4 , tt)) ∣₂)) ≡ false) where
      module Left = FibreLiftTracks.At q g using (Section; map; over)
      module Right = FibreLiftTracks.At q g′ using (Section; map)
      along : (x : typ U⁺) → fst cut (fst g x) ≡ fst cut (fst g′ x)
      along x = route (fst g x) (fst g′ x) (e x)
      module Test {W₀ : Pointed₀} (d : W₀ →∙ U⁺) {T : Type} (l : isOfHLevel 61 T) (target : typ W₀ → typ Base)
          (p : (x : typ W₀) → fst cut (fst g (fst d x)) ≡ target x)
          (p′ : (x : typ W₀) → fst cut (fst g′ (fst d x)) ≡ target x)
          (compare : (x : typ W₀) → PathP (λ i → along (fst d x) i ≡ target x) (p x) (p′ x))
          (quiet : Change.Quiet g g′ e)
          (read : (y : typ F) (w : typ W₀) → base y ≡ target w → T) (a : Left.Section) where
        private
          A : typ Base → Type
          A x = (w : typ W₀) → x ≡ target w → T
          level : (x : typ Base) → isOfHLevel 61 (A x)
          level x = isOfHLevelΠ 61 (λ _ → isOfHLevelΠ 61 (λ _ → l))
          module V = K₀.At-map.Given hit U⁺ (ProbePlusComparison.On.base (c , reads))
            Reading.character A₀.bockstein third (ProbeLowerAll.On.integral c reads)
            g g′ a e quiet fifth bit bit′ A level read using (Result; obtain)
        Low : Right.Section → Type
        Low b = (w : typ W₀) → read (fst (Left.map a) (fst d w)) w (p w)
          ≡ read (fst (Right.map b) (fst d w)) w (p′ w)
        High : Right.Section → Type
        High b = (x : fst (H F 63)) → fst Reading.character (coHomFun∙ 63 (Right.map b) x)
          ≡ fst Reading.character (coHomFun∙ 63 (Left.map a) x)
        Result = Σ[ b ∈ Right.Section ] Low b × High b
        abstract
          project : V.Result → Result
          project (b , s , h) = b , (λ w i → s (fst d w) i w (compare w i)) , h
          obtain : T.∥ Result ∥₁
          obtain = T.map project V.obtain
