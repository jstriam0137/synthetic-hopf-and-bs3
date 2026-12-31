{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TernarySecondary where

-- Two nullhomotopies of the mod-three cube. The first uses
-- P⁴ on the class and its negative, the second the integral square.
-- Their difference is a degree-29 secondary operation.

open import Cubical.Foundations.Prelude
open import Cubical.ZCohomology.Base

private module TernaryAdem where
  -- On integral classes of degree ten the odd part of P¹ P⁴
  -- is the mod-three cup cube up to a global unit. The sign
  -- can be chosen uniformly for all spaces and all classes.

  private module TernaryMixedLive where
    -- The odd part of P¹P⁴ on integral classes in degree ten is nonzero.
    -- The product of five Euler cubes detects its class independently of the
    -- choice of the degree-three addition homotopy.

    open import Cubical.Foundations.HLevels
    open import Cubical.Data.Empty using (⊥; isProp⊥)
    import Cubical.HITs.PropositionalTruncation as T
    import Cubical.HITs.SetTruncation as S
    open import Cubical.ZCohomology.RingStructure.CupProduct
    open import StemSeven.CubeGenerator using (X; dimension; c)
    open import StemSeven.ReducedPower using (ThreeLaw)
    open import CubeCupProduct using (cube; K; split8; split6; split4; split2)
    open import FourthMixedColumns using (product)
    import FiveMixedPower
    import FiveEulerCubes
    import FourthMixed
    import HighFirstSphere as H

    abstract
      expand : (a b c d e : K) → cube (product a b c d e) ≡
        cube a ⌣ₖ cube b ⌣ₖ cube c ⌣ₖ cube d ⌣ₖ cube e
      expand a b c d e = split8 a (b ⌣ₖ c ⌣ₖ d ⌣ₖ e)
        ∙ cong (cube a ⌣ₖ_) (split6 b (c ⌣ₖ d ⌣ₖ e)
          ∙ cong (cube b ⌣ₖ_) (split4 c (d ⌣ₖ e)
            ∙ cong (cube c ⌣ₖ_) (split2 d e)))

    module At (h : ThreeLaw) where
      module A = FourthMixed.At h
      module B = FiveMixedPower.At h

      private
        module Given (f : X → K) (u : S.∣ f ∣₂ ≡ c) where
          module C = FiveEulerCubes.At f u
          module M = B.For f
          abstract
            impossible : M.Vanish → ⊥
            impossible p = C.nonzero λ x → λ { (b , c , d , e) →
              cong (fst H.D.op) (sym (expand (f x) (f b) (f c) (f d) (f e))) ∙ p x b c d e }

            exclude : A.Even → ⊥
            exclude p = T.rec isProp⊥ (λ v → T.rec isProp⊥ impossible (M.vanishes v))
              (A.forced p dimension f)

      abstract
        live : A.Even → ⊥
        live p = S.elim {B = λ x → x ≡ c → ⊥}
          (λ _ → isProp→isSet (isPropΠ λ _ → isProp⊥)) (λ f u → Given.exclude f u p) c refl

  private module TernaryOddParts where
    -- Both the odd part of a suspended-null operation and the
    -- modulo-three cup cube are odd and have trivial suspension.

    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.GroupoidLaws using (rUnit; rCancel; ∙∙lCancel; symDistr; cong₂Funct)
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.ZCohomology.GroupStructure using (0ₖ; _+ₖ_; -ₖ_; -ₖ^2; rCancelₖ)
    open import Cubical.ZCohomology.Properties using (Kn→ΩKn+1)
    open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_)
    open import Cubical.ZCohomology.RingStructure.RingLaws using (-Distₗ; -Distᵣ; 0ₖ-⌣ₖ; ⌣ₖ-0ₖ)
    open import StemSeven.LineCartan using (pointed)
    open import StemSeven.LoopCoefficient using (null-loop)
    open import StemSeven.ReducedPowerLoops using (step)
    open import CubeCupProduct using (cube)
    open import TernaryMixedReadout using (invert)
    import OddLoopProducts

    K = coHomK-ptd 10
    X = typ K
    b = pt K

    module Difference {T : Pointed₀} (f : K →∙ Ω T) where
      d : X → typ (Ω T)
      d x = fst f x ∙ sym (fst f (-ₖ x))
      op : K →∙ Ω T
      op = d , rCancel (fst f b)

      abstract
        odd : (x : X) → d (-ₖ x) ≡ sym (d x)
        odd x = cong (λ z → fst f (-ₖ x) ∙ sym (fst f z)) (-ₖ^2 x)
          ∙ sym (symDistr (fst f x) (sym (fst f (-ₖ x))))

        null : step 9 f ≡ const∙ _ _ → step 9 op ≡ const∙ _ _
        null p = pointed (step 9 op) (const∙ _ _) λ x →
          OddLoopProducts.At.correction 8 f op (λ _ → refl) (Kn→ΩKn+1 9 x)
          ∙ cong (λ g → fst g x ∙ fst g x) p ∙ sym (rUnit refl)

        even : ((x : X) → d x ≡ refl) → (x : X) → fst f x ≡ fst f (-ₖ x)
        even h x = sym (cong sym (invert (fst f x) (sym (fst f (-ₖ x))) (h x)))

    abstract
      cube-sign : (x : X) → cube (-ₖ x) ≡ -ₖ cube x
      cube-sign x = cong ((-ₖ x) ⌣ₖ_) (sym (-Distₗ 10 10 x (-ₖ x))
        ∙ cong (-ₖ_ {n = 20}) (sym (-Distᵣ 10 10 x x)) ∙ -ₖ^2 (x ⌣ₖ x))
        ∙ sym (-Distₗ 10 20 x (x ⌣ₖ x))

      loop : (p : b ≡ b) → cong (cube {n = 10}) p ≡ refl
      loop p = cong₂Funct m p p
        ∙ cong₂ _∙_ (null-loop (λ x → m x b) (0ₖ 30)
            (λ x → cong (x ⌣ₖ_) (0ₖ-⌣ₖ 10 10 b) ∙ ⌣ₖ-0ₖ 10 20 x) b p)
            (null-loop (m b) (0ₖ 30) (λ y → 0ₖ-⌣ₖ 10 20 (y ⌣ₖ y)) b p)
        ∙ sym (rUnit refl)
        where
        m : X → X → coHomK 30
        m x y = x ⌣ₖ y ⌣ₖ y

    module Cube {T : Pointed₀} (red : coHomK-ptd 30 →∙ Ω T)
      (add : (x y : coHomK 30) → fst red (x +ₖ y) ≡ fst red x ∙ fst red y) where
      g : X → typ (Ω T)
      g x = fst red (cube x)
      op : K →∙ Ω T
      op = g , cong (fst red) (0ₖ-⌣ₖ 10 20 (b ⌣ₖ b)) ∙ snd red

      abstract
        odd : (x : X) → g (-ₖ x) ≡ sym (g x)
        odd x = cong (fst red) (cube-sign x)
          ∙ invert (g x) _ (sym (add (cube x) (-ₖ cube x))
            ∙ cong (fst red) (rCancelₖ 30 (cube x)) ∙ snd red)

        null : step 9 op ≡ const∙ _ _
        null = pointed (step 9 op) (const∙ _ _) λ x →
          cong (λ u → sym (snd op) ∙∙ cong (fst red) u ∙∙ snd op) (loop (Kn→ΩKn+1 9 x))
          ∙ ∙∙lCancel (snd op)

  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.HLevels
  open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
  import Cubical.Data.Empty as Empty
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.Connected
  open import Cubical.ZCohomology.GroupStructure using (-ₖ_)
  open import StemSeven.CubeGenerator using (c)
  open import StemSeven.ReducedPower using (ThreeLaw)
  open import TernaryLongTest using (Comparison)
  open import TernaryCoefficientTower using (module Coeff)
  open import TernaryCartan using (module C; module E; module F)
  open import HighFirstPower using (W; Z)
  open TernaryOddParts using (X)
  open import FourthMixedColumns using (product)
  import FiveEulerCubes
  import HighFirstPower as H
  import ReducedTripleTest
  import TernaryAdemComposite

  import TernaryOddSuspension

  import TernaryMiddle
  import TernaryPlane
  import TernarySeparation as P

  module R = Coeff C.next
  module G = TernaryOddParts.Cube R.op C.D.add

  private
    abstract
      connected : isConnected 31 (typ Z)
      connected = isConnectedPath 31 (isConnectedPath 32 H.X.A.connected _ _) _ _

      small : isConnected 4 (typ Z)
      small = isConnectedSubtr 4 27 connected

      triple : TernaryMiddle.At.Vanish 7 (Ω Z)
      triple = ReducedTripleTest.Nine.vanish (Ω Z)
        (isConnectedPath 29 (isConnectedPath 30 connected _ _) _ _)
        (Coeff.level E.next) F.exponent

      cube-live : ((x : X) → G.g x ≡ refl) → Empty.⊥
      cube-live p = S.elim {B = λ x → x ≡ c → Empty.⊥}
        (λ _ → isProp→isSet (isPropΠ λ _ → Empty.isProp⊥))
        (λ f u → FiveEulerCubes.At.nonzero f u λ x → λ { (b , c , d , e) →
          cong (fst R.op) (sym (TernaryMixedLive.expand (f x) (f b) (f c) (f d) (f e)))
          ∙ p (product (f x) (f b) (f c) (f d) (f e)) }) c refl

      cube-plane : T.∥ P.Low G.g ∥₁
      cube-plane = TernaryPlane.Apply.plane 7 W small C.exponent triple G.op G.odd T.∣ G.null ∣₁

  module At (h : ThreeLaw) where
    module A = TernaryAdemComposite.At h
    module D = TernaryOddParts.Difference A.composite
    Relation = ((x : X) → G.g x ≡ D.d x) ⊎ ((x : X) → G.g x ≡ sym (D.d x))

    private
      abstract
        choose : P.On.Multiple W D.d G.g → Relation
        choose (inl p) = Empty.rec (TernaryMixedLive.At.live h (D.even p))
        choose (inr (inl p)) = inl λ x → sym (p x)
        choose (inr (inr p)) = inr λ x → cong sym (sym (p x))

        plane : Comparison → T.∥ P.Low D.d ∥₁
        plane e = TernaryPlane.Apply.plane 7 W small C.exponent triple D.op D.odd
          (T.map D.null (TernaryOddSuspension.AtPower.vanishes e h))

    abstract
      adem : Comparison → T.∥ Relation ∥₁
      adem e = T.rec T.squash₁ (λ p → T.rec T.squash₁
        (λ q → T.map choose (P.OnMaps.multiple D.d G.g p q cube-live)) cube-plane) (plane e)

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Truncation using (isOfHLevelTrunc)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.ZCohomology.GroupStructure using (0ₖ; -ₖ_)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
open import StemSeven.ReducedPower using (ThreeLaw; additive₃)
open import TernaryLongTest using (Comparison)
open TernaryAdem using (module At; module R; module G)
open import HighFirstPower using (Z; module On)
import ReducedFourthPower as P

K = coHomK 10
SquareZero : K → Type₀
SquareZero u = u ⌣ₖ u ≡ 0ₖ 20
Fourth : K → Type₀
Fourth u = fst P.operation u ≡ refl
Signs : K → Type₀
Signs u = Fourth u × Fourth (-ₖ u)
Data = Σ[ u ∈ K ] Signs u × SquareZero u

m : K → coHomK 20 → typ Z
m u v = fst R.op (u ⌣ₖ v)
Choice = (u : K) → Signs u → G.g u ≡ refl

abstract
  level : isOfHLevel 29 Data
  level = isOfHLevelΣ 29 (isOfHLevelPlus 17 (isOfHLevelTrunc 12))
    λ u → isOfHLevel× 29 (isOfHLevel× 29 (fourth u) (fourth (-ₖ u)))
      (isOfHLevelPlus 8 (isOfHLevelPath' 21 (isOfHLevelTrunc 22) _ _))
    where
    fourth : (u : K) → isOfHLevel 29 (Fourth u)
    fourth u = isOfHLevelPlus 2 (isOfHLevelPath' 27 (isOfHLevelPath' 28 P.R.level _ _) _ _)

  base : (u : K) → m u (0ₖ 20) ≡ refl
  base u = cong (fst R.op) (⌣ₖ-0ₖ 10 20 u) ∙ snd R.op

operation : Choice → Data → typ (Ω Z)
operation n (u , a , s) = sym (n u a) ∙ cong (m u) s ∙ base u

module By (h : ThreeLaw) where
  module A = At h
  private module H = On h

  abstract
    zero : (u : K) → Fourth u → fst A.A.composite u ≡ refl
    zero u p = cong (fst H.power) p ∙ snd H.power

    difference : (u : K) → Signs u → A.D.d u ≡ refl
    difference u (p , q) = cong₂ _∙_ (zero u p) (cong sym (zero (-ₖ u) q))
      ∙ sym (rUnit refl)

    choose : A.Relation → Choice
    choose (inl a) u p = a u ∙ difference u p
    choose (inr a) u p = a u ∙ cong sym (difference u p)

abstract
  exists : Comparison → T.∥ Choice ∥₁
  exists e = T.rec T.squash₁ (λ h → T.map (By.choose h) (At.adem h e)) additive₃
