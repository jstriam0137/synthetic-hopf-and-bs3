{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TernaryOddSuspension where

-- A suspended operation in degree 29 is odd. It cannot be
-- decomposable: the only remaining obstruction lives on the
-- threefold join, whose reduced test has excess two.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.PropositionalTruncation as PT
open import TernaryMiddle using (module At)

private module TernaryPlaneTop where
  -- A function on a threefold join is tested by a reduced function
  -- of three variables with values in the double loop space.
  open import Cubical.Foundations.Pointed.Homogeneous
  open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; rCancel; lCancel)
  open import Cubical.Foundations.Path using (compPathl-cancel; compPath→Square)
  open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq)
  import Cubical.HITs.Join as Jn
  open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
  open import StemSeven.CoefficientSphere using (Constant)
  open import Cubical.ZCohomology.Properties using (Kn≃ΩKn+1; Kn→ΩKn+10ₖ)

  private
    module Norm (U V : Type₀) (o₀ : U) (u₀ : V) (Y : Type₀) (a : Jn.join U V → Y) where
      z = a (Jn.inr u₀)
      p : (x : U) (y : V) → a (Jn.inl x) ≡ a (Jn.inr y)
      p x y i = a (Jn.push x y i)
      L : (x : U) → a (Jn.inl x) ≡ z
      L x = p x u₀
      R' : (y : V) → a (Jn.inr y) ≡ z
      R' y = sym (p o₀ y) ∙ p o₀ u₀
      H : U → V → z ≡ z
      H x y = sym (L x) ∙ p x y ∙ R' y
      left : (y : V) → H o₀ y ≡ refl
      left y = cong (sym (L o₀) ∙_) (compPathl-cancel (p o₀ y) (L o₀)) ∙ lCancel (L o₀)
      right : (x : U) → H x u₀ ≡ refl
      right x = cong (sym (L x) ∙_) (cong (L x ∙_) (lCancel (L o₀)) ∙ sym (rUnit (L x))) ∙ lCancel (L x)
      b : Jn.join U V → Y
      b (Jn.inl x) = z
      b (Jn.inr y) = z
      b (Jn.push x y i) = H x y i
      ab : (w : Jn.join U V) → a w ≡ b w
      ab (Jn.inl x) = L x
      ab (Jn.inr y) = R' y
      ab (Jn.push x y i) = compPath→Square {p = p x y} {q = H x y} {r = L x} {s = R' y}
        (sym (compPathl-cancel (L x) (p x y ∙ R' y))) i
      abstract
        constant : ((x : U) (y : V) → H x y ≡ refl) → Constant a
        constant h = z , λ w → ab w ∙ k w
          where
          k : (w : Jn.join U V) → b w ≡ z
          k (Jn.inl _) = refl
          k (Jn.inr _) = refl
          k (Jn.push x y i) r = h x y r i

    uncut : {Y : Type₀} {a b : Y} (p : a ≡ b) (u : a ≡ a) →
      sym p ∙ u ∙ p ≡ refl → u ≡ refl
    uncut {a = a} = J (λ b p → (u : a ≡ a) → sym p ∙ u ∙ p ≡ refl → u ≡ refl)
      (λ u r → rUnit u ∙ lUnit _ ∙ r)

    conjugate : {Y : Type₀} {a b : Y} (p : a ≡ b) → sym p ∙ refl ∙ p ≡ refl
    conjugate p = cong (sym p ∙_) (sym (lUnit p)) ∙ lCancel p

  module By (Y : Type₀) (law : (z : Y) → PT.∥ At.Vanish 6 (Ω (Y , z)) ∥₁) where
    open At 6
    Top = Jn.join W A
    module Read (f : Top → Y) where
      private
        module L = Norm W A (Jn.inr refl) refl Y f using (H; constant; left; right; z)
        Z : Pointed₀
        Z = Y , L.z
        V = (A , refl) →∙ Ω Z ∙
        g : W → typ V
        g w = L.H w , L.right w
        module R = Norm A A refl refl (typ V) g using (H; constant; left; right; z)
        p : R.z ≡ pt V
        p = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt L.left)
        u : A → A → typ (Ω V)
        u x y = sym p ∙ R.H x y ∙ p
        a : A → A → A → typ (Ω (Ω Z))
        a x y w i = fst (u x y i) w

        evaluate : A → typ (Ω V) → typ (Ω (Ω Z))
        evaluate y v i = fst (v i) y
        e : X ≃ A
        e = Kn≃ΩKn+1 {n = 8}
        j₀ : j o ≡ refl
        j₀ = Kn→ΩKn+10ₖ 8

        abstract
          first : (x y : A) → a (j o) x y ≡ refl
          first x y = cong (λ z → a z x y) j₀
            ∙ cong (evaluate y) (cong (λ w → sym p ∙ w ∙ p) (R.left x) ∙ conjugate p)
          middle : (x y : A) → a x (j o) y ≡ refl
          middle x y = cong (λ z → a x z y) j₀
            ∙ cong (evaluate y) (cong (λ w → sym p ∙ w ∙ p) (R.right x) ∙ conjugate p)
          last : (x y : A) → a x y (j o) ≡ refl
          last x y = cong (a x y) j₀ ∙ (λ t i → snd (u x y i) t)

          read : At.Vanish 6 (Ω Z) → PT.∥ ((x y w : A) → a x y w ≡ refl) ∥₁
          read v = PT.map (λ r x y w → cong (a x y) (sym (secEq e w))
            ∙ cong (λ s → a x s (j (invEq e w))) (sym (secEq e y))
            ∙ cong (λ s → a s (j (invEq e y)) (j (invEq e w))) (sym (secEq e x))
            ∙ r (invEq e x) (invEq e y) (invEq e w))
            (v (λ x y w → a (j x) (j y) (j w)) (λ x y → first (j x) (j y))
              (λ x y → middle (j x) (j y)) (λ x y → last (j x) (j y)))

          inner : ((x y w : A) → a x y w ≡ refl) → Constant g
          inner q = R.constant λ x y → uncut p (R.H x y)
            (→∙Homogeneous≡Path {A∙ = A , refl} {B∙ = Ω Z} (isHomogeneousPath _ _)
              (u x y) refl (λ i r w → q x y w i r))

          outer : Constant g → Constant f
          outer (v , q) = L.constant λ x y → cong (λ w → fst w y)
            (q x ∙ sym (q (Jn.inr refl)) ∙ p)
      abstract
        trivial : PT.∥ Constant f ∥₁
        trivial = PT.rec PT.squash₁ (λ v → PT.map (λ q → outer (inner q)) (read v)) (law L.z)

open import Cubical.Foundations.HLevels
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→pres∙)
open import Cubical.Homotopy.Connected
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (-ₖ_; rCancelₖ)
open import Cubical.ZCohomology.Properties using (isConnectedKn; Kn→ΩKn+1; Kn→ΩKn+1-hom; Kn→ΩKn+10ₖ)
open import HopfInvariantOne.Geometry.GaneaJoinConnectivity using (connected-join)
open import StemSeven.ReducedPower using (ThreeLaw)
open import StemSeven.ReducedPowerLoops using (step)
open import StemSeven.LineCartan using (pointed)
open import TernaryBottomTest using (Cubic; module Over)
open import TernaryLongTest using (Comparison)
open import ReducedTripleTest using (module On; module Eight; Test)
open import TernaryCoefficientTower using (module Lower; module Coeff)
open import IntegralEightCell using (s)
open import HighFirstPower using (Z)
open import TernaryCartan using (module C; module D; module E; module F)
open import StableStems.ClassicalLow using (first)
import TernaryCartan
import TernaryPlane

private
  module A = Coeff D.next
  module G = Lower F.next using (exponent; next)
  module H = Lower G.next using (exponent)
  module U = At 6 using (A; K; Vanish; inverse)
  Y = Ω Z
  L = Ω Y

  abstract
    connected : isConnected 30 (typ Y)
    connected = isConnectedFun→isConnected 30 (isConnectedFunCancel (fst A.op) (λ _ → tt) 29
      (isConnectedFunSubtr 29 1 _ A.reduction)
      (isConnected→isConnectedFun 30 (isConnectedKn 28)))

    test : Test (coHomK-ptd 8) 8 11 s
    test M h u g p = PT.∣ Over.Given.trivial (first 5) M h u g p ∣₁

    top : U.Vanish (Ω L)
    top = On.vanish (coHomK-ptd 8) 8 11 19 28 s refl (isConnectedKn 7)
      refl refl test (Ω L) (Coeff.level G.next) H.exponent (isConnectedSubtr 26 1
        (isConnectedPath 27 (isConnectedPath 28 (isConnectedPath 29 connected _ _) _ _) _ _))

    laws : (v : typ Y) (p : v ≡ refl) → PT.∥ U.Vanish (Ω ((v ≡ refl) , p)) ∥₁
    laws v p = PT.∣ subst (λ (q : Σ[ x ∈ typ Y ] (x ≡ refl)) → U.Vanish (Ω ((fst q ≡ refl) , snd q)))
      (λ i → p (~ i) , λ j → p ((~ i) ∨ j)) top ∣₁

  module Given (e : Comparison) (φ : coHomK-ptd 10 →∙ Z)
    (zero : PT.∥ step 8 (step 9 φ) ≡ const∙ _ _ ∥₁) where
    ψ = step 9 φ
    private
      abstract
        odd : (x : coHomK 9) → fst ψ (-ₖ x) ≡ sym (fst ψ x)
        odd x = U.inverse (fst ψ x) (fst ψ (-ₖ x)) (sym (Ω→pres∙ φ (Kn→ΩKn+1 9 x) (Kn→ΩKn+1 9 (-ₖ x)))
          ∙ cong (fst (Ω→ φ)) (sym (Kn→ΩKn+1-hom 9 x (-ₖ x))
            ∙ cong (Kn→ΩKn+1 9) (rCancelₖ 9 x) ∙ Kn→ΩKn+10ₖ 9) ∙ snd (Ω→ φ))

        plane-test : U.Vanish L
        plane-test = Eight.vanish e L (isConnectedPath 28 (isConnectedPath 29 connected _ _) _ _)
          (Coeff.level F.next) G.exponent

      module P = TernaryPlane.Apply 6 Z (isConnectedSubtr 4 26 connected) D.exponent plane-test ψ odd zero

      module B = TernaryPlaneTop.By (P.y ≡ refl) (laws P.y) using (module Read)

      abstract
        cells : isConnected 30 (P.F.P.coordinates 3 (pt U.K))
        cells = isConnectedSubtr 30 6 (connected-join 27 9
          (connected-join 18 9 (connected-join 9 9 a a) a) a)
          where
          a : isConnected 9 U.A
          a = isConnectedPath 9 (isConnectedKn 8) _ _

    abstract
      vanishes : PT.∥ ψ ≡ const∙ _ _ ∥₁
      vanishes = PT.rec PT.squash₁ (λ u → PT.map (λ p → pointed ψ (const∙ _ _)
        (P.F.finish 3 30 cells (isConnectedSubtr 2 8 (isConnectedKn 8))
          (isOfHLevelPath' 30 A.level _ _) (P.F.extend 2 u p)))
        (B.Read.trivial (P.F.obstruction 2 u))) P.plane

module AtPower (e : Comparison) (h : ThreeLaw) where
  private module A₀ = TernaryCartan.Given h using (module V; vanishes)
  abstract
    vanishes : PT.∥ step 9 A₀.V.composite ≡ const∙ _ _ ∥₁
    vanishes = Given.vanishes e A₀.V.composite A₀.vanishes
