{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TernaryCartan where

-- The twofold suspension of the composite P¹P⁴ vanishes.
-- More generally, the degree-eight cube is annihilated by
-- every pointed natural operation with target H²⁸(−;ℤ/3).

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected

private module TernaryDiagonal where
  -- For a reduced cyclic pairing of three degree-eight classes,
  -- the degree-28 diagonal at the prime three vanishes. Extend
  -- from each two-sphere face, then add all three cyclic translates.
  -- Their overlaps vanish by dimension. The pair test proves equality
  -- on the product, and on the diagonal their sum is a triple.

  open import Cubical.Foundations.Pointed.Homogeneous
  open import Cubical.Foundations.Path using (compPathl-cancel)
  import SphericalExtension

  private module TernaryPairTest where
    -- Two reduced inputs. The discrepancy on S⁸ × S⁸ extends along
    -- one coordinate by the section of restriction. Collapsing the
    -- first sphere now makes the other input a bottom-cell test.
    open import Cubical.Data.Unit using (tt)
    open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
    import Cubical.HITs.Pushout as P
    open import Cubical.ZCohomology.Properties using (isConnectedKn)
    open import HopfInvariantOne.SteenrodSource.Cubical.Homotopy.Connected using (isConnected→∙)
    open import IntegralEightCell using (s; X; K; o; conn; Coordinate)
    open import TernaryBottomTest using (Cubic; module Over; module Mapping)

    private
      Q : Pointed₀
      Q = P.Pushout (λ _ → tt) s , P.inl tt
      high : isConnected 11 (typ Q)
      high = isConnectedCofib 9 conn

    module At (e : Coordinate) (Y : Pointed₀) (h : isHomogeneous Y)
      (c : isConnected 29 (typ Y)) (l : isOfHLevel 30 (typ Y)) (t : Cubic Y) where
      module Pair (A : Pointed₀) (connected : isConnected 9 (typ A))
        (f : X → X → typ A → typ Y)
        (base : (x y : X) → f x y (pt A) ≡ pt Y)
        (left : (a : S₊ 8) (y : X) (z : typ A) → f (s a) y z ≡ pt Y)
        (right : (x : X) (b : S₊ 8) (z : typ A) → f x (s b) z ≡ pt Y) where
        private
          M = A →∙ Y ∙
          N = Q →∙ M ∙
          module E = SphericalExtension.Loops A Y h c l
          m : isHomogeneous M
          m = isHomogeneous→∙ {A∙ = A} h
          law : Cubic N
          law = Mapping.cubic Q M m (Mapping.cubic A Y h t)
          level : isOfHLevel 12 (typ N)
          level = isConnected→∙ {A = Q} {B = M} 11 11 high
            (isConnected→∙ {A = A} {B = Y} 9 21 connected l)
          module R = Over e N level law

          u : X → X → typ M
          u x y = f x y , base x y
          p : (a : S₊ 8) (y : X) → u (s a) y ≡ pt M
          p a y = →∙Homogeneous≡ h (funExt (left a y))
          q : (x : X) (b : S₊ 8) → u x (s b) ≡ pt M
          q x b = →∙Homogeneous≡ h (funExt (right x b))
          change : S₊ 8 → S₊ 8 → typ (Ω M)
          change a b = sym (p a (s b)) ∙ q (s a) b
          p′ : (a : S₊ 8) (y : X) → u (s a) y ≡ pt M
          p′ a y = p a y ∙ E.extend (change a) y
          match : (a b : S₊ 8) → q (s a) b ≡ p′ a (s b)
          match a b = sym (cong (p a (s b) ∙_) (E.β (change a) b)
            ∙ compPathl-cancel (p a (s b)) (q (s a) b))
          g : X → typ Q → typ M
          g x (P.inl _) = pt M
          g x (P.inr y) = u x y
          g x (P.push b i) = q x b (~ i)
          v : X → typ N
          v x = g x , refl

          abstract
            trivial : (a : S₊ 8) → v (s a) ≡ pt N
            trivial a = →∙Homogeneous≡ m (funExt k)
              where
              k : (z : typ Q) → g (s a) z ≡ pt M
              k (P.inl _) = refl
              k (P.inr y) = p′ a y
              k (P.push b i) = _▷_ {A = λ j → q (s a) b (~ j) ≡ pt M}
                (λ j r → q (s a) b ((~ j) ∨ r)) (match a b) i

        abstract
          vanishes : (x y : X) (z : typ A) → f x y z ≡ pt Y
          vanishes x y z = cong (λ w → fst (fst w (P.inr y)) z) (R.Given.trivial v trivial x)

      -- A trilinear rule is tested on two spherical variables.
      module Triple (f : X → X → X → typ Y)
        (first : (y z : X) → f o y z ≡ pt Y)
        (middle : (x z : X) → f x o z ≡ pt Y)
        (last : (x y : X) → f x y o ≡ pt Y)
        (ab : (a b : S₊ 8) (z : X) → f (s a) (s b) z ≡ pt Y)
        (ac : (a : S₊ 8) (y : X) (b : S₊ 8) → f (s a) y (s b) ≡ pt Y)
        (bc : (x : X) (a b : S₊ 8) → f x (s a) (s b) ≡ pt Y) where
        private
          module A = Pair (S₊∙ 8) (sphereConnected 8) (λ y z a → f (s a) y z)
            first (λ b z a → ab a b z) (λ y b a → ac a y b)
          module C = Pair (S₊∙ 8) (sphereConnected 8) (λ x y b → f x y (s b))
            last ac bc
          module B = Pair K (isConnectedKn 7) (λ x z y → f x y z) middle
            (λ a z y → A.vanishes y z a) (λ x b y → C.vanishes x y b)

        abstract
          vanishes : (x y z : X) → f x y z ≡ pt Y
          vanishes x y z = B.vanishes x z y

  open import Cubical.Foundations.GroupoidLaws
  open import Cubical.HITs.Sn using (S₊; ptSn)
  import Cubical.HITs.PropositionalTruncation as T
  open import StemSeven.JamesDimension using (section-connectivity)
  open import SyntheticGeometry.Cellular.HomotopyDimension using (sphere)
  open import TernaryBottomTest using (Cubic)
  open import IntegralEightCell using (s; X; o; Coordinate)

  module At (e : Coordinate) (Y : Pointed₀)
    (c : isConnected 29 (typ (Ω Y))) (l : isOfHLevel 30 (typ (Ω Y)))
    (t : Cubic (Ω Y)) (k : Cubic Y) where
    private
      M = typ (Ω Y)
      module E = SphericalExtension.Into 21 (Ω Y) c l
      module U = TernaryPairTest.At e (Ω Y) (isHomogeneousPath _ _) c l t

      abstract
        trivial : (f : S₊ 8 → M) → ((a : S₊ 8) → f a ≡ refl) → (x : X) → E.extend f x ≡ refl
        trivial f p x = cong (λ g → E.extend g x) (funExt p) ∙ E.zero x

        remove : (p q r : M) → q ≡ refl → r ≡ refl → p ∙ (q ∙ r) ≡ p
        remove p q r a b = cong (p ∙_) (cong₂ _∙_ a b ∙ sym (rUnit refl)) ∙ sym (rUnit _)

        adjust : (p q : M) → q ≡ p → sym p ∙ q ≡ refl
        adjust p q a = cong (sym p ∙_) a ∙ lCancel p

        conclude : (p q : M) → sym p ∙ q ≡ refl → q ≡ refl → p ≡ refl
        conclude p q a b = rUnit p ∙ cong (p ∙_) (sym a) ∙ compPathl-cancel p q ∙ b

    module Given (f : X → X → X → M)
      (base : (y z : X) → f o y z ≡ refl)
      (cycle : (x y z : X) → f x y z ≡ f y z x) where
      private
        H : S₊ 8 → S₊ 8 → S₊ 8 → Type₀
        H a b d = f (s a) (s b) (s d) ≡ refl
        Face = (a b d : S₊ 8) → H a b d

        abstract
          common : T.∥ Face ∥₁
          common = sphere 8 (λ a → (b d : S₊ 8) → H a b d) λ a →
            section-connectivity 8 (sphere 8) 9 (λ b → (d : S₊ 8) → H a b d) λ b →
            section-connectivity 8 (sphere 8) 17 (H a b) λ d →
            isConnectedSubtr 25 3 (isConnectedPath 28 c _ _)

        part : X → X → X → M
        part x y z = E.extend (λ b → E.extend (λ d → f x (s b) (s d)) z) y

        sum : X → X → X → M
        sum x y z = part x y z ∙ (part y z x ∙ part z x y)

        diff : X → X → X → M
        diff x y z = sym (f x y z) ∙ sum x y z

        abstract
          first : (y z : X) → part o y z ≡ refl
          first y z = trivial _ (λ b → trivial _ (λ d → base (s b) (s d)) z) y

          middle : (x z : X) → part x o z ≡ refl
          middle x z = trivial _ (λ d → cycle x o (s d) ∙ base (s d) x) z

          last : (x y : X) → part x y o ≡ refl
          last x y = trivial (λ b → f x (s b) o)
            (λ b → sym (cycle o x (s b)) ∙ base x (s b)) y

          a₀ : (y z : X) → diff o y z ≡ refl
          a₀ y z = adjust _ _ (remove _ _ _ (last y z) (middle z y) ∙ first y z ∙ sym (base y z))

          b₀ : (x z : X) → diff x o z ≡ refl
          b₀ x z = adjust _ _ (remove _ _ _ (first z x) (last z x) ∙ middle x z
            ∙ sym (base z x) ∙ sym (cycle x o z))

          c₀ : (x y : X) → diff x y o ≡ refl
          c₀ x y = adjust _ _ (remove _ _ _ (middle y x) (first x y) ∙ last x y
            ∙ sym (base x y) ∙ cycle o x y)

        module By (u : Face) where
          abstract
            axis : (a : S₊ 8) (y z : X) → part (s a) y z ≡ refl
            axis a y z = trivial _ (λ b → trivial _ (u a b) z) y

            ab : (a b : S₊ 8) (z : X) → diff (s a) (s b) z ≡ refl
            ab a b z = adjust _ _ (cong₂ _∙_ (axis a _ _)
              (cong (_∙ part z (s a) (s b)) (axis b _ _) ∙ sym (lUnit _))
              ∙ sym (lUnit _) ∙ cycle z (s a) (s b))

            ac : (a : S₊ 8) (y : X) (b : S₊ 8) → diff (s a) y (s b) ≡ refl
            ac a y b = adjust _ _ (cong₂ _∙_ (axis a _ _)
              (cong (part y (s b) (s a) ∙_) (axis b _ _) ∙ sym (rUnit _))
              ∙ sym (lUnit _) ∙ sym (cycle (s a) y (s b)))

            bc : (x : X) (a b : S₊ 8) → diff x (s a) (s b) ≡ refl
            bc x a b = adjust _ _ (remove _ _ _ (axis a _ _) (axis b _ _))

          module D = U.Triple diff a₀ b₀ c₀ ab ac bc
          abstract
            diagonal : (x : X) → f x x x ≡ refl
            diagonal x = conclude _ _ (D.vanishes x x x) (k (part x x x))

      abstract
        vanishes : T.∥ ((x : X) → f x x x ≡ refl) ∥₁
        vanishes = T.map By.diagonal common

open import Cubical.Data.Nat using (isSetℕ; module PlusBis)
open import Cubical.Data.Sum.Base using (inl)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (_+ₖ_; rUnitₖ; 0ₖ)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.GradedCommutativity
open import Cubical.ZCohomology.RingStructure.RingLaws using (0ₖ-⌣ₖ; assoc-⌣ₖ)
open import StemSeven.ReducedPower using (ThreeLaw)
open import StemSeven.ReducedPowerLoops using (step)
open import StemSeven.LineCartan using (pointed)
open import TernaryCoefficientTower using (module Lower; module Coeff)
open import HighFirstPower using (Z; module B)
open import IntegralEightCell using (Coordinate; X)

import TernaryAdemComposite
open PlusBis

module C = Lower B.next
module D = Lower C.next
module E = Lower D.next
module F = Lower E.next

private
  module A = Coeff E.next
  Y = Ω Z

  p : X → X → X → coHomK 24
  p x y z = x ⌣ₖ (y ⌣ₖ z)

  abstract
    connected : isConnected 29 (typ (Ω Y))
    connected = isConnectedFun→isConnected 29 (isConnectedFunCancel (fst A.op) (λ _ → tt) 28
      (isConnectedFunSubtr 28 1 _ A.reduction)
      (isConnected→isConnectedFun 29 (isConnectedKn 27)))

    exchange : (x y : X) → x ⌣ₖ y ≡ y ⌣ₖ x
    exchange x y = gradedComm'-⌣ₖ 8 8 x y ∙ -ₖ'-gen-inl-left 8 8 tt (inl tt) _
      ∙ cong (λ r → subst coHomK r (y ⌣ₖ x)) (isSetℕ _ _ (+'-comm 8 8) refl)
      ∙ transportRefl _

    cycle : (x y z : X) → p x y z ≡ p y z x
    cycle x y z = assoc-⌣ₖ 8 8 8 x y z
      ∙ cong (λ u → subst coHomK (sym (+'-assoc 8 8 8)) (u ⌣ₖ z)) (exchange x y)
      ∙ sym (assoc-⌣ₖ 8 8 8 y x z) ∙ cong (y ⌣ₖ_) (exchange x z)

module On (e : Coordinate) where
  private module U = TernaryDiagonal.At e Y connected A.level F.exponent E.exponent

  abstract
    cube-zero : (φ : coHomK-ptd 24 →∙ Ω Y) → T.∥ ((x : X) → fst φ (p x x x) ≡ refl) ∥₁
    cube-zero φ = U.Given.vanishes (λ x y z → fst φ (p x y z))
      (λ y z → cong (fst φ) (0ₖ-⌣ₖ 8 16 (y ⌣ₖ z)) ∙ snd φ)
      (λ x y z → cong (fst φ) (cycle x y z))

  module Given (h : ThreeLaw) where
    module V = TernaryAdemComposite.At h

    abstract
      vanishes : T.∥ step 8 (step 9 V.composite) ≡ const∙ _ _ ∥₁
      vanishes = T.map (λ a → pointed _ _ λ x → V.value x ∙ a x)
        (cube-zero ((λ x → fst V.first (x +ₖ x)) ,
          cong (fst V.first) (rUnitₖ 24 (0ₖ 24)) ∙ snd V.first))

open import StableStems.ClassicalLow using (first)
open On (first 5) public
