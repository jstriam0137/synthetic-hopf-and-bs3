{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.NativeVerticalCofiberTest where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous; →∙Homogeneous≡)
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.LoopPointwiseHomotopy using (map-compose)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Serre.RelativeFiberValues using (square-value)
import HopfInvariantOne.Serre.CornerArmFactors as Arm
import HopfInvariantOne.Serre.ArmFiberSquares as Arms
import HopfInvariantOne.Geometry.FiberSquareNaturality as Fiber
import HopfInvariantOne.Geometry.RelativeCofiberSquareEvaluation as Square
import HopfInvariantOne.Geometry.LayerEvaluationDuality as D
import HopfInvariantOne.Geometry.SmashHomotopyPairing as Pair
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact

module Arrow {A B C E : Pointed₀} (f : A →∙ B) (g : C →∙ E) (a : A →∙ C) (b : B →∙ E)
  (s : b ∘∙ f ≡ g ∘∙ a) where
  module N = Square.At f g a b s
  map = N.S.C.map
  fiber-map = N.S.T.on-fiber
  module In (d : ℕ) where
    private module P = Exact.Functor ℤ/2 d using (compose)
    pull = coHomFun∙ {G = ℤ/2} d map
    on-ambient : (z : coHomRed d ℤ/2 (PointedArrow.Cofiber g)) →
      coHomFun∙ d (PointedArrow.quotient f) (pull z) ≡ coHomFun∙ d b (coHomFun∙ d (PointedArrow.quotient g) z)
    on-ambient z = P.compose (PointedArrow.quotient f) map z
      ∙ cong (λ k → coHomFun∙ d k z) N.S.C.quotient-square ∙ sym (P.compose b (PointedArrow.quotient g) z)

module Short {C E H : Pointed₀} (j : E →∙ H) (k : C →∙ E) where
  h = j ∘∙ k
  module S = Arrow h j k (idfun∙ H) (∘∙-idʳ h)
  value : (x : typ (fiber∙ h)) → S.fiber-map .fst x ≡ Fiber.pre-fiber j k .fst x
  value (x , e) = square-value h j k (idfun∙ _) (∘∙-idʳ h) (x , e)
    ∙ ΣPathP (refl , sym (lUnit (e ∙ refl)) ∙ sym (rUnit e))

module Post {A B C E : Pointed₀} (p q : ℕ) (u : A ⋀∙ B →∙ C) (h : C →∙ E) where
  private module U = Pair.Universal A B p q
  on : (x : πAb p A .fst) (y : πAb q B .fst) →
    πAbMap ((2 + p) + q) h .fst (Pair.Smash.pairing p q u x y) ≡ Pair.Smash.pairing p q (h ∘∙ u) x y
  on x y = cong (πAbMap ((2 + p) + q) h .fst) (sym (U.evaluates u x y))
    ∙ sym (map-compose ((2 + p) + q) h u (U.universal x y)) ∙ U.evaluates (h ∘∙ u) x y

module At (X Y : Pointed₀) {A B : Type₀} (f : typ X → A) (g : typ Y → B) where
  private
    module C = Arm.Construction X Y f g
    module I = Arms.Construction X Y f g
    module V = I.IV
    module First = Arrow V.v C.N.k V.upper V.lower V.square

  module Along {Z₃ Z₄ Z₅ : Pointed₀} (j : Z₄ →∙ Z₃) (k : Z₅ →∙ Z₄)
    (middle : C.N.P →∙ Z₃) (top : C.N.Kar →∙ Z₅)
    (corner : middle ∘∙ C.N.k ≡ (j ∘∙ k) ∘∙ top) (hom : isHomogeneous (fiber∙ j)) where
    private
      module M = Arrow C.N.k (j ∘∙ k) top middle corner
      module D₀ = Short j k
      module L = D₀.S
      via = Fiber.pre-fiber j k ∘∙ M.fiber-map
    native = via ∘∙ C.U.L.product
    private
      lowered : L.fiber-map ∘∙ (M.fiber-map ∘∙ (First.fiber-map ∘∙ C.V.core)) ≡ native
      lowered = →∙Homogeneous≡ hom (funExt λ s →
        D₀.value _ ∙ cong (via .fst) (V.value (C.V.core .fst s) ∙ sym (C.left-value s)))
    module Test (p q : ℕ) (u : coHomRed (3 + ((2 + p) + q)) ℤ/2 (PointedArrow.Cofiber j)) where
      private
        n = (2 + p) + q
        d = 3 + n
        r = L.In.pull d u
        s = M.In.pull d r
      test = First.In.pull d s
      private
        eval = D.relative-evaluation n j u .fst
      abstract
        reads : (x : πAb p X .fst) (y : πAb q C.J.FiberG .fst) →
          D.relative-evaluation n V.v test .fst (Pair.Smash.pairing p q C.V.core x y) ≡
          eval (Pair.Smash.pairing p q native x y)
        reads x y = First.N.In.pairing n core s ∙ M.N.In.pairing n v r ∙ L.N.In.pairing n w u
          ∙ cong eval (cong (πAbMap n L.fiber-map .fst) (cong (πAbMap n M.fiber-map .fst)
            (Post.on p q C.V.core First.fiber-map x y) ∙ Post.on p q (First.fiber-map ∘∙ C.V.core) M.fiber-map x y)
            ∙ Post.on p q (M.fiber-map ∘∙ (First.fiber-map ∘∙ C.V.core)) L.fiber-map x y
            ∙ cong (λ h → Pair.Smash.pairing p q h x y) lowered)
          where
          core : πAb n (fiber∙ V.v) .fst
          core = Pair.Smash.pairing p q C.V.core x y
          v : πAb n (fiber∙ C.N.k) .fst
          v = πAbMap n First.fiber-map .fst core
          w : πAb n (fiber∙ (j ∘∙ k)) .fst
          w = πAbMap n M.fiber-map .fst v

        ambient : coHomFun∙ d (PointedArrow.quotient V.v) test ≡
          coHomFun∙ d V.lower (coHomFun∙ d middle (coHomFun∙ d (PointedArrow.quotient j) u))
        ambient = First.In.on-ambient d s
          ∙ cong (coHomFun∙ d V.lower) (M.In.on-ambient d r)
          ∙ cong (λ z → coHomFun∙ d V.lower (coHomFun∙ d middle z))
            (L.In.on-ambient d u ∙ Exact.Functor.identity ℤ/2 d _ (coHomFun∙ d (PointedArrow.quotient j) u))
