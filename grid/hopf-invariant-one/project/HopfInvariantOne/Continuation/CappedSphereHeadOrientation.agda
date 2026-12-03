{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.CappedSphereHeadOrientation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; +-zero; isSetℕ)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤SumRight)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; coHomFun∙; coHomHom∙)
import HopfInvariantOne.Algebra.ExteriorCoefficientTensor as Bit
import HopfInvariantOne.Algebra.MilnorBigraded as N
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.BarSphereAugmentationGrade as Grade
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.FiniteBarGeometricChainComparison as Chain
import HopfInvariantOne.Geometry.GradedReducedOperationEvaluation as Tagged
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.SixForwardBarRows as Rows
import HopfInvariantOne.Geometry.SphereFundamentalCross as Sphere
import HopfInvariantOne.Geometry.TwoWindowBarAugmentation as Aug
import HopfInvariantOne.Continuation.BarHeadSingleGenerator as Generator
import HopfInvariantOne.Continuation.CappedNativeBarRow as Cap
import HopfInvariantOne.Continuation.CappedNativeBarHead as Head
import HopfInvariantOne.Continuation.RightCapAugmentation as Bottom
import HopfInvariantOne.Continuation.RightCapReindex as Weight
import HopfInvariantOne.Continuation.SphereBarHeadOrientation as Orientation

module At (b w j k : ℕ) (room : w ≤ suc b) (small : w ≤ k) (split : k + j ≡ 7 + b)
  (range : G.Cutoffs) (tower : Six.Window.SphereTower (suc b) w room) (β : N.N j 1 .fst) where
  private
    K = 7 + b
    P = suc K
    S = Sphere.Top.S P
    module B = Bar.In range using (B; unit-leading)
    module V = Rows.Window.On b w room range tower
    module W = Aug.Window (suc b) w 4 room tower range
    module L = Chain.Window.Row (suc b) w room range (tower .fst)
    Z = PointedArrow.Cofiber W.arrow
    ε = PointedArrow.quotient W.arrow
    module T = Tagged.On S
    module U = Tagged.On Z
    module R = Cap.At range j β 0 k K w split small L.ample Z
    module H = Head.At range j β k K w split small L.ample Z
    module A = Bottom.At range j β
    module O = Orientation.At range K
    χ = G.In.At.comparison range 1 j .fst .fst β
    zeroS : (n : ℕ) → T.H n
    zeroS n = AbGroupStr.0g (coHomRedGr (suc n) ℤ/2 S .snd)
    z₀ = Generator.At.generator range
    same : A.empty .fst true ≡ z₀
    same = cong (λ q → G.In.At.Sum.basis range 0 0 q .fst true)
      (Σ≡Prop (λ _ → isSetℕ _ _) (funExt λ ()))
    g = Grade.At.equivalence range K 0
    scale : Bool → T.H K
    scale bit = Bit.Scalar.scale (coHomRedGr P ℤ/2 S) bit (Sphere.Top.generator P)
    read : (bit : Bool) → T.tag (K + 0) (g .fst .fst (A.empty .fst bit)) ≡ T.tag K (scale bit)
    read false = cong (T.tag (K + 0)) (cong (g .fst .fst) (IsGroupHom.pres1 (A.empty .snd)) ∙ IsGroupHom.pres1 (g .snd))
      ∙ cong (λ n → T.tag n (zeroS n)) (+-zero K)
    read true = cong (λ z → T.tag (K + 0) (g .fst .fst z)) same ∙ T.cast (+-zero K) (g .fst .fst z₀)
      ∙ cong (T.tag K) O.oriented
    pull : U.Total → T.Total
    pull (n , x) = T.tag n (coHomFun∙ (suc n) ε x)
  module From (choice : V.Comparison.Comparison) where
    private
      module D = V.Chosen choice
      module M = R.From D.v0
      module J = H.From D.v0
      module A₀ = W.From (choice .fst)
      module W₀ = L.In.In 0 A₀.values
      ρ = M.values
    augmented : ∀ d → d ≤ w → B.B d 1 .fst → T.H (k + d)
    augmented d b z = coHomFun∙ (suc (k + d)) ε (ρ d b .fst z)
    abstract
      oriented : (b : j ≤ w) (z : B.B j 1 .fst) →
        subst T.H split (augmented j b z) ≡ scale (χ .fst z)
      oriented b z = T.extract (sym (T.cast split (augmented j b z))
        ∙ cong pull (cong (U.tag (k + j)) (J.named b z) ∙ sym (U.cast (R.shift 0) (D.v0 0 c .fst x)))
        ∙ cong (T.tag (K + 0)) (cong (coHomFun∙ (suc (K + 0)) ε)
            (cong (λ vals → vals 0 c .fst x) D.v0-computes ∙ sym (W₀.on-unit 0 c x))
          ∙ A₀.agrees 0 c (B.unit-leading 0 0 .fst x))
        ∙ read (χ .fst z))
        where
        c : 0 ≤ w
        c = R.fits 0 b
        x : B.B 0 0 .fst
        x = A.empty .fst (χ .fst z)
      off : (d : ℕ) → ¬ d ≡ j → (b : d ≤ w) (z : B.B d 1 .fst) →
        augmented d b z ≡ zeroS (k + d)
      off = Weight.At.all j Goal above under
        where
        Goal : ℕ → Type₀
        Goal d = ¬ d ≡ j → (b : d ≤ w) (z : B.B d 1 .fst) → augmented d b z ≡ zeroS (k + d)
        above : ∀ i → Goal (i + j)
        above zero ne = Empty.rec (ne refl)
        above (suc i) ne b z = cong (coHomFun∙ _ ε) (J.higher i b z)
          ∙ IsGroupHom.pres1 (coHomHom∙ _ ε .snd)
        under : ∀ d → ¬ j ≤ d → Goal d
        under d below ne b z = cong (coHomFun∙ _ ε) (cong (λ vals → vals b .fst z) (M.values-below d below))
          ∙ IsGroupHom.pres1 (coHomHom∙ _ ε .snd)
