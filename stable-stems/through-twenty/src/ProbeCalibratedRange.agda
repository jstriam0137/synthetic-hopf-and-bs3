{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeCalibratedRange where

-- The calibrated fibre sees the same low rotations as the full
-- comparison, but has no unmarked high relation.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙; 0ₕ∙; _+ₕ∙_)
open import SuspendedProjectiveClass using (K)
open import Cubical.HITs.SetTruncation using (∣_∣₂)

private module ProbeJointKernel where
  -- The calibration kills the pullback of every degree-59 class on
  -- the target of the comparison. The first column is handled by the
  -- integral comparison; the other two by their homogeneous words.

  open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
  open import Cubical.Data.Sigma using (Σ-syntax)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Data.Bool using (false)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom)
  open import AdamsTerms using (H)
  open import ProbeCharacter using (χ; map; module B)
  open import ProbeCharacterConditions using (Projective; Second; Integral; Drops)
  open import TowerProbe using (P; G)
  open import TowerProbeComparison using (X; module I; q)
  open import ProbeComparisonEntries using (α; ν; main; iG; ic; ι) renaming (χ to letter)
  open import ProbeSecondaryClass using (Z)
  import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
  open IsGroupHom

  import ProbeJointCharacter

  open import ProbeComparisonColumns using (Y; j; l; m)
  open import ProbeComparisonEntries using (fifth; sixth)
  open import ProbeComparisonLower using (upper)
  open import ProbeComparisonBasis using (module Six; module Zero)
  import ProbeJointWords

  module On (p : χ P) (h : χ (K 51)) (i : χ I.Z) (whole : χ Z)
    (pa : Projective p) (ha : Second h) (ia : Integral i whole)
    (gen6 : Six.Basis.Generate) (gen0 : Zero.Basis.Generate) where

    private
      module J = ProbeJointCharacter.With p h i using (drops; test)
      module W = ProbeJointWords.On p h i whole pa ha ia using (c12; c4242; c642; v422; v62)
      module D = Drops {X} {J.test} (J.drops pa ha (Integral.drops {i} {whole} ia))
      module F = Exact.Functor ℤ/2 59 using (compose)
    open J public using (test)
    private
      L = map (l ∘∙ q) test
      M = map (m ∘∙ q) test
      v₂ = SqRed⁺ 51 2 ∣ ν ∣₂
      c₄ = SqRed⁺ 49 4 (SqRed⁺ 47 2 ∣ letter ∣₂)

      abstract
        read6 : fst L (SqRed⁺ 53 6 (ι 53)) ≡ false
        read6 = cong (fst test) (same ∙ cong (SqRed⁺ 53 6) fifth
          ∙ pres· (snd (SqRed⁺Hom {A = X} 53 6)) v₂ c₄)
          ∙ pres· (snd test) (SqRed⁺ 53 6 v₂) (SqRed⁺ 53 6 c₄) ∙ cong₂ B._+_ W.v62 W.c642
          where
          same : coHomFun∙ {G = ℤ/2} 59 (l ∘∙ q) (SqRed⁺ 53 6 (ι 53)) ≡ SqRed⁺ 53 6 ∣ l ∘∙ q ∣₂
          same = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl)

        read42 : fst L (SqRed⁺ 55 4 (SqRed⁺ 53 2 (ι 53))) ≡ false
        read42 = cong (fst test) (same ∙ cong (SqRed⁺ 55 4) (cong (SqRed⁺ 53 2) fifth
          ∙ pres· (snd (SqRed⁺Hom {A = X} 53 2)) v₂ c₄)
          ∙ pres· (snd (SqRed⁺Hom {A = X} 55 4)) (SqRed⁺ 53 2 v₂) (SqRed⁺ 53 2 c₄))
          ∙ pres· (snd test) (SqRed⁺ 55 4 (SqRed⁺ 53 2 v₂)) (SqRed⁺ 55 4 (SqRed⁺ 53 2 c₄))
          ∙ cong₂ B._+_ W.v422 W.c4242
          where
          same : coHomFun∙ {G = ℤ/2} 59 (l ∘∙ q) (SqRed⁺ 55 4 (SqRed⁺ 53 2 (ι 53))) ≡
            SqRed⁺ 55 4 (SqRed⁺ 53 2 ∣ l ∘∙ q ∣₂)
          same = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl)

        read51 : fst L (SqRed⁺ 54 5 (SqRed⁺ 53 1 (ι 53))) ≡ false
        read51 = cong (fst test) same ∙ D.fifth ∣ l ∘∙ q ∣₂
          where
          same : coHomFun∙ {G = ℤ/2} 59 (l ∘∙ q) (SqRed⁺ 54 5 (SqRed⁺ 53 1 (ι 53))) ≡
            SqRed⁺ 54 5 (SqRed⁺ 53 1 ∣ l ∘∙ q ∣₂)
          same = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59) refl)

        mid : (z : fst (H (K 53) 59)) → fst test (coHomFun∙ 59 q (coHomFun∙ 59 l z)) ≡ false
        mid z = cong (fst test) (F.compose q l z) ∙ Six.zero-on gen6 L
          (cong (fst L) Six.w42 ∙ read42 , cong (fst L) Six.w51 ∙ read51 ,
            cong (fst L) Six.w6 ∙ read6 , tt) z

        unit : fst M (ι 59) ≡ false
        unit = cong (fst test) (ProbeComparisonEntries.here 59 (m ∘∙ q) ∙ sixth)
          ∙ W.c12

        high : (z : fst (H (K 59) 59)) → fst test (coHomFun∙ 59 q (coHomFun∙ 59 m z)) ≡ false
        high z = cong (fst test) (F.compose q m z) ∙ Zero.zero-on gen0 M
          (cong (fst M) Zero.unit ∙ unit , tt) z

    abstract
      zero : ((t : fst (H (K 51) 59)) → fst test (coHomFun∙ 59 q (coHomFun∙ 59 j t)) ≡ false)
        → (z : fst (H Y 59)) → fst test (coHomFun∙ 59 q z) ≡ false
      zero first z = step (upper z)
        where
        b : χ Y
        b = map q test
        step : (Σ[ u ∈ fst (H (K 51) 59) ] Σ[ v ∈ fst (H (K 53) 59) ] Σ[ w ∈ fst (H (K 59) 59) ]
          z ≡ coHomFun∙ 59 j u +ₕ∙ (coHomFun∙ 59 l v +ₕ∙ coHomFun∙ 59 m w)) → fst b z ≡ false
        step (u , v , w , e) = cong (fst b) e
          ∙ pres· (snd b) (coHomFun∙ 59 j u) (coHomFun∙ 59 l v +ₕ∙ coHomFun∙ 59 m w)
          ∙ cong₂ B._+_ (first u) (pres· (snd b) (coHomFun∙ 59 l v) (coHomFun∙ 59 m w)
            ∙ cong₂ B._+_ (mid v) (high w))

private module ProbeRotationReduction where
  -- Pass the character through the last comparison fibre. The secondary
  -- class accounts for the complete defect of surjectivity in degree 53.

  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.AbGroup.Base
  open import Cubical.Data.Bool using (false)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
  open import AdamsTerms using (H; module At)
  open import ProbeCharacter using (χ; module B)
  open import ProbeCharacterConditions using (Integral; Drops)

  open IsGroupHom

  open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
  open import Cubical.Data.Sum.Base using (inl; inr)
  open import Cubical.Homotopy.Connected using (isConnected)
  open import Cubical.Algebra.Group.Morphisms using (isInjective; isSurjective)
  import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
  import FibreBoundaryNaturality as Natural
  import StableFiberPullback as LES
  import StableFiberCohomology as ExactSequence
  import ProbeSignal
  open import ProbeComparisonRanks using (Line)

  module On {X D Y : Pointed₀} (q : X →∙ Y) (u : D →∙ X)
    (d : isConnected 42 (typ D)) (c : isConnected 43 (typ Y))
    (test : χ X) (top : fst (H Y 54)) where
    f = q ∘∙ u
    V = fiber∙ f
    r : V →∙ D
    r = fst , refl
    π = u ∘∙ r
    private
      module A = LES.At 40 f d c ℤ/2 using (module Range; connected)
      module L = A.Range 52 (29 , refl) using (onto)
      module M = ExactSequence.At.Range 40 f d c ℤ/2 53 (28 , refl)
        using (module D; module High; boundary; δ; kernel)
      module E = A.Range 59 (22 , refl) using (from-target)
      module G = AbGroupStr (snd (H V 53))
      module F (k : ℕ) = Exact.Functor ℤ/2 k
      module R = ProbeSignal.Along π test using (module AtBase; Zero; additive; plus; reflect)
      module N = Natural.Over f

    connected : isConnected 42 (typ V)
    connected = A.connected

    module Given
      (onto52 : isSurjective (coHomHom∙ {G = ℤ/2} 52 u))
      (onto53 : isSurjective (coHomHom∙ {G = ℤ/2} 53 u))
      (mono53 : isInjective (coHomHom∙ {G = ℤ/2} 53 u))
      (mono54 : isInjective (coHomHom∙ {G = ℤ/2} 54 u))
      (low : isInjective (coHomHom∙ {G = ℤ/2} 53 q))
      (high : (x : fst (H Y 54)) → coHomFun∙ 54 q x ≡ 0ₕ∙ 54 → Line top x)
      (base : (x : fst (H X 59)) → coHomFun∙ 59 u x ≡ 0ₕ∙ 59 → fst test x ≡ false)
      (target : (x : fst (H Y 59)) → fst test (coHomFun∙ 59 q x) ≡ false)
      (drops : Drops X test) where

      private
        module P = R.AtBase drops using (fifth; fourth; seventh)
        module J = AbGroupStr (snd (H D 59))
        module K₀ = AbGroupStr (snd (H Y 54))
        abstract
          difference : (z : fst (H X 59)) (v : fst (H Y 59)) →
            coHomFun∙ 59 f v ≡ coHomFun∙ 59 u z → fst test z ≡ false
          difference z v e = sym (B.+IdR _) ∙ cong (fst test z B.+_) (sym (target v))
            ∙ sym (pres· (snd test) z (coHomFun∙ 59 q v))
            ∙ base (z +ₕ∙ coHomFun∙ 59 q v)
              (pres· (snd (coHomHom∙ {G = ℤ/2} 59 u)) z (coHomFun∙ 59 q v)
               ∙ cong (coHomFun∙ 59 u z J.+_) (F.compose 59 u q v ∙ e) ∙ At.red-two D 59 _)

          kernel : (z : fst (H X 59)) → coHomFun∙ 59 π z ≡ 0ₕ∙ 59 → fst test z ≡ false
          kernel z e = T.rec (B.is-set _ _) (λ { (v , t) → difference z v t })
            (E.from-target (coHomFun∙ 59 u z) (F.compose 59 r u z ∙ e))

          onto : isSurjective (coHomHom∙ {G = ℤ/2} 52 π)
          onto x = T.rec T.squash₁ (λ { (z , e) → T.map
            (λ { (v , h) → v , sym (F.compose 52 r u v) ∙ cong (coHomFun∙ 52 r) h ∙ e })
            (onto52 z) }) (L.onto (λ z e → low z (mono53 _ (F.compose 53 u q z ∙ e))) x)

          primary : (y : fst (H V 53)) → fst M.D.connecting y ≡ 0ₕ∙ 54 →
            R.Zero (SqRed⁺ 54 5 (SqRed⁺ 53 1 y))
          primary y e = T.rec T.squash₁ (λ { (v , t) → T.rec T.squash₁ (λ { (a , h) →
            subst (λ z → R.Zero (SqRed⁺ 54 5 (SqRed⁺ 53 1 z)))
              (sym (F.compose 53 r u a) ∙ cong (coHomFun∙ 53 r) h ∙ t) (P.fifth a) }) (onto53 v) })
            (M.D.kernel-connecting-image-restriction y e)

          cancel : (y z : fst (H V 53)) → N.Boundary 53 y top → N.Boundary 53 z top →
            R.Zero (SqRed⁺ 54 5 (SqRed⁺ 53 1 z)) → R.Zero (SqRed⁺ 54 5 (SqRed⁺ 53 1 y))
          cancel y z a b good = subst (λ v → R.Zero (SqRed⁺ 54 5 (SqRed⁺ 53 1 v)))
            (sym (G.+Assoc y z z) ∙ cong (y G.+_) (At.red-two V 53 z) ∙ G.+IdR y)
            (R.additive (y G.+ z) z (primary (y G.+ z)
              (pres· (snd M.D.connecting) y z
               ∙ cong₂ _+ₕ∙_ (sym a) (sym b)
               ∙ sym (pres· (snd M.High.iso) top top)
               ∙ cong M.High.pull (At.red-two Y 54 top)
               ∙ pres1 (snd M.High.iso))) good)

          fifth : (z : fst (H V 53)) → N.Boundary 53 z top →
            R.Zero (SqRed⁺ 54 5 (SqRed⁺ 53 1 z)) → (y : fst (H V 53)) →
            R.Zero (SqRed⁺ 54 5 (SqRed⁺ 53 1 y))
          fifth z h good y = T.rec T.squash₁ (λ
            { (inl e) → primary y (sym (M.boundary y) ∙ cong M.High.pull e ∙ pres1 (snd M.High.iso))
            ; (inr e) → cancel y z (cong M.High.pull (sym e) ∙ M.boundary y) h good })
            (high (fst M.δ y) (mono54 _ (F.compose 54 u q (fst M.δ y) ∙ M.kernel y)))

      abstract
        vanishes : (z : fst (H X 59)) → coHomFun∙ 59 π z ≡ 0ₕ∙ 59 → fst test z ≡ false
        vanishes = kernel

        rotates : (z : fst (H V 53)) → N.Boundary 53 z top →
          R.Zero (SqRed⁺ 54 5 (SqRed⁺ 53 1 z)) →
          (x : fst (H V 52)) (y : fst (H V 53)) →
          R.Zero (SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 52 1 x)) +ₕ∙
            (SqRed⁺ 54 5 (SqRed⁺ 53 1 y) +ₕ∙ SqRed⁺ 52 7 x))
        rotates z h good x y = T.rec T.squash₁ (λ { (u , l) → R.plus _ _
            (subst (λ v → R.Zero (SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 52 1 v)))) l (P.fourth u))
            (R.plus _ _ (fifth z h good y) (subst (λ v → R.Zero (SqRed⁺ 52 7 v)) l (P.seventh u))) })
            (onto x)

        clear : (z : fst (H V 53)) → N.Boundary 53 z top →
          R.Zero (SqRed⁺ 54 5 (SqRed⁺ 53 1 z)) →
          (t : fst (H X 59)) (x : fst (H V 52)) (y : fst (H V 53)) →
          coHomFun∙ 59 π t ≡ SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 52 1 x)) +ₕ∙
            (SqRed⁺ 54 5 (SqRed⁺ 53 1 y) +ₕ∙ SqRed⁺ 52 7 x) → fst test t ≡ false
        clear z h good t x y e = R.reflect kernel t (subst R.Zero (sym e) (rotates z h good x y))

private module ProbeSecondaryPull where
  -- Transport the universal secondary boundary and its zero reading to
  -- the actual comparison fibre through the commutative square.

  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Data.Bool using (false)
  open import Cubical.Data.Sigma using (Σ-syntax; _×_)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural)
  open import AdamsTerms using (H; module At)
  open import ProbeCharacter using (χ; module B)
  open import ProbeCharacterConditions using (Integral; Drops)

  open IsGroupHom
  open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
  open import ProbeSecondaryClass using (Z; Family; p; top) renaming (q to q₀)
  import FibreBoundaryNaturality as Natural
  import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
  import ProbeSignal

  module From {X D Y : Pointed₀} (q : X →∙ Y) (u : D →∙ X) (j : Y →∙ K 51)
    (a : X →∙ Z) (test : χ X) where
    private
      f = q ∘∙ u
      V = fiber∙ f
      r : V →∙ D
      r = fst , refl
      π = u ∘∙ r
      module N = Natural.Over f
      module W = ProbeSignal.Along π test using (Zero)
      module F = Exact.Functor ℤ/2 59 using (compose; homotopy)
    S = Σ[ z ∈ fst (H V 53) ] N.Boundary 53 z (coHomFun∙ 54 j top) ×
      W.Zero (SqRed⁺ 54 5 (SqRed⁺ 53 1 z))

    module Via (map : Natural.Map f q₀ (a ∘∙ u) j) where
      private module M = Natural.Map map using (h; projects; pulls)
      abstract
        transport-class : (s : Family) → fst test (coHomFun∙ 59 a (fst (snd s))) ≡ false → S
        transport-class (y , t , b , h) read = coHomFun∙ 53 M.h y , M.pulls 53 y top b ,
          T.∣ coHomFun∙ 59 a t , read ,
          F.compose π a t ∙ F.homotopy _ (p ∘∙ M.h) M.projects t ∙ sym (F.compose M.h p t)
          ∙ cong (coHomFun∙ 59 M.h) h ∙ SqRed⁺-natural 54 5 M.h (SqRed⁺ 53 1 y)
          ∙ cong (SqRed⁺ 54 5) (SqRed⁺-natural 53 1 M.h y) ∣₁

    abstract
      lift-secondary : T.∥ j ∘∙ q ≡ q₀ ∘∙ a ∥₁ →
        ((s : Family) → fst test (coHomFun∙ 59 a (fst (snd s))) ≡ false) → T.∥ S ∥₁
      lift-secondary eq good = T.map2 (λ e s → Via.transport-class
        (Natural.Square.natural f q₀ (a ∘∙ u) j (sym (∘∙-assoc j q u)
          ∙ cong (_∘∙ u) e ∙ ∘∙-assoc q₀ a u)) s (good s)) eq ProbeSecondaryClass.exists

open import Cubical.Data.Bool using (false)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective; isSurjective)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import AdamsTerms using (H)
open import ProbeCharacter using (χ; module B)
open import ProbeCharacterConditions using (Projective; Second; Integral)
open import ProbeComparisonBasis using (module Eight; module Six; module Zero)
open import ProbeComparisonColumns using (j; connected)
open import ProbeComparisonRange using (source; integral)
open import ProbeComparisonRanks using (Line)
open import ProbeComparisonProduct using (module Along)
open import TowerProbe using (P; G)
open import TowerProbeComparison using (X; Y; q; module I; g)
open import ProbeSecondaryClass using (Z; top)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import TowerProbeComparison
import TowerProbeEquations as E
import ProbeComparisonRange
import ProbeMiddleAxis as Middle

import ProbeJointCharacter
import ProbeJointWords
import ProbeJointLift

open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import ProbeComparisonRetract
import ProbeCalibratedSpace as Space
import ProbeCalibratedBasis
import ProbeJointChoice
import ProbeSignal
open IsGroupHom

pull : {A B : Pointed₀} (d : ℕ) → A →∙ B → AbGroupHom (H B d) (H A d)
pull = coHomHom∙ {G = ℤ/2}

module On (U₀ : Pointed₀) (p₀ : U₀ →∙ G)
  (small : isConnected 42 (typ U₀)) (middle : isConnected 46 (typ (TowerProbeComparison.From.D U₀ p₀)))
  (p : χ P) (h : χ (K 51)) (i : χ I.Z) (whole : χ Z)
  (pa : Projective p) (ha : Second h) (ia : Integral i whole)
  (gen8 : Eight.Basis.Generate) (gen6 : Six.Basis.Generate) (gen0 : Zero.Basis.Generate)
  (low : isInjective (pull 53 q))
  (high : (x : fst (H Y 54)) → coHomFun∙ 54 q x ≡ 0ₕ∙ 54 → Line (coHomFun∙ 54 j top) x)
  (t : Middle.Integral) where

  private
    module Q = Space.Using t using (module From; q)
    module V = Q.From U₀ p₀ using (W; to-X; π)
    module Transfers = ProbeComparisonRetract.Using t using (line; mono; target)
    first = ProbeCalibratedBasis.q₃
    module U (d : ℕ) (b : 2 Cubical.Data.Nat.+ d ≤ 82) = Along d b {U₀} {G} {I.Z} small source integral p₀
    module J = ProbeJointCharacter.With p h i using (drops; test)
    module W = ProbeJointWords.On p h i whole pa ha ia using (h-zero)
    module L = ProbeJointLift.On p h i whole pa ha ia gen8 t using (secondary; third-zero)
    module N = ProbeJointKernel.On p h i whole pa ha ia gen6 gen0
    module C = ProbeRotationReduction.On Q.q V.to-X (isConnectedSubtr 42 4 middle)
      ProbeJointChoice.connected J.test (coHomFun∙ 54 first top)
    module S = ProbeSecondaryPull.From Q.q V.to-X first (ProbeJointLift.axis t) J.test
      using (S; lift-secondary)
    module F = Exact.Functor ℤ/2 59

  module Given
    (onto52 : isSurjective (pull 52 p₀))
    (onto53 : isSurjective (pull 53 p₀))
    (mono53 : isInjective (pull 53 p₀))
    (mono54 : isInjective (pull 54 p₀))
    (detect : (z : fst (H G 59)) → coHomFun∙ 59 p₀ z ≡ 0ₕ∙ 59 →
      T.∥ (z ≡ 0ₕ∙ 59) ⊎ (z ≡ SqRed⁺ 55 4 E.C.h) ∥₁) where

    private
      module K₀ = U 59 (21 , refl) using (first; ker; onto)
      abstract
        base : (z : fst (H X 59)) → coHomFun∙ 59 V.to-X z ≡ 0ₕ∙ 59 → fst J.test z ≡ false
        base z e = cong (fst J.test) (K₀.first z e) ∙ T.rec (B.is-set _ _) (λ
          { (inl a) → cong (fst J.test)
              (cong (coHomFun∙ 59 g) a ∙ pres1 (snd (pull 59 g))) ∙ pres1 (snd J.test)
          ; (inr a) → cong (λ z → fst J.test (coHomFun∙ 59 g z)) a ∙ W.h-zero })
          (detect _ (K₀.ker z e))

      module R₀ = C.Given (U.onto 52 (28 , refl) onto52) (U.onto 53 (27 , refl) onto53)
        (U.mono 53 (27 , refl) mono53) (U.mono 54 (26 , refl) mono54)
        (Transfers.mono low) (Transfers.line high) base (Transfers.target {J.test} (N.zero L.third-zero)) (J.drops pa ha (Integral.drops {i} {whole} ia))
        using (rotates; vanishes)

      module Z₀ = ProbeSignal.Along V.π J.test using (Zero)
      abstract
        works : T.∥ S.S ∥₁
        works = S.lift-secondary T.∣ →∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 51) refl ∣₁ L.secondary
    abstract
      kernel : (z : fst (H X 59)) → coHomFun∙ 59 V.π z ≡ 0ₕ∙ 59 → fst J.test z ≡ false
      kernel = R₀.vanishes

      rotation : (x : fst (H V.W 52)) (y : fst (H V.W 53)) →
        Z₀.Zero (SqRed⁺ 55 4 (SqRed⁺ 53 2 (SqRed⁺ 52 1 x)) +ₕ∙
          (SqRed⁺ 54 5 (SqRed⁺ 53 1 y) +ₕ∙ SqRed⁺ 52 7 x))
      rotation x y = T.rec T.squash₁ (λ (v : S.S) → R₀.rotates (fst v) (fst (snd v)) (snd (snd v)) x y)
        works

      onto : isSurjective (pull 59 p₀) → isSurjective (pull 59 V.to-X)
      onto = K₀.onto
