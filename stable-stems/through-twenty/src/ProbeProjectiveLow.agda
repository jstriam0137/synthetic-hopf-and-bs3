{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeProjectiveLow where

-- The low-degree information needed for moving nullhomotopies.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM; isConnectedEM)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective; isInjective)
open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙; _+ₕ∙_)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; SqRed⁺Hom)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)
open import Cubical.Homotopy.Connected using (isConnected)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact

private module FibreProductCover where
  -- The additional classes after a change of the parameter can be
  -- taken to come from the parameter alone.

  private module FibreRestrictionCover where
    -- If base change preserves the kernel on the target, every class
    -- on the new fibre comes from the original fibre and the new base.
    open IsGroupHom

    import StableFiberPullback as Pull
    import StableFiberCohomology as ExactSequence
    import FibreBoundaryNaturality as Natural

    module Along {A B C : Pointed₀} (n d : ℕ) (f : A →∙ B) (u : C →∙ A)
        (a : isConnected (2 + n) (typ A)) (b : isConnected (3 + n) (typ B))
        (c : isConnected (2 + n) (typ C)) (bound : suc d ≤ suc n + suc n) where
      module P = Pull.At n f a b ℤ/2 using (F; p)
      module Q = Pull.At n (f ∘∙ u) c b ℤ/2 using (F; p)

      module R = Natural.Map (Natural.Pull.pre f u) using (h; pulls)
      open R public using (h)
      private
        module G = AbGroupStr (snd (H Q.F d))
        module D = ExactSequence.At.Range n f a b ℤ/2 d bound using (boundary; δ; realize)
        module D′ = ExactSequence.At.Range n (f ∘∙ u) c b ℤ/2 d bound using (boundary; δ; kernel)
        module E = ExactSequence.At.Range.D n (f ∘∙ u) c b ℤ/2 d bound using (connecting; kernel-connecting-image-restriction)
        module H′ = ExactSequence.At.Range.High n (f ∘∙ u) c b ℤ/2 d bound using (iso; pull)
        abstract
          same : (z : fst (H Q.F d)) (x : fst (H P.F d)) → fst D.δ x ≡ fst D′.δ z →
            fst E.connecting (coHomFun∙ d h x +ₕ∙ z) ≡ 0ₕ∙ (suc d)
          same z x e = pres· (snd E.connecting) _ _
            ∙ cong (_+ₕ∙ fst E.connecting z) (sym (R.pulls d x (fst D.δ x) (D.boundary x))
              ∙ cong H′.pull (Exact.Functor.identity ℤ/2 (suc d) B _ ∙ e) ∙ D′.boundary z)
            ∙ At.red-two _ (suc d) _
      Result : fst (H Q.F d) → Type
      Result z = Σ[ x ∈ fst (H P.F d) ] Σ[ y ∈ fst (H C d) ]
        z ≡ coHomFun∙ d h x +ₕ∙ coHomFun∙ d Q.p y
      abstract
        cover : ((v : fst (H B (suc d))) → coHomFun∙ (suc d) (f ∘∙ u) v ≡ 0ₕ∙ (suc d) →
          coHomFun∙ (suc d) f v ≡ 0ₕ∙ (suc d)) → (z : fst (H Q.F d)) → T.∥ Result z ∥₁
        cover k z = T.rec T.squash₁ step (D.realize (fst D′.δ z) (k _ (D′.kernel z)))
          where
          step : Σ[ x ∈ fst (H P.F d) ] (fst D.δ x ≡ fst D′.δ z) → T.∥ Result z ∥₁
          step (x , e) = T.map (λ { (y , p) → x , y ,
              (sym (G.+IdL z) ∙ cong (G._+ z) (sym (At.red-two Q.F d (coHomFun∙ d h x)))
                ∙ sym (G.+Assoc _ _ _) ∙ cong (G._+_ (coHomFun∙ d h x)) (sym p)) })
            (E.kernel-connecting-image-restriction _ (same z x e))

  open IsGroupHom

  open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
  open import ProbeComparisonProduct using (_∧c_)
  import ProbeComparisonProduct

  module Over (d : ℕ) (bound : 2 + d ≤ 82) (bound′ : suc d ≤ 82)
      {U Z Y T₀ : Pointed₀} (f : Product∙ U Z →∙ Y) (a : T₀ →∙ Z)
      (small : isConnected 42 (typ U)) (other : isConnected 42 (typ Z))
      (top : isConnected 43 (typ Y)) (test-base : isConnected 42 (typ T₀)) where
    W = fiber∙ f
    r : W →∙ Product∙ U Z
    r = fst , refl
    module S = ProbeComparisonProduct.Split d bound {U} {Z} small other using (D; p)
    X = Product∙ U T₀
    u : X →∙ S.D
    fst u x = fst x , fst a (snd x)
    snd u i = pt U , snd a i
    module Pull = FibreRestrictionCover.Along 40 d f u
      (small ∧c other) top (small ∧c test-base) bound′ using (h; cover)
    module B = AbGroupStr (snd Scalars)
    W′ = fiber∙ (f ∘∙ u)
    restrict : W′ →∙ W
    restrict = Pull.h

    r′ : W′ →∙ X
    r′ = fst , refl
    module S′ = ProbeComparisonProduct.Split d bound {U} {T₀} small test-base
      using (combine; l; p; q; r)
    right′ = S′.q ∘∙ r′
    Result : fst (H W′ d) → Type
    Result x = Σ[ z ∈ fst (H W d) ] Σ[ t ∈ fst (H T₀ d) ]
      x ≡ coHomFun∙ d restrict z +ₕ∙ coHomFun∙ d right′ t
    private
      module F = Exact.Functor ℤ/2 d using (compose; homotopy)
      module A = AbGroupStr (snd (H W′ d))
      abstract
        base : (z : fst (H X d)) → coHomFun∙ d r′ z ≡
          coHomFun∙ d restrict (coHomFun∙ d (S.p ∘∙ r) (coHomFun∙ d S′.l z)) +ₕ∙
            coHomFun∙ d right′ (coHomFun∙ d S′.r z)
        base z = cong (coHomFun∙ d r′) (S′.combine z)
          ∙ pres· (snd (coHomHom∙ d r′)) _ _
          ∙ cong₂ A._+_ (F.compose r′ S′.p x ∙ F.homotopy _ ((S.p ∘∙ r) ∘∙ restrict) (λ _ → refl) x
            ∙ sym (F.compose restrict (S.p ∘∙ r) x)) (F.compose r′ S′.q y)
          where
          x : fst (H U d)
          x = coHomFun∙ d S′.l z
          y : fst (H T₀ d)
          y = coHomFun∙ d S′.r z

    abstract
      cover : ((v : fst (H Y (suc d))) → coHomFun∙ (suc d) (f ∘∙ u) v ≡ 0ₕ∙ (suc d) →
        coHomFun∙ (suc d) f v ≡ 0ₕ∙ (suc d)) → (z : fst (H W′ d)) → T.∥ Result z ∥₁
      cover k z = T.map (λ { (x , y , p) →
        (x +ₕ∙ coHomFun∙ d (S.p ∘∙ r) (coHomFun∙ d S′.l y)) , coHomFun∙ d S′.r y ,
        (p ∙ cong (coHomFun∙ d restrict x +ₕ∙_) (base y) ∙ A.+Assoc _ _ _
          ∙ cong (A._+ coHomFun∙ d right′ (coHomFun∙ d S′.r y)) (sym (pres· (snd (coHomHom∙ d restrict)) _ _))) })
        (Pull.cover k z)

private module ProbeProjectiveBoundary where
  -- The low relations are detected on the two ordinary axes. Thus
  -- changing the integral parameter introduces no new boundary classes.
  open IsGroupHom

  open import HopfInvariantOne.Geometry.ProductCohomologyRange using (left-inclusion)
  open import ChosenProbe using (c; reads)
  open import PointwiseProbeNull using (module P)
  import ProbeCalibratedSpace
  import ProbeChosenIntegral
  open import TowerProbeTests using (module FirstTest)
  open import TowerProbeComparison using (module I)
  import ProbeComparisonProduct
  import ProbeComparisonRange as Range
  import ProbePlusComparison
  import ProbeComparisonProduct
  import ProbeFirstMonomial
  import ProbeJointChoice
  import TowerProbeComparison as Base
  import FibreProductCharacter

  open P using (U⁺; project)
  module A = ProbeCalibratedSpace.Using.From ProbeChosenIntegral.chosen U⁺ project using (W; f; π; r; to-X)
  open A using (W; f; π; r)

  module Q = ProbePlusComparison.On (c , reads) using (module At; base)
  a : FirstTest.X →∙ I.Z
  a = fst ProbeFirstMonomial.pair
  module L = FibreProductCharacter.Over {U⁺} {I.Z} f a Q.base Range.integral
    ProbeJointChoice.connected (Range.pair 39) using (u; X; W′; restrict; module S; module At-test)
  open L public using (X; u; W′; restrict)

  open import ProbeComparisonEntries using (iG; misses; r-column; v-column)
  open import ProbeCalibratedBasis using (Y; top)
  open import TowerProbe using (G; iv; ir)
  open import SingleEMBasis using (module Window)
  open import Cubical.Data.Sum.Base using (inl; inr)
  import ProbeComparisonLow
  import ProbeAdem
  import TowerProbeLowWords as Low
  import TowerProbeBaseKernel
  import ProbeR43Letters
  import ProbeBeforeSeven as Pre

  private
    module J = ProbeComparisonLow.With (Window.generate 50 2 (48 , refl)) (Window.generate 50 3 (47 , refl))
      (Window.generate 52 1 (51 , refl)) (Window.generate 52 0 (52 , refl))
      Low.r53 Low.r54 Low.v53 Low.v54 (ProbeAdem.Front.first (K 48) Low.u48)
      (Base.q ∘∙ iG) ir iv
      (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 51) refl) ∙ misses)
      (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 53) refl) ∙ v-column)
      (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 51) refl) ∙ r-column) using (mono; kernel)
    module K₀ = TowerProbeBaseKernel.From (c , reads) using (mono53; mono54)
    module Actual = ProbeCalibratedSpace.Using ProbeChosenIntegral.chosen using (q; original)
    pr : Base.Y →∙ Y
    pr = (λ s → fst s , fst (snd s) , fst (snd (snd s))) , refl
    l = left-inclusion U⁺ FirstTest.X

    module AtDegree (n : ℕ) (mono : isInjective (coHomHom∙ {G = ℤ/2} n project)) where
      module F = Exact.Functor ℤ/2 n using (compose; homotopy)
      abstract
        same : (x : fst (H Y n)) → coHomFun∙ n Actual.q x ≡
          coHomFun∙ n Base.q (coHomFun∙ n pr x)
        same x = T.rec (squash₂ (coHomFun∙ n Actual.q x) (coHomFun∙ n Pre.q x))
          (λ j → cong (λ z → coHomFun∙ n z x) j) Actual.original
          ∙ F.homotopy Pre.q (pr ∘∙ Base.q) (λ _ → refl) x ∙ sym (F.compose Base.q pr x)

        feed : (x : fst (H Y n)) → coHomFun∙ n f x ≡
          coHomFun∙ n A.to-X (coHomFun∙ n Base.q (coHomFun∙ n pr x))
        feed x = sym (F.compose A.to-X Actual.q x) ∙ cong (coHomFun∙ n A.to-X) (same x)

        down : (x : fst (H Base.X n)) →
          coHomFun∙ n project (coHomFun∙ n iG x) ≡
          coHomFun∙ n l (coHomFun∙ n u (coHomFun∙ n A.to-X x))
        down x = F.compose project iG x
          ∙ F.homotopy (iG ∘∙ project) (A.to-X ∘∙ (u ∘∙ l))
            (λ t i → fst project t , snd a (~ i)) x
          ∙ sym (F.compose (u ∘∙ l) A.to-X x)
          ∙ sym (F.compose l u (coHomFun∙ n A.to-X x))

        axis : (x : fst (H Y n)) → coHomFun∙ n (f ∘∙ u) x ≡ 0ₕ∙ n →
          coHomFun∙ n (Base.q ∘∙ iG) (coHomFun∙ n pr x) ≡ 0ₕ∙ n
        axis x e = sym (F.compose iG Base.q (coHomFun∙ n pr x)) ∙ mono _
          (down (coHomFun∙ n Base.q (coHomFun∙ n pr x)) ∙ cong (coHomFun∙ n l)
            (cong (coHomFun∙ n u) (sym (feed x)) ∙ F.compose u f x ∙ e)
            ∙ pres1 (snd (coHomHom∙ n l)))

        pull-back : (x : fst (H Y n)) → coHomFun∙ n Base.q (coHomFun∙ n pr x) ≡ 0ₕ∙ n →
          coHomFun∙ n f x ≡ 0ₕ∙ n
        pull-back x e = feed x ∙ cong (coHomFun∙ n A.to-X) e ∙ pres1 (snd (coHomHom∙ n A.to-X))
    module B₃ = AtDegree 53 (Q.At.inject 53 7 refl (28 , refl) K₀.mono53) using (axis; pull-back)
    module B₄ = AtDegree 54 (Q.At.inject 54 6 refl (27 , refl) K₀.mono54) using (axis; pull-back; same)
    abstract
      drop : coHomFun∙ 54 Base.q (coHomFun∙ 54 pr top) ≡ 0ₕ∙ 54
      drop = sym (B₄.same top) ∙ ProbeR43Letters.drop

  abstract
    at53 : (x : fst (H Y 53)) → coHomFun∙ 53 (f ∘∙ u) x ≡ 0ₕ∙ 53 → coHomFun∙ 53 f x ≡ 0ₕ∙ 53
    at53 x e = B₃.pull-back x (cong (coHomFun∙ 53 Base.q) (J.mono _ (B₃.axis x e))
      ∙ pres1 (snd (coHomHom∙ 53 Base.q)))
    at54 : (x : fst (H Y 54)) → coHomFun∙ 54 (f ∘∙ u) x ≡ 0ₕ∙ 54 → coHomFun∙ 54 f x ≡ 0ₕ∙ 54
    at54 x e = B₄.pull-back x (T.rec (squash₂ (coHomFun∙ 54 Base.q (coHomFun∙ 54 pr x)) (0ₕ∙ 54)) (λ
      { (inl p) → cong (coHomFun∙ 54 Base.q) p ∙ pres1 (snd (coHomHom∙ 54 Base.q))
      ; (inr p) → cong (coHomFun∙ 54 Base.q) p ∙ cong (coHomFun∙ 54 Base.q)
        (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 54) refl)) ∙ drop })
      (J.kernel _ (B₄.axis x e)))

import Cubical.HITs.SetTruncation as ST
open IsGroupHom

open import ChosenProbe using (c; reads)
open import PointwiseProbeNull using (module P)
import ProbeCalibratedSpace
import ProbeChosenIntegral
open import TowerProbeTests using (module FirstTest)
open import TowerProbeComparison using (module I)
import ProbeComparisonProduct
import ProbeComparisonRange as Range
import ProbePlusComparison
import ProbeComparisonProduct
import ProbeJointChoice
import TowerProbeComparison as Base

open P using (U⁺; project)
module A = ProbeCalibratedSpace.Using.From ProbeChosenIntegral.chosen U⁺ project using (W; f; π; r)
open A using (W; f; r)
module T₀ = FirstTest
private module Q = ProbePlusComparison.On (c , reads) using (base)
open import ProbeProjectiveRestriction using (a; W′; restrict)
open import ProbeProjectiveSignals using (parameter)
open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
import ProjectiveOverlap
import FibreProductKernel

module D = ProbeProjectiveBoundary
import ProbeProjectiveSignals as Sig

private
  module C₂ = FibreProductCover.Over 52 (28 , refl) (29 , refl) {U⁺} {I.Z} f a
    Q.base Range.integral ProbeJointChoice.connected (Range.pair 39) using (cover; right′)
  module C₃ = FibreProductCover.Over 53 (27 , refl) (28 , refl) {U⁺} {I.Z} f a
    Q.base Range.integral ProbeJointChoice.connected (Range.pair 39) using (cover; right′)
  module K₃ = FibreProductKernel.Over 53 (27 , refl) (28 , refl) {U⁺} {I.Z} f a
    Q.base Range.integral ProbeJointChoice.connected (Range.pair 39) using (kernel; right)
  module K₄ = FibreProductKernel.Over 54 (26 , refl) (27 , refl) {U⁺} {I.Z} f a
    Q.base Range.integral ProbeJointChoice.connected (Range.pair 39) using (kernel; right)
  abstract
    gap52 : (x : fst (H T₀.X 52)) → x ≡ 0ₕ∙ 52
    gap52 = ST.elim (λ _ → ST.isSetPathImplicit) λ g → T.rec (squash₂ _ _) (cong ∣_∣₂)
      (ProjectiveOverlap.clear 39 6 (K 52) (isConnectedEM 52) (hLevelEM ℤ/2 52) g)
abstract
  gap54 : (x : fst (H T₀.X 54)) → x ≡ 0ₕ∙ 54
  gap54 = ST.elim (λ _ → ST.isSetPathImplicit) λ g → T.rec (squash₂ _ _) (cong ∣_∣₂)
    (ProjectiveOverlap.clear 39 7 (K 54) (isConnectedEM 54) (hLevelEM ℤ/2 54) g)

  cover52 : isSurjective (coHomHom∙ {G = ℤ/2} 52 restrict)
  cover52 z = T.map (λ { (v , t , p) → v , sym (p ∙ cong (coHomFun∙ 52 restrict v +ₕ∙_)
    (cong (coHomFun∙ 52 C₂.right′) (gap52 t) ∙ pres1 (snd (coHomHom∙ 52 C₂.right′)))
      ∙ AbGroupStr.+IdR (snd (H W′ 52)) _) }) (C₂.cover D.at53 z)

  cover53 : (z : fst (H W′ 53)) →
    T.∥ Σ[ v ∈ fst (H W 53) ] SqRed⁺ 53 1 z ≡ coHomFun∙ 54 restrict (SqRed⁺ 53 1 v) ∥₁
  cover53 z = T.map (λ { (v , t , p) → v ,
    (cong (SqRed⁺ 53 1) p ∙ pres· (snd (SqRed⁺Hom 53 1)) _ _
      ∙ cong₂ _+ₕ∙_ (sym (SqRed⁺-natural 53 1 restrict v))
        (sym (SqRed⁺-natural 53 1 C₃.right′ t) ∙ cong (coHomFun∙ 54 C₃.right′) (gap54 _)
          ∙ pres1 (snd (coHomHom∙ 54 C₃.right′))) ∙ AbGroupStr.+IdR (snd (H W′ 54)) _) })
    (C₃.cover D.at54 z)

  mono53 : isInjective (coHomHom∙ {G = ℤ/2} 53 restrict)
  mono53 z e = T.rec (squash₂ z (0ₕ∙ 53)) (λ { (v , p , _) →
    let t = Exact.Functor.homotopy ℤ/2 53 parameter K₃.right (λ _ → refl) v ∙ p in
    sym t ∙ cong (fst Sig.pull) (Sig.separate v (cong (coHomFun∙ 53 restrict) t ∙ e))
      ∙ pres1 (snd Sig.pull) }) (K₃.kernel z e)

  kernel54 : (z : fst (H W 54)) → coHomFun∙ 54 restrict z ≡ 0ₕ∙ 54 →
    T.∥ Σ[ v ∈ fst (H I.Z 54) ] coHomFun∙ 54 parameter v ≡ z ∥₁
  kernel54 z e = T.map (λ { (v , p , _) → v ,
    (Exact.Functor.homotopy ℤ/2 54 parameter K₄.right (λ _ → refl) v ∙ p) }) (K₄.kernel z e)
