{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeJointMark where

-- One marked lift of the joint equation gives both high
-- transgressions by naturality of the Steenrod squares.

open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous; →∙Homogeneous≡)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙; _+ₕ∙_)
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)
open import TowerProbeComparison using (pair)
open import ProbeComparisonProduct using (_∧c_)
import MeasuredFibreClass as Mark
import FibreBoundaryNaturality as Natural
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact

private module ProbeJointRelation where
  -- The common source of the two remaining transgressions.
  -- Its integral coordinate is read before restricting to the chosen
  -- comparison fibre, so reductions need only agree in cohomology.

  private module F = Exact.Functor ℤ/2 55 using (compose; homotopy; identity)

  module Over (Z Y : Pointed₀) (red : Z →∙ K 55) (R : fst (H Y 55))
    (z : isHomogeneous Z) (y : isHomogeneous Y)
    (zc : isConnected 43 (typ Z)) (yc : isConnected 43 (typ Y)) where
    J = Product∙ Z Y
    h : J →∙ Z
    h = fst , refl
    j : J →∙ Y
    j = snd , refl
    b : Y →∙ J
    b = pair (const∙ _ _) (idfun∙ Y)
    t : fst (H J 55)
    t = ∣ red ∘∙ h ∣₂ +ₕ∙ coHomFun∙ 55 j R

    private module M = AbGroupStr (snd (H Y 55))
    abstract
      homogeneous : isHomogeneous J
      homogeneous (a , v) i = Product∙ (z a i) (y v i)

      connected : isConnected 43 (typ J)
      connected = zc ∧c yc

      drops : coHomFun∙ 55 b t ≡ R
      drops = IsGroupHom.pres· (snd (coHomHom∙ 55 b)) ∣ red ∘∙ h ∣₂ (coHomFun∙ 55 j R)
        ∙ cong₂ M._+_ (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 55) (funExt λ _ → snd red)))
          (F.compose b j R ∙ F.homotopy (j ∘∙ b) (idfun∙ Y) (λ _ → refl) R ∙ F.identity Y R)
        ∙ M.+IdL R

    abstract
      pull : {D : Pointed₀} (c : D →∙ Z) (m : D →∙ Y) →
        coHomFun∙ 55 (pair c m) t ≡ ∣ red ∘∙ c ∣₂ +ₕ∙ coHomFun∙ 55 m R
      pull c m = IsGroupHom.pres· (snd (coHomHom∙ 55 (pair c m))) ∣ red ∘∙ h ∣₂ (coHomFun∙ 55 j R)
        ∙ cong₂ _+ₕ∙_ (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 55) refl))
          (F.compose (pair c m) j R ∙ F.homotopy (j ∘∙ pair c m) m (λ _ → refl) R)

    module On {X : Pointed₀} (c : X →∙ Z) (q : X →∙ Y)
      (conn : isConnected 42 (typ X)) where
      u = pair c q
      L = fiber∙ u
      private module D = Mark.On u conn connected 54 (27 , refl) t using (Family; exists)

      abstract
        realize : coHomFun∙ 55 q R ≡ ∣ red ∘∙ c ∣₂ → T.∥ D.Family ∥₁
        realize e = D.exists (pull c q ∙ cong (_+ₕ∙ coHomFun∙ 55 q R) (sym e)
          ∙ At.red-two X 55 (coHomFun∙ 55 q R))

      module From (D₀ : Pointed₀) (p : D₀ →∙ X) (null : (y : typ D₀) → fst c (fst p y) ≡ pt Z) where
        f = q ∘∙ p
        private
          sq : b ∘∙ f ≡ u ∘∙ p
          sq = →∙Homogeneous≡ homogeneous (funExt λ y i → null y (~ i) , snd (fst (b ∘∙ f) y))

        square : Natural.Map f u (idfun∙ X ∘∙ p) b
        square = Natural.Square.natural f u (idfun∙ X ∘∙ p) b
          (sq ∙ cong (u ∘∙_) (sym (∘∙-idʳ p)))

private module F = Exact.Functor ℤ/2 55

open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Geometry.FiniteEMLifting using (module PointedLift)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; SqRed⁺Hom)

open import Cubical.Data.Sigma using (_×_)

Agrees : {X U Y : Pointed₀} {f : U →∙ Y} {p : U →∙ X}
  {φ : AbGroupHom (H X 59) Scalars} {k : fst (H Y 60)}
  (ψ : AbGroupHom (H (fiber∙ f) 59) Scalars) (m : Mark.Mark f p φ k) → Type
Agrees ψ m = (x : Mark.Reading.Family m) → fst ψ (Mark.Reading.point m x) ≡ Mark.Reading.bit m x

Balanced : {U Y : Pointed₀} (f : U →∙ Y) (R : fst (H Y 55))
  (ψ : AbGroupHom (H (fiber∙ f) 59) Scalars) → Type
Balanced f R ψ = T.∥ Σ[ x ∈ fst (H (fiber∙ f) 54) ] Natural.Over.Boundary f 54 x R ×
  (fst ψ (SqRed⁺ 55 4 (SqRed⁺ 54 1 x)) ≡ fst ψ (SqRed⁺ 54 5 x)) ∥₁

module On (Z Y : Pointed₀) (red : Z →∙ K 55) (R : fst (H Y 55))
  (z : isHomogeneous Z) (y : isHomogeneous Y)
  (zc : isConnected 43 (typ Z)) (yc : isConnected 43 (typ Y))
  {X : Pointed₀} (c : X →∙ Z) (q : X →∙ Y) (conn : isConnected 42 (typ X))
  (e : coHomFun∙ 55 q R ≡ ∣ red ∘∙ c ∣₂)
  (χ : AbGroupHom (H X 59) Scalars) where
  private
    module A = ProbeJointRelation.Over Z Y red R z y zc yc
    module B = A.On c q conn using (module From; realize; u)
    open A using (t; b; connected; drops)
    open B using (u)
    module D = Mark.On u conn connected 54 (27 , refl) t using (module Along; Family; p)

  module AtProbe (T₀ : Pointed₀) (test : AbGroupHom (H T₀ 54) Scalars) (v : T₀ →∙ X)
    (P : Type) (yes : T.∥ P ∥₁)
    (pick : P → u ∘∙ v ≡ const∙ _ _)
    (same : (p r : P) → pick p ≡ pick r)
    (U : Pointed₀) (p : U →∙ X) (null : (a : typ U) → fst c (fst p a) ≡ pt Z) where
    private
      module N = Natural.Over u using (square)
      module L (e : u ∘∙ v ≡ const∙ _ _) = PointedLift u v e
      module M = Mark.Read 54 test P yes (λ x → L.pointed-lift (pick x))
        (λ x w → T.∣ cong L.pointed-lift (same x w) ∣₁) using (along; functional)
      module Line = B.From U p null using (f; square)
      open Line using (f)
      module G = D.Along f p χ (idfun∙ X) b Line.square M.functional (B.realize e) using (make)
      module H₀ = Exact.Functor ℤ/2 59 using (identity)

      abstract
        uses : (a : fst (H X 54)) → fst M.functional (coHomFun∙ 54 D.p a) ≡ fst test (coHomFun∙ 54 v a)
        uses = M.along D.p v (λ x → L.lift-square (pick x))

    abstract
      five : ((a : fst (H X 54)) → fst χ (SqRed⁺ 54 5 a) ≡ fst test (coHomFun∙ 54 v a)) →
        Mark.Mark f p χ (SqRed⁺ 55 5 R)
      five reads = G.make (λ T → SqRed⁺Hom {A = T} 54 5) (SqRed⁺ 55 5 t)
        (λ x → N.square 54 5 (fst x) t (snd x))
        (SqRed⁺-natural 54 5 D.p)
        (λ a → cong (fst χ) (H₀.identity X (SqRed⁺ 54 5 a)) ∙ reads a ∙ sym (uses a))
        {κ = SqRed⁺ 55 5 R} (SqRed⁺-natural 55 5 b t ∙ cong (SqRed⁺ 55 5) drops)

      four-one : ((a : fst (H X 54)) → fst χ (SqRed⁺ 55 4 (SqRed⁺ 54 1 a)) ≡
          fst test (coHomFun∙ 54 v a)) →
        Mark.Mark f p χ (SqRed⁺ 56 4 (SqRed⁺ 55 1 R))
      four-one reads = G.make
        (λ T → compGroupHom (SqRed⁺Hom {A = T} 54 1) (SqRed⁺Hom {A = T} 55 4))
        (SqRed⁺ 56 4 (SqRed⁺ 55 1 t))
        (λ x → N.square 55 4 (SqRed⁺ 54 1 (fst x)) (SqRed⁺ 55 1 t)
          (N.square 54 1 (fst x) t (snd x)))
        (λ x → SqRed⁺-natural 55 4 D.p (SqRed⁺ 54 1 x)
          ∙ cong (SqRed⁺ 55 4) (SqRed⁺-natural 54 1 D.p x))
        (λ a → cong (fst χ) (H₀.identity X (SqRed⁺ 55 4 (SqRed⁺ 54 1 a))) ∙ reads a ∙ sym (uses a))
        {κ = SqRed⁺ 56 4 (SqRed⁺ 55 1 R)}
        (SqRed⁺-natural 56 4 b (SqRed⁺ 55 1 t)
          ∙ cong (SqRed⁺ 56 4) (SqRed⁺-natural 55 1 b t ∙ cong (SqRed⁺ 55 1) drops))

      -- The two marks are defined on one and the same family. Any
      -- extension with the prescribed readings respects their equality.
      together : (r : (a : fst (H X 54)) → fst χ (SqRed⁺ 54 5 a) ≡ fst test (coHomFun∙ 54 v a))
        (s : (a : fst (H X 54)) → fst χ (SqRed⁺ 55 4 (SqRed⁺ 54 1 a)) ≡ fst test (coHomFun∙ 54 v a))
        (ψ : AbGroupHom (H (fiber∙ f) 59) Scalars) →
        Agrees ψ (five r) → Agrees ψ (four-one s) → Balanced f R ψ
      together r s ψ a h = T.map go (B.realize e)
        where
        module Q = Natural.Map Line.square
        go : (m : D.Family) → Σ[ x ∈ fst (H (fiber∙ f) 54) ] Natural.Over.Boundary f 54 x R ×
          (fst ψ (SqRed⁺ 55 4 (SqRed⁺ 54 1 x)) ≡ fst ψ (SqRed⁺ 54 5 x))
        go (x , d) = coHomFun∙ 54 Q.h x ,
          (cong (coHomFun∙ 55 (Natural.Over.E.evaluation f)) (sym drops) ∙ Q.pulls 54 x t d) ,
          (cong (fst ψ) (sym (SqRed⁺-natural 55 4 Q.h (SqRed⁺ 54 1 x)
            ∙ cong (SqRed⁺ 55 4) (SqRed⁺-natural 54 1 Q.h x)))
            ∙ h (x , d) ∙ sym (a (x , d)) ∙ cong (fst ψ) (SqRed⁺-natural 54 5 Q.h x))
