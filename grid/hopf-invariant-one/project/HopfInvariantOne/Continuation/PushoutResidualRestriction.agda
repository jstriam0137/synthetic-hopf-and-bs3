{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.PushoutResidualRestriction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.GroupoidLaws using (cong-∙∙)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isSetΠ)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM; EM→ΩEM+1)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomRed; coHomFun; coHomFun∙; 0ₕ; 0ₕ∙)
import Cubical.Cohomology.EilenbergMacLane.MayerVietoris as MV
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.PointedPushoutMapCofiber as Span
open import HopfInvariantOne.Geometry.SphereSmashProjectionNull using (Kills)
import HopfInvariantOne.Continuation.BoundedSmashRestriction as Ghost

module Along {A B C A′ B′ C′ : Pointed₀}
  (f : A →∙ B) (g : A →∙ C) (f′ : A′ →∙ B′) (g′ : A′ →∙ C′)
  (a : A →∙ A′) (b : B →∙ B′) (c : C →∙ C′)
  (l : b ∘∙ f ≡ f′ ∘∙ a) (r : c ∘∙ g ≡ g′ ∘∙ a)
  (n : ℕ) (vanish : Kills a n) where
  private
    module M = Span.Construction f g f′ g′ a b c l r
    module S = M.M.S
    module T = M.T
    module U = MV.MV ℤ/2 (typ B) (typ C) (typ A) (f .fst) (g .fst)
    module V = MV.MV ℤ/2 (typ B′) (typ C′) (typ A′) (f′ .fst) (g′ .fst)
    d = suc n

  -- Both whiskers on the pushout glue become constant because the
  -- connecting cochain takes both arms to zero.
  natural : (z : typ A′ → EM ℤ/2 n) → (x : typ S.P) →
    V.d-pre n z (M.M.map .fst x) ≡ U.d-pre n (λ y → z (a .fst y)) x
  natural z (inl x) = refl
  natural z (inr x) = refl
  natural z (push x i) j = path j i
    where
    path = cong (cong (V.d-pre n z)) (M.glue-computation x)
         ∙ cong-∙∙ (V.d-pre n z) (λ i → inl (l i .fst x))
             (push (a .fst x)) (λ i → inr (r (~ i) .fst x))
         ∙ sym (doubleCompPath-filler refl (EM→ΩEM+1 n (z (a .fst x))) refl)

  private
    constant-boundary : (k : EM ℤ/2 n) (x : typ S.P) →
      U.d-pre n (λ _ → k) x ≡ 0ₖ d
    constant-boundary k (inl x) = refl
    constant-boundary k (inr x) j = EM→ΩEM+1 n k (~ j)
    constant-boundary k (push x i) j = EM→ΩEM+1 n k (i ∧ ~ j)

    boundary-vanishes : (z : coHom n ℤ/2 (typ A′)) →
      coHomFun d (M.M.map .fst) (V.d n .fst z) ≡ 0ₕ d
    boundary-vanishes = ST.elim (λ _ → ST.isSetPathImplicit) λ z →
      PT.rec (ST.squash₂ _ _) (λ eq → cong ST.∣_∣₂
        (funExt (natural z) ∙ cong (U.d-pre n) (funExt eq)
          ∙ funExt (constant-boundary (z (pt A′)))))
        (Ghost.On.constant a n vanish z)

    forget : {X : Pointed₀} → coHomRed d ℤ/2 X → coHom d ℤ/2 (typ X)
    forget = ST.map fst

  -- The underlying map of a reduced class in the kernel of both arm
  -- restrictions is an ordinary Mayer–Vietoris boundary. Homogeneity
  -- promotes its nullhomotopy after pullback to a pointed nullhomotopy.
  residual : (u : coHomRed d ℤ/2 T.P) →
    coHomFun∙ d T.left u ≡ 0ₕ∙ d → coHomFun∙ d T.right u ≡ 0ₕ∙ d →
    coHomFun∙ d M.M.map u ≡ 0ₕ∙ d
  residual = ST.elim (λ _ → isSetΠ λ _ → isSetΠ λ _ → ST.isSetPathImplicit) λ u L R →
    PT.rec (ST.squash₂ _ _) (λ { (z , p) → pointed-null u
      (cong (coHomFun d (M.M.map .fst)) (sym p) ∙ boundary-vanishes z) })
      (V.Ker-i⊂Im-d n ST.∣ u .fst ∣₂ (λ i → forget (L i) , forget (R i)))
    where
    pointed-null : (u : T.P →∙ EM∙ ℤ/2 d) →
      coHomFun d (M.M.map .fst) ST.∣ u .fst ∣₂ ≡ 0ₕ d →
      ST.∣ u ∘∙ M.M.map ∣₂ ≡ 0ₕ∙ d
    pointed-null u p = PT.rec (ST.squash₂ _ _) (λ h →
      cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM d) h))
      (Iso.fun ST.PathIdTrunc₀Iso p)
