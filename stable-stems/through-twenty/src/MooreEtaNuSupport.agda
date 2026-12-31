{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreEtaNuSupport where

-- For the coextension γ of ν the only relevant degrees on its cone
-- are 60, 61, 63 and 67. The statements are independent of both tracks.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_<_; <-trans; <→≢)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙; 0ₕ∙)
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import HopfInvariantOne.Geometry.InitialCoordinateParity as Parity
open import SeparatedCells using (H)
import MooreEtaCone as M
import MooreEtaNuCone as N
import BinaryCellRestriction as Cell
open IsGroupHom

Gap : Pointed₀ → ℕ → Type₀
Gap C k = (u : H k C) → u ≡ 0ₕ∙ k

module On (η : S₊∙ 61 →∙ S₊∙ 60) (r : M.At.Right η) where
  module A = M.At.Over η r using (c; module A; small)
  D = A.A.Cofiber
  bottom = A.A.quotient ∘∙ M.C.quotient
  private module B = Cell.At 61 A.c using (module Away)

  abstract
    between : (d : ℕ) → 61 < suc d → ¬ (suc d ≡ 62) → Gap D (2 + d)
    between d high miss x = B.Away.inject d miss x (M.Support.vanishes d
      (λ h → <→≢ (<-trans (0 , refl) high) (sym h))
      (λ h → <→≢ (<-trans (<-trans (0 , refl) high) (0 , refl)) (sym h)) _)

    above : (d : ℕ) → 62 < suc d → Gap D (2 + d)
    above d h = between d (<-trans (0 , refl) h) (λ q → <→≢ h (sym q))

    middle : Gap D 62
    middle x = B.Away.inject 60 (<→≢ (0 , refl)) x
      (M.Support.vanishes 60 (λ h → <→≢ (0 , refl) (sym h)) (λ h → <→≢ (1 , refl) (sym h)) _)

    detect-bottom : (x : H 60 D) → coHomFun∙ 60 bottom x ≡ 0ₕ∙ 60 → x ≡ 0ₕ∙ 60
    detect-bottom = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _)) λ f z →
      B.Away.inject 58 (<→≢ (2 , refl)) ST.∣ f ∣₂
        (Cell.At.Away.inject 59 M.two 58 (<→≢ (0 , refl)) ST.∣ f ∘∙ A.A.quotient ∣₂
          (cong ST.∣_∣₂ (∘∙-assoc f A.A.quotient M.C.quotient) ∙ z))

    decide-top : (x : H 63 D) → (¬ (¬ (x ≡ 0ₕ∙ 63))) → x ≡ 0ₕ∙ 63
    decide-top x u = T.rec (ST.squash₂ _ _) (λ { (inl z) → z ; (inr p) → Empty.rec
      (u (λ h → live (sym p ∙ h))) }) (Cell.Top.cases 60 A.c gen x live (gap _) (gap _))
      where
      module L = LES.Sequence A.c ℤ/2 62
      gen : H 63 D
      gen = fst L.connecting ST.∣ Sphere.Initial.fundamental 61 ∣₂
      gap : Gap M.C.Cofiber 63
      gap = M.Support.vanishes 61 (λ h → <→≢ (1 , refl) (sym h)) (λ h → <→≢ (2 , refl) (sym h))
      live : ¬ (gen ≡ 0ₕ∙ 63)
      live t = Parity.Sphere.fundamental-nonzero 60
        (L.connecting-injective-if-restriction-zero (λ w → cong (coHomFun∙ 62 A.c)
          (M.Support.vanishes 60 (λ h → <→≢ (0 , refl) (sym h)) (λ h → <→≢ (1 , refl) (sym h)) w)
            ∙ pres1 (snd (coHomHom∙ 62 A.c))) _ t)

  module At (ν : S₊∙ 65 →∙ S₊∙ 62) (q : N.At.Step.Right η ν r) where
    module G = N.At.Step.Over η ν r q using (c; module A; small; upper)
    C = G.A.Cofiber
    abstract
      gap : (d : ℕ) → suc d < 66 → Gap D (2 + d) → Gap C (2 + d)
      gap d low h x = Cell.At.Away.inject 65 G.c d (<→≢ low) x (h _)

      second : Gap C 62
      second = gap 60 (4 , refl) middle

      fifth : Gap C 65
      fifth = gap 63 (1 , refl) (above 63 (1 , refl))

      sixth : Gap C 66
      sixth = gap 64 (0 , refl) (above 64 (2 , refl))
