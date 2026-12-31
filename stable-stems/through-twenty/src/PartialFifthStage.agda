{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PartialFifthStage where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)

private module FibreBoundaryExtension where
  open IsGroupHom

  -- Passing from f to b ∘ f does not lose a fibre class whose boundary
  -- is fixed by b. Correct the lifted class by an element from the base
  -- to get equality of the restrictions, including their indeterminacy.
  open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
  open import Cubical.Foundations.GroupoidLaws using (lUnit)
  open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr)
  import FiberBoundaryNaturality as Natural
  import StableFiberCohomology as LES

  module Along {X Y : Pointed₀} (f : X →∙ Y) (b : Y →∙ Y) where
    g = b ∘∙ f
    F = fiber∙ f
    G = fiber∙ g
    p : F →∙ X
    p = fst , refl
    q : G →∙ X
    q = fst , refl
    ι : F →∙ G
    fst ι x = fst x , cong (fst b) (snd x) ∙ snd b
    snd ι = refl
    square : q ∘∙ ι ≡ p
    square = ΣPathP (refl , sym (lUnit refl))

    module Range (n d : ℕ) (c : isConnected (2 + n) (typ X)) (t : isConnected (3 + n) (typ Y))
      (h : suc d ≤ suc n + suc n) (V : AbGroup ℓ-zero) where
      module A = LES.At.Range n f c t V d h using (module D; module High; boundary; kernel; δ)
      module B = LES.At.Range n g c t V d h using (module D; module High; realize; δ)
      private
        module L = AbGroupStr (snd (coHomRedGr d V F))
        module M = AbGroupStr (snd (coHomRedGr d V G))
        module N = AbGroupStr (snd (coHomRedGr (suc d) V Y))
        i = coHomHom∙ {G = V} d ι
        j = coHomHom∙ {G = V} d q

        module D = Natural.Along f g (idfun∙ X) b (λ _ → refl)
        formula : (x : typ F) → fst ι x ≡ D.onFiber x
        formula x = ΣPathP (refl , lUnit (snd (fst ι x)))

      abstract
        natural : (z : coHomRed d V G) → coHomFun∙ (suc d) b (fst B.δ z) ≡ fst A.δ (fst i z)
        natural = D.For.Degree.Range.natural ι formula V d n n c t c t h h

        vanishes : (u : coHomRed d V X) → fst B.δ (fst j u) ≡ N.0g
        vanishes u = cong B.High.down (B.D.connecting-restriction-zero u)
          ∙ pres1 (snd (invGroupEquiv B.High.iso))

      module At (r : coHomRed (suc d) V Y) (fixed : coHomFun∙ (suc d) b r ≡ r)
        (x : coHomRed d V F) (e : fst A.δ x ≡ r) where
        Extension : Type
        Extension = Σ[ z ∈ coHomRed d V G ] (fst B.δ z ≡ r) × (fst i z ≡ x)
        private
          abstract
            close : coHomFun∙ (suc d) g r ≡ 0ₕ∙ (suc d)
            close = sym (Functor.compose V (suc d) f b r)
              ∙ cong (coHomFun∙ (suc d) f) (fixed ∙ sym e) ∙ A.kernel x

          module With (z : coHomRed d V G) (a : fst B.δ z ≡ r) where
            diff = x L.+ (L.- fst i z)
            abstract
              cycle : fst A.δ diff ≡ N.0g
              cycle = pres· (snd A.δ) _ _
                ∙ cong₂ N._+_ e (presinv (snd A.δ) _ ∙ cong N.-_
                  (sym (natural z) ∙ cong (coHomFun∙ (suc d) b) a ∙ fixed)) ∙ N.+InvR _

              adjust : (u : coHomRed d V X) → coHomFun∙ d p u ≡ diff → Extension
              adjust u s = (fst j u M.+ z) ,
                (pres· (snd B.δ) _ _ ∙ cong₂ N._+_ (vanishes u) a ∙ N.+IdL _) ,
                (pres· (snd i) _ _ ∙ cong (L._+ fst i z)
                  (Functor.compose V d ι q u ∙ cong (λ j → coHomFun∙ d j u) square ∙ s)
                  ∙ sym (L.+Assoc _ _ _) ∙ cong (x L.+_) (L.+InvL _) ∙ L.+IdR _)

              obtain : T.∥ Extension ∥₁
              obtain = T.map (λ { (u , s) → adjust u s })
                (A.D.kernel-connecting-image-restriction diff
                  (sym (A.boundary diff) ∙ cong A.High.pull cycle ∙ pres1 (snd A.High.iso)))

        abstract
          extend : T.∥ Extension ∥₁
          extend = T.rec T.squash₁ (λ { (z , a) → With.obtain z a }) (B.realize r close)

open import AdamsTerms using (H; module At)
open ST using (∣_∣₂)
open IsGroupHom

-- A nullhomotopy in slot four is not needed to evaluate this
-- operation. Its boundary, values on the original domain, and the
-- full base projection are all preserved.
open import HopfInvariantOne.Geometry.FiniteEMLifting using (module Coordinates; module PointedLift)
open import HopfInvariantOne.Geometry.FiniteEMTower using (module Stage; Observations)
open import PartialFifthRow using (module M; Boundary; erase; fixed)

import ReflectedCoextension
import StableFiberCohomology as LES

module Along (Y : Pointed₀) (o : Observations Y M.coordinates) where
  module S = Stage {X = Y} {L = M.coordinates} o
  module E = FibreBoundaryExtension.Along S.q erase
  open E public using (ι; square) renaming (g to q; G to next; q to projection)

  module At-map (A : Pointed₀) (u : A →∙ Y) where
    private
      obs : Observations Y M.coordinates
      obs i = M.at i ∘∙ q
      module L = Coordinates {L = M.coordinates} obs u using (CoordinateZero; merely-null)

    Inputs = (∣ o (0 , tt) ∘∙ u ∣₂ ≡ 0ₕ∙ 46) × (∣ o (1 , tt) ∘∙ u ∣₂ ≡ 0ₕ∙ 53)
      × (∣ o (2 , tt) ∘∙ u ∣₂ ≡ 0ₕ∙ 55) × (∣ o (3 , tt) ∘∙ u ∣₂ ≡ 0ₕ∙ 60)
      × (∣ o (5 , tt) ∘∙ u ∣₂ ≡ 0ₕ∙ 63)

    Result = Σ[ x ∈ (A →∙ next) ] (projection ∘∙ x ≡ u)

    private
      abstract
        rows : Inputs → L.CoordinateZero
        rows (e₀ , e₁ , e₂ , e₃ , e₅) (0 , tt) =
          cong ∣_∣₂ (→∙Homogeneous≡ {g∙ = o (0 , tt) ∘∙ u} (isHomogeneousEM {G = ℤ/2} 46) refl) ∙ e₀
        rows (e₀ , e₁ , e₂ , e₃ , e₅) (1 , tt) =
          cong ∣_∣₂ (→∙Homogeneous≡ {g∙ = o (1 , tt) ∘∙ u} (isHomogeneousEM {G = ℤ/2} 53) refl) ∙ e₁
        rows (e₀ , e₁ , e₂ , e₃ , e₅) (2 , tt) =
          cong ∣_∣₂ (→∙Homogeneous≡ {g∙ = o (2 , tt) ∘∙ u} (isHomogeneousEM {G = ℤ/2} 55) refl) ∙ e₂
        rows (e₀ , e₁ , e₂ , e₃ , e₅) (3 , tt) =
          cong ∣_∣₂ (→∙Homogeneous≡ {g∙ = o (3 , tt) ∘∙ u} (isHomogeneousEM {G = ℤ/2} 60) refl) ∙ e₃
        rows (e₀ , e₁ , e₂ , e₃ , e₅) (4 , tt) =
          cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 61) refl)
        rows (e₀ , e₁ , e₂ , e₃ , e₅) (5 , tt) =
          cong ∣_∣₂ (→∙Homogeneous≡ {g∙ = o (5 , tt) ∘∙ u} (isHomogeneousEM {G = ℤ/2} 63) refl) ∙ e₅

        null : Inputs → T.∥ q ∘∙ u ≡ const∙ A M.L ∥₁
        null v = T.rec T.squash₁ (λ p → Iso.fun ST.PathIdTrunc₀Iso
          (ReflectedCoextension.point (isConnectedSubtr 3 40 M.connected) (q ∘∙ u) (const∙ A M.L)
            (cong fst p))) (L.merely-null (rows v))
    abstract
      obtain : Inputs → T.∥ Result ∥₁
      obtain v = T.map (λ p → PointedLift.pointed-lift q u p , PointedLift.lift-square q u p) (null v)

  module Given (c : isConnected 42 (typ Y)) where
    module A = LES.At.Range 40 S.q c M.connected ℤ/2 63 (18 , refl) using (δ)
    module B = LES.At.Range 40 q c M.connected ℤ/2 63 (18 , refl) using (δ)
    Full = Σ[ x ∈ fst (H S.next 63) ] fst A.δ x ≡ Boundary
    Observation = Σ[ y ∈ fst (H next 63) ] fst B.δ y ≡ Boundary

    abstract
      extend : (x : Full) → T.∥ Σ[ y ∈ Observation ] coHomFun∙ 63 ι (fst y) ≡ fst x ∥₁
      extend (x , e) = T.map (λ { (y , p , q) → (y , p) , q })
        (E.Range.At.extend 40 63 c M.connected (18 , refl) ℤ/2 Boundary fixed x e)
