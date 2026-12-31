{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenRimSuspension where

-- For t : J₂(S¹¹) → S⁶ whose bottom class dies on suspension,
-- E₆ carries t*π₂₃(J₂) into π₂₃(S⁷)η₂₃. The collapse of the
-- bottom sphere is the comparison with the first stable stem.

open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm)
import StemSeven.EtaPre as Pre

private module CollapseSuspension where
  -- Collapsing the old cells in a cofiber with one new cell.
  -- If the suspension of a map vanishes there, its suspended
  -- classes factor through the suspension of the top cell.
  open import Cubical.Foundations.Prelude hiding (lower)
  open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
  open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
  open import Cubical.Data.Nat using (ℕ; suc)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
  open import Cubical.HITs.Susp using (toSuspPointed; Susp∙; congSuspIso; north; south; merid)
  import Cubical.HITs.Pushout as P
  open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; suspMap; bot□; botᵣIso)
  open import SevenFibreHopf using (module Adj)
  open import LoopCorrection using (module Collapse; module Point)
  open import LoopResidual using (natural; post)
  open import Cubical.Data.Sum.Base as Sum using (_⊎_)
  open import Cubical.Foundations.GroupoidLaws using (rUnit)
  open import Cubical.Data.Sigma using (ΣPathP)
  open import StemSeven.CellCollapse using (collapse)
  import AdditiveAdjunction
  open S using (∣_∣₂)
  open IsGroupHom

  module _ {X Y : Pointed₀} (n : ℕ) (g : X →∙ Susp∙ (typ Y)) where
    private
      module A = Adj Y n
      module B = AdditiveAdjunction.On.At X n
      module C = AdditiveAdjunction.On.At (Susp∙ (typ Y)) n

      abstract
        same : (x : π' (suc (suc n)) (Susp∙ (typ Y))) →
          fst A.down x ≡ Iso.fun (fst C.adj) x
        same = S.elim (λ _ → S.isSetPathImplicit) λ u →
          cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl)

    abstract
      lift-loop : (x : π' (suc n) (Ω X)) →
        fst A.up (fst (π'∘∙Hom n (Ω→ g)) x) ≡ fst (π'∘∙Hom (suc n) g) (Iso.inv (fst B.adj) x)
      lift-loop x = cong (fst A.up) (sym (cong (fst (π'∘∙Hom n (Ω→ g))) (Iso.sec (fst B.adj) x))
        ∙ sym (natural n g (Iso.inv (fst B.adj) x)) ∙ sym (same _))
        ∙ Iso.sec (fst A.adj) _

  module _ {X : Pointed₀} where
    abstract
      lower : (n : ℕ) (u : S₊∙ (suc n) →∙ X) → ∣ suspMap n u ∣₂ ≡ 1π' (suc (suc n)) →
        T.∥ ((x : S₊ (suc n)) → fst (toSuspPointed X) (fst u x) ≡ refl) ∥₁
      lower n u p = T.map (λ q → funExt⁻ (cong fst q)) (Iso.fun S.PathIdTrunc₀Iso read)
        where
        module J = Adj X n
        read : ∣ toSuspPointed X ∘∙ u ∣₂ ≡ 1π' (suc n)
        read = isoFunInjective (fst J.adj) _ _
          (cong (fst J.up) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))
            ∙ sym (cong ∣_∣₂ (bot□ {A = X} n u)) ∙ p ∙ sym (pres1 (snd J.up)))

  module At {A B : Type₀} (d : ℕ) (e : Iso A (S₊ (suc d))) (u : A → B) where
    C : Pointed₀
    C = P.cofib u , P.inl tt
    top = S₊∙ (suc (suc d))
    private
      h = congSuspIso e
    pinch : C →∙ top
    pinch = Iso.fun h ∘ collapse , refl

    module With (X : Pointed₀) (t : C →∙ X) where
      Y = Susp∙ (typ X)
      σ = toSuspPointed X
      g = σ ∘∙ t
      module Given (p : (x : B) → fst g (P.inr x) ≡ refl) where
        private
          module Q = Collapse (fst g) refl p
          map = Q.out ∘ Iso.inv h
          module U = Point pinch g map
            (funExt λ x → cong Q.out (Iso.ret h (collapse x)) ∙ sym (Q.factor x))
        a = U.map

        abstract
          factor : (n : ℕ) (x : π' (suc n) C) →
            fst (suspMapπ'Hom {A = X} n) (fst (π'∘∙Hom n t) x) ≡
            fst (Adj.up X n) (fst (π'∘∙Hom n a) (fst (π'∘∙Hom n pinch) x))
          factor n x = basic (fst (π'∘∙Hom n t) x)
            ∙ cong (fst (Adj.up X n)) (sym (post n σ t x)
              ∙ cong (λ j → fst (π'∘∙Hom n j) x) (sym U.agree) ∙ post n a pinch x)
            where
            basic : (y : π' (suc n) X) → fst (suspMapπ'Hom {A = X} n) y ≡
              fst (Adj.up X n) (fst (π'∘∙Hom n σ) y)
            basic = S.elim (λ _ → S.isSetPathImplicit) λ b →
              cong ∣_∣₂ (bot□ {A = X} n b) ∙ cong (fst (Adj.up X n))
                (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

          image : (m : ℕ) (β : S₊∙ (suc m) →∙ top)
            (span : (y : π' (suc m) top) → (y ≡ 1π' (suc m)) ⊎ (y ≡ ∣ β ∣₂))
            (x : π' (suc m) C) →
            isInIm (Pre.With.At.by β Y)
              (fst (suspMapπ'Hom {A = X} m) (fst (π'∘∙Hom m t) x))
          image m β span x = Sum.rec
            (λ z → T.∣ 1π' (suc (suc (suc d))) , pres1 (snd (Pre.With.At.by β Y))
              ∙ sym (factor m x ∙ cong (fst (Adj.up X m))
                (cong (fst (π'∘∙Hom m a)) z ∙ pres1 (snd (π'∘∙Hom m a))) ∙ pres1 (snd (Adj.up X m))) ∣₁)
            (λ z → T.∣ fst (Adj.up X (suc d)) ∣ a ∣₂ ,
              cong ∣_∣₂ (cong (Iso.fun (botᵣIso {A = X} (suc (suc d))) a ∘∙_) (sym (Pre.With.to-normal β))
                ∙ ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , sym (rUnit refl)))
              ∙ sym (factor m x ∙ cong (fst (Adj.up X m)) (cong (fst (π'∘∙Hom m a)) z)) ∣₁)
            (span (fst (π'∘∙Hom m pinch) x))

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.Susp using (toSuspPointed)
open import Cubical.HITs.Wedge using (fold⋁)
open import Cubical.Homotopy.Loopspace using (Ω→)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import StableStems.ClassicalLow using (first; first-at-one)
open import ElevenLoopRim using (G; η)
open import SixteenRimForce using (input)
open import LoopExtension using (module Geometry)

open Geometry using (module B)
open S using (∣_∣₂)

private
  module Q = CollapseSuspension.At 20 (IsoSphereJoin 10 10) (fold⋁ ∘ B.J₂.W)
  module D = Q.With (S₊∙ 6)
  abstract
    span : (y : π' 23 (S₊∙ 22)) → (y ≡ 1π' 23) ⊎ (y ≡ ∣ η 19 ∣₂)
    span y = ℤ/2-elim {A = λ j → fst (fst (first 19)) j ≡ y → (y ≡ 1π' 23) ⊎ (y ≡ ∣ η 19 ∣₂)}
      (λ p → inl (sym p ∙ IsGroupHom.pres1 (snd (first 19))))
      (λ p → inr (sym p ∙ first-at-one 19))
      (invEq (fst (first 19)) y) (secEq (fst (first 19)) y)

E₆ = suspMapπ'Hom {A = S₊∙ 6} 22
by-η = Pre.With.At.by (η 19) (S₊∙ 7)

abstract
  image : (w : S₊∙ 11 →∙ S₊∙ 6) → ∣ suspMap 10 w ∣₂ ≡ 1π' 12 →
    (t : B.stage →∙ S₊∙ 6) → t ∘∙ B.bottom ≡ w → (x : π' 22 G) → isInIm by-η (fst E₆ (input t x))
  image w p t q x = T.rec T.squash₁ (λ r → subst (λ y → isInIm by-η (fst E₆ y))
    (sym (CollapseSuspension.lift-loop 21 t x))
    (D.Given.image t (λ a → cong (fst (toSuspPointed (S₊∙ 6))) (cong (λ b → fst b a) q)
      ∙ r a) 22 (η 19) span _)) (CollapseSuspension.lower 10 w p)
