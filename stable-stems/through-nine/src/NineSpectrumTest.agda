{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineSpectrumTest where

-- Detect a Toda composite by the three adjacent pairs of cells.
-- For f, g, h in stems 1, 3, 1 (h already suspended) the relevant
-- cofiber has positive cells 13, 15, 19, 21.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_; <→≢)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; coHomHom∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.CofiberCounit using
  (module PointedArrow; cofiber-extension∙; cofiber-map∙; connecting∙)
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.CohomologyConnectingSquare as Square
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import HopfInvariantOne.Geometry.InitialCoordinateParity as Parity
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness)
import HopfInvariantOne.Geometry.DetectedSquareOnBottom as Detect
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; module Connecting)
open import StemSeven.CellCollapse using (collapse)

private
  H : ℕ → Pointed₀ → Type₀
  H n A = coHomRed n ℤ/2 A

  Vanishes : ℕ → Pointed₀ → Type₀
  Vanishes n A = (x : H n A) → x ≡ 0ₕ∙ n

  off = Sphere.Initial.other-degree

open import FourCell using (module At)

Relation : Type₁
Relation = {X : Pointed₀} (x : H 13 X)
  → SqRed⁺ 13 1 x ≡ 0ₕ∙ 14 → SqRed⁺ 13 4 x ≡ 0ₕ∙ 17
  → SqRed⁺ 19 2 (SqRed⁺ 15 4 (SqRed⁺ 13 2 x)) ≡ 0ₕ∙ 21

module Test (f : S₊∙ 14 →∙ S₊∙ 13) (g : S₊∙ 17 →∙ S₊∙ 14) (h : S₊∙ 19 →∙ S₊∙ 18)
  {i : 2 ≤ 13} {j : 4 ≤ 14} {k : 2 ≤ 18}
  (first : Witness (PointedArrow.Cofiber f) 13 2 i)
  (second : Witness (PointedArrow.Cofiber g) 14 4 j)
  (third : Witness (PointedArrow.Cofiber h) 18 2 k)
  (u : PointedArrow.Cofiber g →∙ S₊∙ 13) (v : S₊∙ 19 →∙ PointedArrow.Cofiber g)
  (extends : (x : S₊ 14) → fst u (inr x) ≡ fst f x)
  (lifts : ((collapse , refl) ∘∙ v) ≡ h) where
  private
    module F = PointedArrow f using (Cofiber; quotient)
    module G = PointedArrow g using (Cofiber; quotient)
    module V = PointedArrow v using (Cofiber; quotient)
    module K = PointedArrow h using (Cofiber; quotient)
    module First = Detect.At 11 13 2 (1 , refl) i f using (detects)
    module Second = Detect.At 12 16 4 (3 , refl) j g using (detects)
    module Third = Detect.At 16 18 2 (1 , refl) k h using (detects)

    -- The upper three cells form the cone of v. Collapse its bottom
    -- cell to get the cone of h, preserving the top cell.
    q : G.Cofiber →∙ S₊∙ 18
    q = collapse , refl

    module Q = Square.At v h (idfun∙ (S₊∙ 19)) q (funExt⁻ (cong fst lifts)) using (map; module In)

    v-low : (d : ℕ) → ¬ (suc d ≡ 19) → ¬ (suc d ≡ 17) → ¬ (suc (suc d) ≡ 14)
      → Vanishes (suc (suc d)) V.Cofiber
    v-low d p r s = At.gap v (suc d) (off 18 d p) (At.gap g (suc d) (off 16 d r) (off 13 (suc d) s))

    v₁₃ : Vanishes 13 V.Cofiber
    v₁₃ = v-low 11 (<→≢ (6 , refl)) (<→≢ (4 , refl)) (<→≢ (0 , refl))

    v₁₆ : Vanishes 16 V.Cofiber
    v₁₆ = v-low 14 (<→≢ (3 , refl)) (<→≢ (1 , refl)) (λ p → <→≢ (1 , refl) (sym p))

    g₁₉ : Vanishes 19 G.Cofiber
    g₁₉ = At.gap g 18 (off 16 17 (λ p → <→≢ (0 , refl) (sym p)))
      (off 13 18 (λ p → <→≢ (4 , refl) (sym p)))

    abstract
      -- Restrict to Cg to detect the middle square.
      middle : (y : H 14 V.Cofiber) → ¬ (y ≡ 0ₕ∙ 14) → ¬ (SqRed⁺ 14 4 y ≡ 0ₕ∙ 18)
      middle y nz zero = Second.detects second (coHomFun∙ 14 V.quotient y)
        (λ p → nz (At.restrict-inj v 13 (off 18 12 (<→≢ (5 , refl))) y
          (At.restrict-inj g 13 (off 16 12 (<→≢ (3 , refl))) _ p)))
        (sym (SqRed⁺-natural 14 4 V.quotient y)
          ∙ cong (coHomFun∙ 18 V.quotient) zero ∙ IsGroupHom.pres1 (coHomHom∙ 18 V.quotient .snd))

      -- The connecting map in dimension 19 commutes with the quotient.
      top-inj : isInjective (coHomHom∙ {G = ℤ/2} 20 Q.map)
      top-inj z p = PT.rec (ST.squash₂ _ _)
        (λ { (w , eq) → sym eq ∙ cong (L.connecting .fst)
             (At.connect-inj v 19 g₁₉ w (sym (cong (M.connecting .fst)
                (Exact.Functor.identity ℤ/2 19 (S₊∙ 19) w))
               ∙ sym (Q.In.connecting-square ℤ/2 19 w)
               ∙ cong (coHomFun∙ 20 Q.map) eq ∙ p))
            ∙ IsGroupHom.pres1 (L.connecting .snd) })
        (L.kernel-quotient-image-connecting z (off 17 19 (λ r → <→≢ (1 , refl) (sym r)) _))
        where
        module L = LES.Sequence h ℤ/2 19 using (connecting; kernel-quotient-image-connecting)
        module M = LES.Sequence v ℤ/2 19 using (connecting)

    collapse-agrees : (a : typ G.Cofiber) → fst q a ≡ fst (connecting∙ (fst g)) a
    collapse-agrees (inl tt) = refl
    collapse-agrees (inr x) = refl
    collapse-agrees (push x i) = refl

    module A = LES.Sequence g ℤ/2 17 using (connecting; module S; kernel-quotient-image-connecting)
    module B = LES.Sequence v ℤ/2 17 using (module E⁺)

    abstract
      -- Every degree-18 class comes from Ch. First express its
      -- restriction to Cg as a suspension pulled along the collapse,
      -- then lift this sphere class over h.
      top-onto : (z : H 18 V.Cofiber)
        → PT.∥ Σ[ w ∈ H 18 K.Cofiber ] (coHomFun∙ 18 Q.map w ≡ z) ∥₁
      top-onto z = PT.rec PT.squash₁ step
        (A.kernel-quotient-image-connecting (coHomFun∙ 18 V.quotient z)
          (off 13 17 (λ p → <→≢ (3 , refl) (sym p)) _))
        where
        step : (Σ[ t ∈ H 17 (S₊∙ 17) ] (A.connecting .fst t ≡ coHomFun∙ 18 V.quotient z))
          → PT.∥ Σ[ w ∈ H 18 K.Cofiber ] (coHomFun∙ 18 Q.map w ≡ z) ∥₁
        step (t , p) = PT.map (λ { (w , eq) → w ,
          isInjective→isMono B.E⁺.quotient-pullback
            (At.restrict-inj v 17 (off 18 16 (<→≢ (1 , refl))))
            (Exact.Functor.compose ℤ/2 18 V.quotient Q.map w
              ∙ Exact.Functor.homotopy ℤ/2 18 (Q.map ∘∙ V.quotient) (K.quotient ∘∙ q) (λ _ → refl) w
              ∙ sym (Exact.Functor.compose ℤ/2 18 q K.quotient w)
              ∙ cong (coHomFun∙ 18 q) eq
              ∙ Exact.Functor.homotopy ℤ/2 18 q (connecting∙ (fst g)) collapse-agrees (A.S.up .fst t)
              ∙ p) })
          (Exact.Exact.kernel-to-image h ℤ/2 18 (A.S.up .fst t) (off 18 17 (<→≢ (0 , refl)) _))

      upper : (z : H 18 V.Cofiber) → ¬ (z ≡ 0ₕ∙ 18) → ¬ (SqRed⁺ 18 2 z ≡ 0ₕ∙ 20)
      upper z nz zero = PT.rec isProp⊥ (λ { (w , eq) →
        Third.detects third w
          (λ p → nz (sym eq ∙ cong (coHomFun∙ 18 Q.map)
            (At.restrict-inj h 17 (off 18 16 (<→≢ (1 , refl))) w p)
            ∙ IsGroupHom.pres1 (coHomHom∙ 18 Q.map .snd)))
          (top-inj (SqRed⁺ 18 2 w)
            (SqRed⁺-natural 18 2 Q.map w ∙ cong (SqRed⁺ 18 2) eq ∙ zero)) }) (top-onto z)

    module P = Parity.Sphere 11 using (module I; fundamental-nonzero)
    base : H 13 (S₊∙ 13)
    base = ST.∣ P.I.fundamental ∣₂

    module Extension (null : (a : S₊ 19) → fst u (fst v a) ≡ pt (S₊∙ 13)) where
      d : V.Cofiber →∙ S₊∙ 13
      d = cofiber-extension∙ (fst v) (pt (S₊∙ 13)) (fst u) (λ a → sym (null a))
      module D = PointedArrow d using (Cofiber; quotient)
      module L = LES.Sequence d ℤ/2 14 using (connecting; kernel-quotient-image-connecting)

      lower : F.Cofiber →∙ D.Cofiber
      lower = cofiber-map∙ (fst f) (fst d) (λ x → inr (inr x)) (λ x → x) (λ a → sym (extends a))

      restrict : (x : H 13 D.Cofiber) → coHomFun∙ 13 F.quotient (coHomFun∙ 13 lower x)
        ≡ coHomFun∙ 13 D.quotient x
      restrict x = Exact.Functor.compose ℤ/2 13 F.quotient lower x
        ∙ Exact.Functor.homotopy ℤ/2 13 (lower ∘∙ F.quotient) D.quotient (λ _ → refl) x

      abstract
        -- The lower two cells detect the first Sq².
        bottom : (x : H 13 D.Cofiber) → coHomFun∙ 13 D.quotient x ≡ base
          → ¬ (SqRed⁺ 13 2 x ≡ 0ₕ∙ 15)
        bottom x hx zero = First.detects first (coHomFun∙ 13 lower x)
          (λ q → P.fundamental-nonzero (sym hx ∙ sym (restrict x) ∙ q))
          (sym (SqRed⁺-natural 13 2 lower x) ∙ cong (coHomFun∙ 15 lower) zero
            ∙ IsGroupHom.pres1 (coHomHom∙ 15 lower .snd))

        -- Both later squares commute with the connecting map of d.
        detect : (y : H 14 V.Cofiber) → ¬ (y ≡ 0ₕ∙ 14)
          → ¬ (SqRed⁺ 19 2 (SqRed⁺ 15 4 (L.connecting .fst y)) ≡ 0ₕ∙ 21)
        detect y nz p = upper (SqRed⁺ 14 4 y) (middle y nz)
          (At.connect-inj d 20 (off 12 19 (λ r → <→≢ (6 , refl) (sym r))) _
            (sym (Connecting.Sq-connecting d 18 2 (SqRed⁺ 14 4 y))
             ∙ cong (SqRed⁺ 19 2) (sym (Connecting.Sq-connecting d 14 4 y)) ∙ p))

        obstruction : Relation → (x : H 13 D.Cofiber) → coHomFun∙ 13 D.quotient x ≡ base → ⊥
        obstruction adem x hx = PT.rec isProp⊥
          (λ { (y , p) → detect y
            (λ q → bottom x hx (sym p ∙ cong (L.connecting .fst) q ∙ IsGroupHom.pres1 (L.connecting .snd)))
            (cong (SqRed⁺ 19 2) (cong (SqRed⁺ 15 4) p) ∙ adem x
              (At.gap d 13 v₁₃ (off 12 13 (λ r → <→≢ (0 , refl) (sym r))) _)
              (At.gap d 16 v₁₆ (off 12 16 (λ r → <→≢ (3 , refl) (sym r))) _)) })
          (L.kernel-quotient-image-connecting (SqRed⁺ 13 2 x) (off 12 14 (λ r → <→≢ (1 , refl) (sym r)) _))

        impossible : Relation → ⊥
        impossible adem = PT.rec isProp⊥ (λ { (x , hx) → obstruction adem x hx })
          (Exact.Exact.kernel-to-image d ℤ/2 13 base (v₁₃ _))

  abstract
    nonzero : Relation → ¬ (ST.∣ u ∘∙ v ∣₂ ≡ 1π' 19 {A = S₊∙ 13})
    nonzero adem p = PT.rec isProp⊥
      (λ r → Extension.impossible (funExt⁻ (cong fst r)) adem)
      (Iso.fun ST.PathIdTrunc₀Iso p)
