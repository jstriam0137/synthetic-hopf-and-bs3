{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourCell where

-- Detect a Toda composite by the three adjacent pairs of cells.
-- For f, g, h in stems 3, 1, 3 (h already suspended) the relevant
-- cofiber has positive cells 10, 14, 16, 20.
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

module At {A B : Pointed₀} (a : A →∙ B) (d : ℕ) where
  module L = LES.Sequence a ℤ/2 d using (module C; module E⁺; connecting; connecting-injective-if-restriction-zero; kernel-quotient-image-connecting)

  restrict-inj : Vanishes d A → isInjective L.E⁺.quotient-pullback
  restrict-inj low x p = PT.rec (ST.squash₂ _ _)
    (λ { (y , eq) → sym eq ∙ cong (L.connecting .fst) (low y)
      ∙ IsGroupHom.pres1 (L.connecting .snd) })
    (L.kernel-quotient-image-connecting x p)

  gap : Vanishes d A → Vanishes (suc d) B → Vanishes (suc d) L.C.Cofiber
  gap low high x = restrict-inj low x (high _)

  connect-inj : Vanishes d B → isInjective L.connecting
  connect-inj high = L.connecting-injective-if-restriction-zero
    (λ x → cong (coHomFun∙ d a) (high x) ∙ IsGroupHom.pres1 (coHomHom∙ d a .snd))

Relation : Type₁
Relation = {X : Pointed₀} (x : H 10 X)
  → SqRed⁺ 10 1 x ≡ 0ₕ∙ 11 → SqRed⁺ 10 2 x ≡ 0ₕ∙ 12 → SqRed⁺ 10 8 x ≡ 0ₕ∙ 18
  → SqRed⁺ 16 4 (SqRed⁺ 14 2 (SqRed⁺ 10 4 x)) ≡ 0ₕ∙ 20

module Test (f : S₊∙ 13 →∙ S₊∙ 10) (g : S₊∙ 14 →∙ S₊∙ 13) (h : S₊∙ 18 →∙ S₊∙ 15)
  {i : 4 ≤ 10} {j : 2 ≤ 13} {k : 4 ≤ 15}
  (first : Witness (PointedArrow.Cofiber f) 10 4 i)
  (second : Witness (PointedArrow.Cofiber g) 13 2 j)
  (third : Witness (PointedArrow.Cofiber h) 15 4 k)
  (u : PointedArrow.Cofiber g →∙ S₊∙ 10) (v : S₊∙ 18 →∙ PointedArrow.Cofiber g)
  (extends : (x : S₊ 13) → fst u (inr x) ≡ fst f x)
  (lifts : ((collapse , refl) ∘∙ v) ≡ h) where
  private
    module F = PointedArrow f using (Cofiber; quotient)
    module G = PointedArrow g using (Cofiber; quotient)
    module V = PointedArrow v using (Cofiber; quotient)
    module K = PointedArrow h using (Cofiber; quotient)
    module First = Detect.At 8 12 4 (3 , refl) i f using (detects)
    module Second = Detect.At 11 13 2 (1 , refl) j g using (detects)
    module Third = Detect.At 13 17 4 (3 , refl) k h using (detects)

    -- The upper three cells form the cone of v. Collapse its bottom
    -- cell to get the cone of h, preserving the top cell.
    q : G.Cofiber →∙ S₊∙ 15
    q = collapse , refl

    module Q = Square.At v h (idfun∙ (S₊∙ 18)) q (funExt⁻ (cong fst lifts)) using (map; module In)

    v-low : (d : ℕ) → ¬ (suc d ≡ 18) → ¬ (suc d ≡ 14) → ¬ (suc (suc d) ≡ 13)
      → Vanishes (suc (suc d)) V.Cofiber
    v-low d p r s = At.gap v (suc d) (off 17 d p) (At.gap g (suc d) (off 13 d r) (off 12 (suc d) s))

    v₁₀ : Vanishes 10 V.Cofiber
    v₁₀ = v-low 8 (<→≢ (8 , refl)) (<→≢ (4 , refl)) (<→≢ (2 , refl))

    v₁₁ : Vanishes 11 V.Cofiber
    v₁₁ = v-low 9 (<→≢ (7 , refl)) (<→≢ (3 , refl)) (<→≢ (1 , refl))

    v₁₇ : Vanishes 17 V.Cofiber
    v₁₇ = v-low 15 (<→≢ (1 , refl)) (λ p → <→≢ (1 , refl) (sym p)) (λ p → <→≢ (3 , refl) (sym p))

    g₁₈ : Vanishes 18 G.Cofiber
    g₁₈ = At.gap g 17 (off 13 16 (λ p → <→≢ (2 , refl) (sym p)))
      (off 12 17 (λ p → <→≢ (4 , refl) (sym p)))

    abstract
      -- Restrict to Cg to detect the middle square.
      middle : (y : H 13 V.Cofiber) → ¬ (y ≡ 0ₕ∙ 13) → ¬ (SqRed⁺ 13 2 y ≡ 0ₕ∙ 15)
      middle y nz zero = Second.detects second (coHomFun∙ 13 V.quotient y)
        (λ p → nz (At.restrict-inj v 12 (off 17 11 (<→≢ (5 , refl))) y
          (At.restrict-inj g 12 (off 13 11 (<→≢ (1 , refl))) _ p)))
        (sym (SqRed⁺-natural 13 2 V.quotient y)
          ∙ cong (coHomFun∙ 15 V.quotient) zero ∙ IsGroupHom.pres1 (coHomHom∙ 15 V.quotient .snd))

      -- The connecting map in dimension 18 commutes with the quotient.
      top-inj : isInjective (coHomHom∙ {G = ℤ/2} 19 Q.map)
      top-inj z p = PT.rec (ST.squash₂ _ _)
        (λ { (w , eq) → sym eq ∙ cong (L.connecting .fst)
             (At.connect-inj v 18 g₁₈ w (sym (cong (M.connecting .fst)
                (Exact.Functor.identity ℤ/2 18 (S₊∙ 18) w))
               ∙ sym (Q.In.connecting-square ℤ/2 18 w)
               ∙ cong (coHomFun∙ 19 Q.map) eq ∙ p))
            ∙ IsGroupHom.pres1 (L.connecting .snd) })
        (L.kernel-quotient-image-connecting z (off 14 18 (λ r → <→≢ (3 , refl) (sym r)) _))
        where
        module L = LES.Sequence h ℤ/2 18 using (connecting; kernel-quotient-image-connecting)
        module M = LES.Sequence v ℤ/2 18 using (connecting)

    collapse-agrees : (a : typ G.Cofiber) → fst q a ≡ fst (connecting∙ (fst g)) a
    collapse-agrees (inl tt) = refl
    collapse-agrees (inr x) = refl
    collapse-agrees (push x i) = refl

    module A = LES.Sequence g ℤ/2 14 using (connecting; module S; kernel-quotient-image-connecting)
    module B = LES.Sequence v ℤ/2 14 using (module E⁺)

    abstract
      -- Every degree-15 class comes from Ch. First express its
      -- restriction to Cg as a suspension pulled along the collapse,
      -- then lift this sphere class over h.
      top-onto : (z : H 15 V.Cofiber)
        → PT.∥ Σ[ w ∈ H 15 K.Cofiber ] (coHomFun∙ 15 Q.map w ≡ z) ∥₁
      top-onto z = PT.rec PT.squash₁ step
        (A.kernel-quotient-image-connecting (coHomFun∙ 15 V.quotient z)
          (off 12 14 (λ p → <→≢ (1 , refl) (sym p)) _))
        where
        step : (Σ[ t ∈ H 14 (S₊∙ 14) ] (A.connecting .fst t ≡ coHomFun∙ 15 V.quotient z))
          → PT.∥ Σ[ w ∈ H 15 K.Cofiber ] (coHomFun∙ 15 Q.map w ≡ z) ∥₁
        step (t , p) = PT.map (λ { (w , eq) → w ,
          isInjective→isMono B.E⁺.quotient-pullback
            (At.restrict-inj v 14 (off 17 13 (<→≢ (3 , refl))))
            (Exact.Functor.compose ℤ/2 15 V.quotient Q.map w
              ∙ Exact.Functor.homotopy ℤ/2 15 (Q.map ∘∙ V.quotient) (K.quotient ∘∙ q) (λ _ → refl) w
              ∙ sym (Exact.Functor.compose ℤ/2 15 q K.quotient w)
              ∙ cong (coHomFun∙ 15 q) eq
              ∙ Exact.Functor.homotopy ℤ/2 15 q (connecting∙ (fst g)) collapse-agrees (A.S.up .fst t)
              ∙ p) })
          (Exact.Exact.kernel-to-image h ℤ/2 15 (A.S.up .fst t) (off 17 14 (<→≢ (2 , refl)) _))

      upper : (z : H 15 V.Cofiber) → ¬ (z ≡ 0ₕ∙ 15) → ¬ (SqRed⁺ 15 4 z ≡ 0ₕ∙ 19)
      upper z nz zero = PT.rec isProp⊥ (λ { (w , eq) →
        Third.detects third w
          (λ p → nz (sym eq ∙ cong (coHomFun∙ 15 Q.map)
            (At.restrict-inj h 14 (off 17 13 (<→≢ (3 , refl))) w p)
            ∙ IsGroupHom.pres1 (coHomHom∙ 15 Q.map .snd)))
          (top-inj (SqRed⁺ 15 4 w)
            (SqRed⁺-natural 15 4 Q.map w ∙ cong (SqRed⁺ 15 4) eq ∙ zero)) }) (top-onto z)

    module P = Parity.Sphere 8 using (module I; fundamental-nonzero)
    base : H 10 (S₊∙ 10)
    base = ST.∣ P.I.fundamental ∣₂

    module Extension (null : (a : S₊ 18) → fst u (fst v a) ≡ pt (S₊∙ 10)) where
      d : V.Cofiber →∙ S₊∙ 10
      d = cofiber-extension∙ (fst v) (pt (S₊∙ 10)) (fst u) (λ a → sym (null a))
      module D = PointedArrow d using (Cofiber; quotient)
      module L = LES.Sequence d ℤ/2 13 using (connecting; kernel-quotient-image-connecting)

      lower : F.Cofiber →∙ D.Cofiber
      lower = cofiber-map∙ (fst f) (fst d) (λ x → inr (inr x)) (λ x → x) (λ a → sym (extends a))

      restrict : (x : H 10 D.Cofiber) → coHomFun∙ 10 F.quotient (coHomFun∙ 10 lower x)
        ≡ coHomFun∙ 10 D.quotient x
      restrict x = Exact.Functor.compose ℤ/2 10 F.quotient lower x
        ∙ Exact.Functor.homotopy ℤ/2 10 (lower ∘∙ F.quotient) D.quotient (λ _ → refl) x

      abstract
        -- The lower two cells detect the first Sq⁴.
        bottom : (x : H 10 D.Cofiber) → coHomFun∙ 10 D.quotient x ≡ base
          → ¬ (SqRed⁺ 10 4 x ≡ 0ₕ∙ 14)
        bottom x hx zero = First.detects first (coHomFun∙ 10 lower x)
          (λ q → P.fundamental-nonzero (sym hx ∙ sym (restrict x) ∙ q))
          (sym (SqRed⁺-natural 10 4 lower x) ∙ cong (coHomFun∙ 14 lower) zero
            ∙ IsGroupHom.pres1 (coHomHom∙ 14 lower .snd))

        -- Both later squares commute with the connecting map of d.
        detect : (y : H 13 V.Cofiber) → ¬ (y ≡ 0ₕ∙ 13)
          → ¬ (SqRed⁺ 16 4 (SqRed⁺ 14 2 (L.connecting .fst y)) ≡ 0ₕ∙ 20)
        detect y nz p = upper (SqRed⁺ 13 2 y) (middle y nz)
          (At.connect-inj d 19 (off 9 18 (λ r → <→≢ (8 , refl) (sym r))) _
            (sym (Connecting.Sq-connecting d 15 4 (SqRed⁺ 13 2 y))
             ∙ cong (SqRed⁺ 16 4) (sym (Connecting.Sq-connecting d 13 2 y)) ∙ p))

        obstruction : Relation → (x : H 10 D.Cofiber) → coHomFun∙ 10 D.quotient x ≡ base → ⊥
        obstruction adem x hx = PT.rec isProp⊥
          (λ { (y , p) → detect y
            (λ q → bottom x hx (sym p ∙ cong (L.connecting .fst) q ∙ IsGroupHom.pres1 (L.connecting .snd)))
            (cong (SqRed⁺ 16 4) (cong (SqRed⁺ 14 2) p) ∙ adem x
              (At.gap d 10 v₁₀ (off 9 10 (λ r → <→≢ (0 , refl) (sym r))) _)
              (At.gap d 11 v₁₁ (off 9 11 (λ r → <→≢ (1 , refl) (sym r))) _)
              (At.gap d 17 v₁₇ (off 9 17 (λ r → <→≢ (7 , refl) (sym r))) _)) })
          (L.kernel-quotient-image-connecting (SqRed⁺ 10 4 x) (off 9 13 (λ r → <→≢ (3 , refl) (sym r)) _))

        impossible : Relation → ⊥
        impossible adem = PT.rec isProp⊥ (λ { (x , hx) → obstruction adem x hx })
          (Exact.Exact.kernel-to-image d ℤ/2 10 base (v₁₀ _))

  abstract
    nonzero : Relation → ¬ (ST.∣ u ∘∙ v ∣₂ ≡ 1π' 18 {A = S₊∙ 10})
    nonzero adem p = PT.rec isProp⊥
      (λ r → Extension.impossible (funExt⁻ (cong fst r)) adem)
      (Iso.fun ST.PathIdTrunc₀Iso p)
