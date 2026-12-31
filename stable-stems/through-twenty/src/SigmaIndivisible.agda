{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SigmaIndivisible where

-- A product detected by two eighth squares cannot factor through
-- a cohomologically trivial right map into a space with the indicated
-- cohomology gaps. The two cofibers of the comparison square replace
-- the bottom sphere in the usual three-cell argument.
import FourCell
import HopfInvariantOne.Geometry.CohomologyConnectingSquare as Square
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Nat.Order using (_≤_; <→≢)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Pushout.Base using (inr)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; coHomHom∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.CofiberCounit using
  (module PointedArrow; cofiber-map∙)
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import HopfInvariantOne.Geometry.SphereConeRestriction as Restrict
import HopfInvariantOne.Geometry.InitialCoordinateParity as Parity
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness)
import HopfInvariantOne.Geometry.DetectedSquareOnBottom as Detect
open import HopfInvariantOne.Geometry.SteenrodConnecting using
  (SqRed⁺; SqRed⁺-natural; module Connecting)

private
  H : ℕ → Pointed₀ → Type₀
  H n A = coHomRed n ℤ/2 A

  open FourCell.At using (gap)

  on-eighteen = Sphere.Initial.other-degree 17
  on-twenty-five = Sphere.Initial.other-degree 24
  on-thirty-two = Sphere.Initial.other-degree 31

module AdemRelation where
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed using (Pointed; typ)
  open import Cubical.Data.List.Base using (List; []; _∷_)
  open import Cubical.Algebra.AbGroup.Base using (AbGroupStr)
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; 0ₕ∙)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
  import HopfInvariantOne.Algebra.AdemWordCancellation as Check
  import HopfInvariantOne.SteenrodSource.TotalSquares as Total
  import HopfInvariantOne.SteenrodSource.TotalAdem as Adem
  import HopfInvariantOne.Geometry.TotalModTwoExponent as Exp
  import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Reduced

  open import Cubical.Data.Nat.Base using (ℕ)
  open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)

  -- A form of the Adem relation allowing Sq⁴ x to survive.
  -- Sq⁸ Sq⁸ = Sq⁴ Sq¹² + Sq⁴ Sq⁸ Sq⁴ + Sq¹⁰ Sq⁵ Sq¹.
  -- Only degrees 19 and 30 must be absent above x in degree 18.
  private
    terms : List Word
    terms = (4 ∷ 12 ∷ []) ∷ (4 ∷ 8 ∷ 4 ∷ []) ∷ (10 ∷ 5 ∷ 1 ∷ []) ∷ []

    abstract
      certificate : Check.normal-parity 5 ((8 ∷ 8 ∷ []) ∷ terms) ≡ []
      certificate = refl

  abstract
    sq88 : {X : Pointed ℓ-zero} (x : coHomRed 18 ℤ/2 X)
      → SqRed⁺ 18 1 x ≡ 0ₕ∙ 19
      → ((y : coHomRed 30 ℤ/2 X) → y ≡ 0ₕ∙ 30)
      → SqRed⁺ 26 8 (SqRed⁺ 18 8 x) ≡ 0ₕ∙ 34
    sq88 {X} x one vanish = E.faithful 34 _ _
      (E.word-agrees 18 (8 ∷ 8 ∷ []) x
        ∙ sym (A.+IdR _)
        ∙ cong (C.value (8 ∷ 8 ∷ []) A.+_) (sym gaps)
        ∙ C.cancels 5 ((8 ∷ 8 ∷ []) ∷ terms) certificate
        ∙ sym (IsGroupHom.pres1 (E.embed 34 .snd)))
      where
      module E = Reduced.At X
      module T = Total.Construction (typ X)
      module A = AbGroupStr (T.total .snd)
      module O = Adem.Construction (typ X)
      module C = Check.At.With T.total O.action (Exp.At.double-zero (typ X))
        (E.embed 18 .fst x)

      Zero : Word → Type₀
      Zero w = C.value w ≡ A.0g

      base : (w : Word) → E.reduced-word 18 w x ≡ 0ₕ∙ (Reduced.output 18 w) → Zero w
      base w p = sym (E.word-agrees 18 w x) ∙ cong (E.embed (Reduced.output 18 w) .fst) p
        ∙ IsGroupHom.pres1 (E.embed (Reduced.output 18 w) .snd)

      after : (i : ℕ) {w : Word} → Zero w → Zero (i ∷ w)
      after i p = cong (T.Sq i .fst) p ∙ IsGroupHom.pres1 (T.Sq i .snd)

      drop : {w : Word} {ws : List Word} → Zero w → C.read ws ≡ A.0g → C.read (w ∷ ws) ≡ A.0g
      drop p q = cong₂ A._+_ p q ∙ A.+IdL A.0g

      gaps : C.read terms ≡ A.0g
      gaps = drop (after 4 (base (12 ∷ []) (vanish _)))
        (drop (after 4 (base (8 ∷ 4 ∷ []) (vanish _)))
          (drop (after 10 (after 5 (base (1 ∷ []) one))) refl))

open AdemRelation using (sq88)

module Test (f : S₊∙ 25 →∙ S₊∙ 18) (g : S₊∙ 32 →∙ S₊∙ 25)
  {i : 8 ≤ 18} {j : 8 ≤ 25}
  (first : Witness (PointedArrow.Cofiber f) 18 8 i)
  (second : Witness (PointedArrow.Cofiber g) 25 8 j) where

  private
    module F = PointedArrow f using (Cofiber; quotient)
    module G = PointedArrow g using (Cofiber)
    module D₁₈ = Detect.At 16 24 8 (7 , refl) i f using (detects)
    module D₂₅ = Detect.At 23 31 8 (7 , refl) j g using (detects)
    module P = Parity.Sphere 16 using (module I; fundamental-nonzero)
    base : H 18 (S₊∙ 18)
    base = ST.∣ P.I.fundamental ∣₂

    vanish₁₈ : (x : H 18 G.Cofiber) → x ≡ 0ₕ∙ 18
    vanish₁₈ = gap g 17 (on-thirty-two 16 (<→≢ (14 , refl)))
      (on-twenty-five 17 (<→≢ (6 , refl)))

    vanish₂₉ : (x : H 29 G.Cofiber) → x ≡ 0ₕ∙ 29
    vanish₂₉ = gap g 28 (on-thirty-two 27 (<→≢ (3 , refl)))
      (on-twenty-five 28 (λ e → <→≢ (3 , refl) (sym e)))

  module Through {A : Pointed₀}
    (a : S₊∙ 32 →∙ A) (u : A →∙ S₊∙ 18)
    (commutes : (x : typ (S₊∙ 32)) → fst f (fst g x) ≡ fst u (fst a x))
    (kill : (x : H 32 A) → coHomFun∙ 32 a x ≡ 0ₕ∙ 32)
    (zero₁₈ : (x : H 18 A) → x ≡ 0ₕ∙ 18)
    (zero₂₅ : (x : H 25 A) → x ≡ 0ₕ∙ 25)
    (zero₂₉ : (x : H 29 A) → x ≡ 0ₕ∙ 29) where
    private
      module B = PointedArrow u using (Cofiber; quotient)
      module M = Square.At g u a f commutes using (module In; map)
      d = M.map
      module D = PointedArrow d using (Cofiber; quotient)
      module L = LES.Sequence d ℤ/2 25 using (connecting; kernel-quotient-image-connecting)
      module U = LES.Sequence d ℤ/2 33 using (connecting-injective-if-restriction-zero)
      module R = LES.Sequence u ℤ/2 32 using (kernel-quotient-image-connecting)
      module T = LES.Sequence g ℤ/2 32 using (connecting)
      lower : F.Cofiber →∙ D.Cofiber
      lower = cofiber-map∙ (fst f) (fst d) inr inr (λ _ → refl)

      restrict : (x : H 18 D.Cofiber) →
        coHomFun∙ 18 F.quotient (coHomFun∙ 18 lower x) ≡
          coHomFun∙ 18 B.quotient (coHomFun∙ 18 D.quotient x)
      restrict x = Exact.Functor.compose ℤ/2 18 F.quotient lower x
        ∙ Exact.Functor.homotopy ℤ/2 18 (lower ∘∙ F.quotient) (D.quotient ∘∙ B.quotient) (λ _ → refl) x
        ∙ sym (Exact.Functor.compose ℤ/2 18 B.quotient D.quotient x)

      -- The additional cell may meet degree 33. Naturality, rather
      -- than a gap there, ensures that the second square survives.
      top : (x : H 33 B.Cofiber) → coHomFun∙ 33 d x ≡ 0ₕ∙ 33
      top x = PT.rec (ST.squash₂ _ _) (λ { (v , t) →
        cong (coHomFun∙ 33 d) (sym t) ∙ M.In.connecting-square ℤ/2 32 v
        ∙ cong (fst T.connecting) (kill v) ∙ IsGroupHom.pres1 (snd T.connecting) })
        (R.kernel-quotient-image-connecting x (on-eighteen 32 (λ p → <→≢ (14 , refl) (sym p)) _))

      gap₁₉ : (x : H 19 D.Cofiber) → x ≡ 0ₕ∙ 19
      gap₁₉ = gap d 18 vanish₁₈ (gap u 18 zero₁₈ (on-eighteen 18 (λ p → <→≢ (0 , refl) (sym p))))

      gap₃₀ : (x : H 30 D.Cofiber) → x ≡ 0ₕ∙ 30
      gap₃₀ = gap d 29 vanish₂₉ (gap u 29 zero₂₉ (on-eighteen 29 (λ p → <→≢ (11 , refl) (sym p))))

      square-middle : (x : H 18 D.Cofiber) → coHomFun∙ 18 B.quotient (coHomFun∙ 18 D.quotient x) ≡ base
        → ¬ (SqRed⁺ 18 8 x ≡ 0ₕ∙ 26)
      square-middle x hx zero = D₁₈.detects first (coHomFun∙ 18 lower x)
        (λ q → P.fundamental-nonzero (sym hx ∙ sym (restrict x) ∙ q))
        (sym (SqRed⁺-natural 18 8 lower x) ∙ cong (coHomFun∙ 26 lower) zero
          ∙ IsGroupHom.pres1 (coHomHom∙ 26 lower .snd))

      square-upper : (y : H 25 G.Cofiber) → ¬ (y ≡ 0ₕ∙ 25)
        → ¬ (SqRed⁺ 26 8 (L.connecting .fst y) ≡ 0ₕ∙ 34)
      square-upper y nz zero = D₂₅.detects second y
        (λ p → nz (Restrict.At.kernel-zero 23 31 (<→≢ (7 , refl)) g y p))
        (U.connecting-injective-if-restriction-zero
          top
          (SqRed⁺ 25 8 y) (sym (Connecting.Sq-connecting d 25 8 y) ∙ zero))

      obstruction : (x : H 18 D.Cofiber) → coHomFun∙ 18 B.quotient (coHomFun∙ 18 D.quotient x) ≡ base → ⊥
      obstruction x hx = PT.rec isProp⊥
        (λ { (y , p) → square-upper y
          (λ q → square-middle x hx (sym p ∙ cong (L.connecting .fst) q
            ∙ IsGroupHom.pres1 (L.connecting .snd)))
          (cong (SqRed⁺ 26 8) p ∙ sq88 x (gap₁₉ _) gap₃₀) })
        (L.kernel-quotient-image-connecting (SqRed⁺ 18 8 x)
          (gap u 25 zero₂₅ (on-eighteen 25 (λ p → <→≢ (7 , refl) (sym p))) _))

    abstract
      impossible : ⊥
      impossible = PT.rec isProp⊥ (λ { (y , p) →
        PT.rec isProp⊥ (λ { (x , q) → obstruction x (cong (coHomFun∙ 18 B.quotient) q ∙ p) })
          (Exact.Exact.kernel-to-image d ℤ/2 18 y (vanish₁₈ _)) })
        (Exact.Exact.kernel-to-image u ℤ/2 18 base (zero₁₈ _))

-- Interpret the test on the marked octonionic product.
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Data.Int.Base using (pos)
import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
import BS3OctonionicProjection as Hopf
import StemSeven.SqEight as Sq
open import HigherStems.SigmaSquare using (σ²; representative; value; stabilizes; class; module R)
open import JoinCompositionClass using (mark-path)
open import Cubical.HITs.Susp using (suspFun; suspFunComp)
import StemSeven.EtaPre as Pre
open import HigherStems.ScalarComposition using (degree; source-degree)
import EvenPullback

private
  module W = Sq.On Hopf.projection Hopf.spherical using (module S; suspended)
  module On = Test (W.S.pointed 9) (W.S.pointed 16)
    (W.suspended 10) (W.suspended 17) using (module Through)
  other = Sphere.Initial.other-degree 31

  abstract
    mark : class 2 ≡ ST.∣ W.S.pointed 9 ∘∙ W.S.pointed 16 ∣₂
    mark = mark-path 30 15 (representative 2) (W.S.pointed 9 ∘∙ W.S.pointed 16)
      (sym (cong fst (Pre.With.to-normal (representative 1)))
       ∙ cong suspFun (sym (cong fst (Pre.With.to-normal σ²)))
       ∙ cong suspFun (suspFunComp (fst (W.S.pointed 7)) (fst (W.S.pointed 14)))
       ∙ suspFunComp (fst (W.S.pointed 8)) (fst (W.S.pointed 15)))

EmptyAt : Pointed₀ → ℕ → Type₀
EmptyAt A n = (x : coHomRed n ℤ/2 A) → x ≡ 0ₕ∙ n

abstract
  no-factor : {A : Pointed₀} (a : S₊∙ 32 →∙ A) (u : A →∙ S₊∙ 18) →
    ((x : coHomRed 32 ℤ/2 A) → coHomFun∙ 32 a x ≡ 0ₕ∙ 32) →
    EmptyAt A 18 → EmptyAt A 25 → EmptyAt A 29 →
    ¬ class 2 ≡ ST.∣ u ∘∙ a ∣₂
  no-factor a u kill h i j e = PT.rec isProp⊥
    (λ p → On.Through.impossible a u (λ x → cong (λ z → fst z x) p) kill h i j)
    (Iso.fun ST.PathIdTrunc₀Iso (sym mark ∙ e))

  no-half : (x : fst (R.G 2)) → ¬ class 2 ≡ pos 2 ℤ[ R.G 2 ]· x
  no-half = ST.elim (λ _ → isProp→isSet (Cubical.Relation.Nullary.isProp¬ _)) λ u e →
    no-factor (degree 31 2) u (EvenPullback.At.zero 30)
      (other 17 (<→≢ (13 , refl))) (other 24 (<→≢ (6 , refl)))
      (other 28 (<→≢ (2 , refl)))
      (e ∙ sym (source-degree 31 2 u))

  indivisible : (x : fst (R.G 0)) → ¬ value ≡ pos 2 ℤ[ R.G 0 ]· x
  indivisible x e = no-half (fst (fst (R.stabilize 2)) x)
    (sym (stabilizes 2) ∙ cong (fst (fst (R.stabilize 2))) e
      ∙ homPresℤ· (GroupEquiv→GroupHom (R.stabilize 2)) x (pos 2))

  indivisible-at : (k : ℕ) (x : fst (R.G k)) → ¬ class k ≡ pos 2 ℤ[ R.G k ]· x
  indivisible-at k x e = indivisible (fst down x)
    (sym (retEq (fst (R.stabilize k)) value)
      ∙ cong (fst down) (stabilizes k ∙ e)
      ∙ homPresℤ· down x (pos 2))
    where
    down : Cubical.Algebra.Group.Morphisms.GroupHom (R.G k) (R.G 0)
    down = GroupEquiv→GroupHom (invGroupEquiv (R.stabilize k))
