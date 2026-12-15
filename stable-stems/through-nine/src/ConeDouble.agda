{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ConeDouble where

-- For V lifting ν into the two-cell cone of η, prove 2(Vν) ≠ 0.
-- A nullhomotopy would extend Vν over a Moore space. The cone of that
-- extension would have cells 10,12,19,20 and contradict ConeSecondary.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (≤-trans; ≤-sucℕ; _≤_; ≤-refl; <→≢; suc-≤-suc; zero-≤)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (discreteFin)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Empty as Empty using (⊥; isProp⊥)
open import Cubical.Relation.Nullary using (¬_; yes; no)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base using (1π'; π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; cofiber-map∙; connecting∙)
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import HopfInvariantOne.Geometry.InitialCoordinateParity as Parity
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness)
import HopfInvariantOne.Geometry.DetectedSquareOnBottom as Detect
import HopfInvariantOne.Geometry.DegreeTwoSquareDetection as Double
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; module Connecting)
import FourCell
open FourCell.At using (gap; restrict-inj; connect-inj)
open import ConeSecondary using (K; H; Gap; module On)
import ConeComparison
import ConePrimary

private
  open ST using (∣_∣₂)
  open IsGroupHom
  off = Sphere.Initial.other-degree
  module P = Parity.Sphere 8
  module U = Exact.Functor ℤ/2 10

  -- Choose a representative of the extension only within a proposition.
  extend : {A B : Pointed₀} (f : A →∙ B) → Gap A 10 → (z : H 10 B) →
    PT.∥ Σ[ t ∈ (PointedArrow.Cofiber f →∙ K) ] coHomFun∙ 10 (PointedArrow.quotient f) ∣ t ∣₂ ≡ z ∥₁
  extend f vanish z = PT.rec PT.squash₁ (λ { (v , p) → represent v p })
    (Exact.Exact.kernel-to-image f ℤ/2 10 z (vanish _))
    where
    represent : (v : H 10 (PointedArrow.Cofiber f)) →
      coHomFun∙ 10 (PointedArrow.quotient f) v ≡ z →
      PT.∥ Σ[ t ∈ (PointedArrow.Cofiber f →∙ K) ] coHomFun∙ 10 (PointedArrow.quotient f) ∣ t ∣₂ ≡ z ∥₁
    represent = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → PT.squash₁)) λ t p → PT.∣ t , p ∣₁

  separate : {A : Type₀} → A ≃ Fin 2 → (a b : A) → ¬ (¬ (a ≡ b)) → a ≡ b
  separate c a b nn with discreteFin (fst c a) (fst c b)
  ... | yes eq = sym (retEq c a) ∙ cong (invEq c) eq ∙ retEq c b
  ... | no ne = Empty.rec (nn (λ p → ne (cong (fst c) p)))

  module Moore (two : S₊∙ 18 →∙ S₊∙ 18)
    (witness : PT.∥ Double.Detected 17 (fst two) ∥₁) where
    module M = PointedArrow two
    module D = Detect.At 16 17 1 ≤-refl (suc-≤-suc zero-≤) two
    abstract
      sq : (w : H 18 M.Cofiber) → SqRed⁺ 18 1 w ≡ 0ₕ∙ 19 → w ≡ 0ₕ∙ 18
      sq w p = restrict-inj two 17 (off 17 16 (<→≢ (0 , refl))) w
        (separate {A = H 18 (S₊∙ 18)} (fst (Parity.Sphere.coefficient 16))
          (coHomFun∙ 18 M.quotient w) (0ₕ∙ 18) λ nz →
          PT.rec isProp⊥ (λ t → D.detects t w nz p) witness)

      below : (d : ℕ) → suc (suc d) ≤ 17 → Gap M.Cofiber (suc (suc d))
      below d lt = gap two (suc d) (off 17 d (<→≢ (≤-trans lt (1 , refl))))
        (off 17 (suc d) (<→≢ (suc-≤-suc lt)))

  -- The ordinary degree-two map represents addition of the identity to
  -- itself, so no orientation comparison for sphere degree is required.
  twice : (n : ℕ) {B : Pointed₀} (w : S₊∙ (suc n) →∙ B) →
    ∣ w ∘∙ Double.doubling n ∣₂ ≡ pos 2 ℤ[ π'Gr n B ]· ∣ w ∣₂
  twice n {B} w = pres· (snd (π'∘∙Hom n w)) ∣ idfun∙ (S₊∙ (suc n)) ∣₂ ∣ idfun∙ (S₊∙ (suc n)) ∣₂
    ∙ cong₂ (GroupStr._·_ (snd (π'Gr n B))) unit
      (unit ∙ sym (GroupStr.·IdR (snd (π'Gr n B)) ∣ w ∣₂))
    where
    unit = cong ∣_∣₂ (∘∙-idˡ w)

module Obstruction (two : S₊∙ 18 →∙ S₊∙ 18)
  (witness : PT.∥ Double.Detected 17 (fst two) ∥₁)
  (η : S₊∙ 11 →∙ S₊∙ 10) (V : S₊∙ 15 →∙ PointedArrow.Cofiber η)
  (h : S₊∙ 18 →∙ S₊∙ 15) {i : 2 ≤ 10} {j : 4 ≤ 12} {k : 4 ≤ 16}
  (first : Witness (PointedArrow.Cofiber η) 10 2 i)
  (second : Witness (PointedArrow.Cofiber (connecting∙ (fst η) ∘∙ V)) 12 4 j)
  (third : Witness (PointedArrow.Cofiber (suspMap 17 h)) 16 4 k) where
  private
    module M = PointedArrow two
    module Top = Moore two witness
    module E = ConeComparison.Lower.At η
    module Y = PointedArrow V
    module Q = ConeComparison.Compare V h
    module N = E.Lift V first second
    B = E.B
    w = V ∘∙ h
    module D = PointedArrow w

    module Extension (b : M.Cofiber →∙ B) (e : b ∘∙ M.quotient ≡ w) where
      module X = PointedArrow b
      module L = LES.Sequence b ℤ/2 18
      S = X.Cofiber

      abstract
        g₁ : Gap S 11
        g₁ = gap b 10 (Top.below 8 (7 , refl)) E.eleven
        g₃ : Gap S 13
        g₃ = gap b 12 (Top.below 10 (5 , refl)) (E.high 13 ≤-refl)
        g₄ : Gap S 14
        g₄ = gap b 13 (Top.below 11 (4 , refl)) (E.high 14 (1 , refl))
        g₆ : Gap S 16
        g₆ = gap b 15 (Top.below 13 (2 , refl)) (E.high 16 (3 , refl))
        g₇ : Gap S 17
        g₇ = gap b 16 (Top.below 14 (1 , refl)) (E.high 17 (4 , refl))
        g₈ : Gap S 18
        g₈ = gap b 17 (Top.below 15 ≤-refl) (E.high 18 (5 , refl))

        bockstein : (y : H 19 S) → SqRed⁺ 19 1 y ≡ 0ₕ∙ 20 → y ≡ 0ₕ∙ 19
        bockstein y z = PT.rec (ST.squash₂ _ _) (λ { (t , p) → sym p
          ∙ cong (fst L.connecting) (Top.sq t (connect-inj b 19 (E.high 19 (6 , refl)) _
            (sym (Connecting.Sq-connecting b 18 1 t) ∙ cong (SqRed⁺ 19 1) p ∙ z)))
          ∙ pres1 (snd L.connecting) })
          (L.kernel-quotient-image-connecting y (E.high 19 (6 , refl) _))

      include : D.Cofiber →∙ S
      include = cofiber-map∙ (fst w) (fst b) (fst M.quotient) (λ v → v)
        (λ v → sym (cong (λ t → fst t v) e))

      module Classes (z : H 10 B) (nz : ¬ (z ≡ 0ₕ∙ 10))
        (x : S →∙ K) (px : coHomFun∙ 10 X.quotient ∣ x ∣₂ ≡ z)
        (y : Y.Cofiber →∙ K) (py : coHomFun∙ 10 Y.quotient ∣ y ∣₂ ≡ z) where
        private
          nonzero : ¬ (∣ y ∣₂ ≡ 0ₕ∙ 10)
          nonzero p = nz (sym py ∙ cong (coHomFun∙ 10 Y.quotient) p ∙ pres1 (snd (coHomHom∙ 10 Y.quotient)))

          module O = On x g₁ g₃ g₄ g₆ g₇ g₈ bockstein
            (ConePrimary.primary x (g₁ _) (g₃ _) (g₄ _) (g₈ _))

          -- D = C(Vν) is the common lower complex. Its new cell has
          -- dimension 19, so the bottom classes agree on all of D.
          agree : ∣ y ∘∙ Q.a ∣₂ ≡ ∣ x ∘∙ include ∣₂
          agree = isInjective→isMono (coHomHom∙ {G = ℤ/2} 10 D.quotient)
            (restrict-inj w 9 (off 17 8 (<→≢ (8 , refl))))
            {∣ y ∘∙ Q.a ∣₂} {∣ x ∘∙ include ∣₂}
            (U.compose D.quotient Q.a ∣ y ∣₂
              ∙ U.homotopy (Q.a ∘∙ D.quotient) Y.quotient (λ _ → refl) ∣ y ∣₂ ∙ py
              ∙ sym px ∙ sym (U.homotopy (include ∘∙ D.quotient) X.quotient (λ _ → refl) ∣ x ∣₂)
              ∙ sym (U.compose D.quotient include ∣ x ∣₂))

        abstract
          impossible : ⊥
          impossible = PT.rec isProp⊥ (λ p →
            O.Compare.obstruction Q.a include y (funExt⁻ (cong fst p)) (N.detects ∣ y ∣₂ nonzero)
              Q.gap₁₁ Q.gap₁₃ (Q.detects third E.high)) (Iso.fun ST.PathIdTrunc₀Iso agree)

      abstract
        impossible : ⊥
        impossible = PT.rec isProp⊥ (λ { (t , p) → contradiction ∣ t ∣₂
          (λ eq → P.fundamental-nonzero (sym p ∙ cong (coHomFun∙ 10 (PointedArrow.quotient η)) eq
            ∙ pres1 (snd (coHomHom∙ 10 (PointedArrow.quotient η))))) })
          (extend η (off 10 9 (<→≢ (0 , refl))) ∣ P.I.fundamental ∣₂)
          where
          contradiction : (z : H 10 B) → ¬ (z ≡ 0ₕ∙ 10) → ⊥
          contradiction z nz = PT.rec2 isProp⊥
            (λ { (x , px) (y , py) → Classes.impossible z nz x px y py })
            (extend b (Top.below 8 (7 , refl)) z)
            (extend V (off 14 9 (<→≢ (4 , refl))) z)

  abstract
    no-extension : ¬ (∣ w ∘∙ two ∣₂ ≡ 1π' 18)
    no-extension z = PT.rec isProp⊥ (λ p → Extension.impossible (M.specified-extension w p)
      (M.specified-extension-codomain w p)) (Iso.fun ST.PathIdTrunc₀Iso z)

module Test (η : S₊∙ 11 →∙ S₊∙ 10) (V : S₊∙ 15 →∙ PointedArrow.Cofiber η)
  (h : S₊∙ 18 →∙ S₊∙ 15) {i : 2 ≤ 10} {j : 4 ≤ 12} {k : 4 ≤ 16}
  (first : Witness (PointedArrow.Cofiber η) 10 2 i)
  (second : Witness (PointedArrow.Cofiber (connecting∙ (fst η) ∘∙ V)) 12 4 j)
  (third : Witness (PointedArrow.Cofiber (suspMap 17 h)) 16 4 k) where
  abstract
    double-nonzero : ¬ (pos 2 ℤ[ π'Gr 17 (PointedArrow.Cofiber η) ]· ∣ V ∘∙ h ∣₂ ≡ 1π' 18)
    double-nonzero z = Obstruction.no-extension (Double.doubling 17)
      (Double.first-stage-degree-two 16) η V h first second third (twice 17 (V ∘∙ h) ∙ z)
