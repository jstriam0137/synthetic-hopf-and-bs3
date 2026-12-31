{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenEtaSquare where

-- The marked ησ² relation, on spheres and on the Postnikov section.

open import Cubical.Foundations.Prelude

private module OddStableSquare where
  -- A uniform null-Hopf relation in the seventh stem.
  -- No generator choices are needed in either degree one or seven.

  import Cubical.HITs.PropositionalTruncation as PT

  private module JoinSquareNull where
    -- The two intermediate join charts can differ by a sign.
    -- A reflection slides through the second suspension, so either
    -- chart gives the same assertion of nullity.

    open import Cubical.Foundations.Pointed using (Pointed₀; typ; pt; _→∙_; const∙)
    open import Cubical.Foundations.Isomorphism using (Iso)
    import Cubical.HITs.Join as J

    private module JoinSquareAction where
      -- Passing from the smash square to the join square introduces
      -- one suspension. Its interaction with any map into ΩS²¹ is null.
      open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
      open import Cubical.HITs.Susp using (north; south; merid; Susp; Susp∙; suspFun; ΩSuspAdjointIso)
      open import Cubical.HITs.SmashProduct.Base using (SmashJoinIso)
      import Cubical.HITs.Truncation as Tr
      open import Cubical.Homotopy.Loopspace using (Ω)
      open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
      open import SmashSquareAction using (W; module At)

      Source = J.join (S₊ 17) (S₊ 17)
      Target = J.join (S₊ 10) (S₊ 10)

      private
        module Work (f : S₊∙ 17 →∙ S₊∙ 10) (h : Target → typ W) where
          module A = At f
          module P = A.P
          T : Pointed₀
          T = S₊ 10 , fst f north
          module I = Iso (SmashJoinIso {A = S₊∙ 17} {B = S₊∙ 17})
          module K = Iso (SmashJoinIso {A = T} {B = T})
          module U = Iso (ΩSuspAdjointIso {A = P.A.P∙} {B = W})
          module V = Iso (ΩSuspAdjointIso {A = P.C.P∙} {B = W})
          square = J.join→ (fst f) (fst f)

          private
            abstract
              square-map : (x : Source) → suspFun P.square (I.inv x) ≡ K.inv (square x)
              square-map (J.inl x) = refl
              square-map (J.inr y) = refl
              square-map (J.push x y i) = refl

              map-point : PT.∥ h (K.fun north) ≡ pt W ∥₁
              map-point = Tr.rec PT.squash₁ PT.∣_∣₁ (fst (isConnectedPath 1
                (isConnectedPath 2 (isConnectedSubtr 3 19 (sphereConnected 21)) north north)
                (h (K.fun north)) refl))

            module Based (p : h (K.fun north) ≡ pt W) where
              g : Susp∙ P.C.P →∙ W
              g = (λ x → h (K.fun x)) , p

              k = V.inv g

              abstract
                compare : (x : Susp P.A.P) →
                  fst (U.fun (A.H.K.pre k)) x ≡ fst (V.fun k) (suspFun P.square x)
                compare north = refl
                compare south = refl
                compare (merid x i) = refl

                done : A.H.K.pre k ≡ const∙ _ _ → (x : Source) → h (square x) ≡ pt W
                done r x = sym (compare (I.inv x)
                  ∙ cong (fst (V.fun k)) (square-map x)
                  ∙ cong (λ z → fst z (K.inv (square x))) (V.sec g)
                  ∙ cong h (K.sec (square x)))
                  ∙ cong (λ z → fst (U.fun z) (I.inv x)) r ∙ last (I.inv x)
                  where
                  last : (x : Susp P.A.P) → fst (U.fun (const∙ _ _)) x ≡ pt W
                  last north = refl
                  last south = refl
                  last (merid x i) = refl

          abstract
            null : PT.∥ ((x : Source) → h (square x) ≡ pt W) ∥₁
            null = PT.rec PT.squash₁ (λ p → PT.map (Based.done p) (A.kill (Based.k p))) map-point

      abstract
        kills : (f : S₊∙ 17 →∙ S₊∙ 10) (h : Target → typ W) →
          PT.∥ ((x : Source) → h (J.join→ (fst f) (fst f) x) ≡ pt W) ∥₁
        kills = Work.null

    open import Cubical.Foundations.Function using (_∘_; idfun)
    open import Cubical.Foundations.Equiv using (invEq; invEquiv; compEquiv; retEq; secEq)
    open import Cubical.Data.Bool.Base using (Bool; false; true)
    open import Cubical.HITs.Sn using (S₊; S₊∙)
    open import Cubical.HITs.Susp using (north; south; merid; suspFun; ΩSuspAdjointIso)
    open import StemSeven.JamesJoin using (chart; left; natural; natural-left; up)
    open import SphereChartSign using (act; module On)
    open import TurnAdjunction using (pointed)
    open import SmashSquareAction using (W)
    module Q = JoinSquareAction

    module At (f : S₊∙ 17 →∙ S₊∙ 10) where
      lower-factor : S₊ 28 → S₊ 21
      lower-factor = up 11 (fst f)
      upper-factor : S₊ 35 → S₊ 28
      upper-factor = up 18 (fst f)
      product : S₊ 35 → S₊ 21
      product = lower-factor ∘ upper-factor

      private
        F = J.join→ (fst f) (idfun (S₊ 17))
        G = J.join→ (idfun (S₊ 10)) (fst f)
        c = chart 17 (S₊ 17)
        m = chart 17 (S₊ 10)
        n = left 10 (S₊ 17)
        d = left 10 (S₊ 10)
        overlap-map = compEquiv (invEquiv m) n

        abstract
          square : (x : Q.Source) → J.join→ (fst f) (fst f) x ≡ G (F x)
          square (J.inl x) = refl
          square (J.inr y) = refl
          square (J.push x y i) = refl

          reflect : (b : Bool) (x : S₊ 28) →
            act 21 b (lower-factor (act 28 b x)) ≡ lower-factor x
          reflect false x = refl
          reflect true north = refl
          reflect true south = refl
          reflect true (merid x i) = refl

          compare : (b : Bool) → fst overlap-map ≡ act 28 b → (x : Q.Source) →
            act 21 b (fst d (J.join→ (fst f) (fst f) x)) ≡ product (fst c x)
          compare b p x = cong (act 21 b) (cong (fst d) (square x)
            ∙ natural-left 10 (fst f) (F x)
            ∙ cong lower-factor (cong (fst n) (sym (retEq m (F x)))
              ∙ funExt⁻ p (fst m (F x))
              ∙ cong (act 28 b) (natural 17 (fst f) x)))
            ∙ reflect b (upper-factor (fst c x))

          zero : (h : S₊ 21 → typ W) → PT.∥ ((x : S₊ 35) → h (product x) ≡ pt W) ∥₁
          zero h = PT.rec PT.squash₁ (λ { (b , p) →
            PT.map (λ q x → cong h (sym (cong product (secEq c x))
              ∙ sym (compare b p (invEq c x))) ∙ q (invEq c x))
              (Q.kills f (h ∘ act 21 b ∘ fst d)) }) (On.sign 26 overlap-map)

        module E = Iso (ΩSuspAdjointIso {A = S₊∙ 21} {B = S₊∙ 21})

      abstract
        after : (h : S₊∙ 22 →∙ S₊∙ 21) →
          PT.∥ ((x : S₊ 36) → fst h (suspFun product x) ≡ north) ∥₁
        after h = PT.map (λ p x → sym (cong (λ z → fst z (suspFun product x)) (E.sec h))
          ∙ end p x) (zero (fst (E.inv h)))
          where
          end : ((x : S₊ 35) → fst (E.inv h) (product x) ≡ pt W) →
            (x : S₊ 36) → fst (E.fun (E.inv h)) (suspFun product x) ≡ north
          end p north = refl
          end p south = refl
          end p (merid x i) j = p x j i

  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Foundations.Pointed using (_→∙_; _∘∙_)
  open import Cubical.Foundations.Isomorphism using (isoFunInjective)
  open import Cubical.Foundations.Equiv using (equivToIso)
  open import Cubical.Data.Nat.Base using (ℕ; suc; zero)
  open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
  open import Cubical.HITs.Susp using (north; suspFun; suspFun∙; suspFunComp)
  open import Cubical.HITs.SetTruncation using (∣_∣₂; isSetSetTrunc)
  open import Cubical.Homotopy.Group.Base using (1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import StableStems.Range using (module Stem)
  open import StemSeven.JamesJoin using (up)
  open import SuspendedClasses using (normalize)
  open import TurnAdjunction using (pointed)
  module JamesStep = JoinSquareNull

  private
    module H = Stem 15
    module R = Stem 14

    ordinary : (k : ℕ) → H.Representative 0 → H.Representative k
    ordinary zero g = g
    ordinary (suc k) g = suspFun∙ (fst (ordinary k g))

    abstract
      compose : (n : ℕ) {A B C : Type₀} (f : B → C) (g : A → B) →
        up n (f ∘ g) ≡ up n f ∘ up n g
      compose zero f g = refl
      compose (suc n) f g = cong suspFun (compose n f g) ∙ suspFunComp (up n f) (up n g)

      raised : (k : ℕ) (g : H.Representative 0) →
        fst (ordinary k g) ≡ fst (H.suspend g k)
      raised zero g = refl
      raised (suc k) g = cong suspFun (raised k g)
        ∙ cong fst (normalize (H.index k) (H.suspend g k))

      twice : (g : R.Representative 0) → fst (R.suspend g 2) ≡ up 2 (fst g)
      twice g = sym (cong fst (normalize 30 (suspMap 29 g)))
        ∙ cong suspFun (sym (cong fst (normalize 29 g)))

      reflect : (g : H.Representative 0) →
        ((x : S₊ 36) → up 4 (fst g) x ≡ north) → ∣ g ∣₂ ≡ 1π' 32
      reflect g p = isoFunInjective (equivToIso (fst (H.stabilize 4))) _ _
        (H.on-representative g 4
          ∙ cong ∣_∣₂ (pointed (H.suspend g 4) λ x → sym (funExt⁻ (raised 4 g) x) ∙ p x)
          ∙ sym (IsGroupHom.pres1 (snd (H.stabilize 4))))

  module For (f : S₊ 16 → S₊ 9) where
    square : R.Representative 0
    square = up 7 f ∘ up 14 f , refl

    private
      module A = JamesStep.At (suspFun∙ f)
      g : (S₊∙ 18 →∙ S₊∙ 17) → H.Representative 0
      g h = h ∘∙ R.suspend square 2

      abstract
        inner : up 4 (fst (R.suspend square 2)) ≡ suspFun A.product
        inner = cong (up 4) (twice square)
          ∙ cong suspFun (compose 5 (up 7 f) (up 14 f))

        outer : (h : S₊∙ 18 →∙ S₊∙ 17) →
          up 4 (fst (g h)) ≡ up 4 (fst h) ∘ suspFun A.product
        outer h = compose 4 (fst h) (fst (R.suspend square 2)) ∙ cong (up 4 (fst h) ∘_) inner

    abstract
      zero-product : (h : S₊∙ 18 →∙ S₊∙ 17) → ∣ g h ∣₂ ≡ 1π' 32
      zero-product h = PT.rec (isSetSetTrunc _ _)
        (λ p → reflect (g h) λ x → funExt⁻ (outer h) x ∙ p x)
        (A.after (up 4 (fst h) , refl))

open import Cubical.HITs.Susp using (suspFun)
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import SpectrumCharts using (G; from-base)
open SpectrumCharts.Products using (image)
open import FifteenSpectrumSigns using
  (module EtaLeft; module EtaRight; module SigmaLeft; module SigmaRight; eta-sign; sigma-sign)
open import MarkedProducts using (ση)
import BS3OctonionicProjection as Hopf
module Geometric = OddStableSquare
import FifteenEta as Eta
import FifteenSigma as Sigma
import MarkedSigmaSquare as Square

private
  module A = GroupStr (snd (G 15 0))

abstract
  vanishes : Eta.ησ² ≡ 1π' 32
  vanishes = Geometric.For.zero-product (suspFun (fst Hopf.projection)) Eta.η₁₇

  section : image 15 0 Eta.ησ² ≡ A.1g
  section = cong (image 15 0) vanishes ∙ IsGroupHom.pres1 (snd (from-base 15 0))

  left : EtaLeft.product Eta.hopf (image 14 1 Square.value) ≡ A.1g
  left = Eta.square ∙ section

  right : EtaRight.product (image 14 1 Square.value) Eta.hopf ≡ A.1g
  right = eta-sign Eta.hopf (image 14 1 Square.value) ∙ left

  sigma-left : SigmaLeft.product Sigma.octonionic (image 8 7 ση) ≡ A.1g
  sigma-left = Sigma.sigma-eta ∙ section

  sigma-right : SigmaRight.product (image 8 7 ση) Sigma.octonionic ≡ A.1g
  sigma-right = sigma-sign Sigma.octonionic (image 8 7 ση) ∙ sigma-left
