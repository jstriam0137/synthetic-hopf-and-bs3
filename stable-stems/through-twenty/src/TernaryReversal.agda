{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TernaryReversal where

-- Reverse the ternary bracket against S⁴⁷. The even exchange
-- theorem reflects the full image of S⁵, including indeterminacy.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T

private module HighFive where
  -- The stable S⁵ image at S¹⁷ is invariant under every self-map of
  -- the source. Desuspend the self-map in stem zero and use naturality.
  open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
  open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; _∸_; +∸)
  open import Cubical.Tactics.NatSolver using (solveℕ!)
  open import Cubical.Algebra.Group.MorphismProperties using (compSurjective; GroupEquiv→GroupHom)
  open import Cubical.HITs.Susp using (suspFun∙)
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isSurjective; GroupEquiv)
  open import StableStems.Range using (module Stem; suspension-step)
  open import SuspensionComposition using (iterate; raise; module Post)
  open import FourteenthUpper using (from-five)
  open IsGroupHom

  X = Stem.G 14 1
  high = iterate 18 4 12
  Image = isInIm high

  private
    module A = GroupStr (snd (π'Gr 18 (S₊∙ 5)))
    module B = GroupStr (snd X)
    e = fst (Stem.step 14 0)
    step : (k : ℕ) → GroupEquiv (π'Gr (k + 18) (S₊∙ (suc (k + 18))))
      (π'Gr (suc (k + 18)) (S₊∙ (suc (suc (k + 18)))))
    step k = suspension-step (k + 18) (k + 18) (k + 17)
      (cong (_∸ (k + 18)) expanded ∙ +∸ ((k + 17) + 2) (k + 18))
      where
      expanded : (k + 18) + suc (k + 18) ≡ ((k + 17) + 2) + (k + 18)
      expanded = solveℕ!

    abstract
      onto : (k : ℕ) → isSurjective (iterate 18 18 k)
      onto zero x = T.∣ x , refl ∣₁
      onto (suc k) = compSurjective (iterate 18 18 k) (GroupEquiv→GroupHom (step k))
        (onto k) (λ x → T.∣ invEq (fst (step k)) x , secEq (fst (step k)) x ∣₁)

      represent : (h : S₊∙ 31 →∙ S₊∙ 31) (y : π' 19 (S₊∙ 5)) →
        Image (ST.map (_∘∙ h) (fst high y))
      represent h = ST.elim (λ _ → isProp→isSet T.squash₁) λ f →
        T.map (λ { (v , t) → fst (π'∘∙Hom 18 f) v ,
          Post.natural 18 18 4 f 12 v ∙ cong (fst (π'∘∙Hom 30 (raise 18 4 12 f))) t })
          (onto 12 ∣ h ∣₂)

  abstract
    along : (h : S₊∙ 31 →∙ S₊∙ 31) (x : fst X) →
      Image x → Image (ST.map (_∘∙ h) x)
    along h x = T.rec T.squash₁ λ { (v , t) →
      subst (λ y → Image (ST.map (_∘∙ h) y)) t (represent h v) }

    pre : (h : S₊∙ 30 →∙ S₊∙ 30) (x : fst X) →
      Image x → Image (ST.map (_∘∙ suspFun∙ (fst h)) x)
    pre h = along (suspFun∙ (fst h))

    inverse : (x : fst X) → Image x → Image (B.inv x)
    inverse x = T.map λ { (v , t) → A.inv v , presinv (snd high) v ∙ cong B.inv t }

    reflect : (x : fst (Stem.G 14 0)) → Image (fst e x) → isInIm from-five x
    reflect x = T.map λ { (v , t) →
      v , sym (retEq e (fst from-five v)) ∙ cong (invEq e) t ∙ retEq e x }

private module TernaryOpposite where
  -- Reverse the ternary bracket into ⟨α,3,β⟩ in the stable range.
  -- Its defining maps shift through S⁵ and S⁸. The indeterminacy comes
  -- from the fourth and eleventh stems, so one low value suffices.
  open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
  open import Cubical.Data.Nat.Base using (ℕ; suc; zero; _+_)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isSurjective; GroupEquiv)
  open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StableStems.Range using (module Stem)
  open import VanishingClient using (fourth)
  open import SuspensionComposition using (S; raise; iterate; module Post)
  open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
  import HigherStems.Toda as Toda
  import HigherStems.TodaNullVariation as Variation
  import HigherStems.TodaNaturality as Natural
  import TodaRaise
  import TodaCoset
  import OddTenth
  import StemSeven.TorsionTransfer
  import ElevenStability
  open IsGroupHom

  pairs : ℕ → ℕ
  pairs zero = 0
  pairs (suc k) = suc (suc (pairs k))

  module Even {m n d : ℕ} (a : ℕ) (f : S n →∙ S d) (h : S m →∙ S n) where
    shift : (k : ℕ) → π' (suc (suc m)) (S d) → π' (suc (suc (pairs k + m))) (S (pairs k + d))
    shift zero x = x
    shift (suc k) x = fst (iterate (suc (pairs k + m)) (pairs k + d) 2) (shift k x)

    abstract
      send : (k : ℕ) (x : π' (suc (suc m)) (S d)) → Toda.Bracket.Member f (degree n a) h x →
        Toda.Bracket.Member (raise n d (pairs k) f) (degree (pairs k + n) a)
          (raise m n (pairs k) h) (shift k x)
      send zero x p = p
      send (suc k) x p =
        let module D = TodaRaise.Twice {pairs k + m} {pairs k + n} {pairs k + d} a (raise n d (pairs k) f) (raise m n (pairs k) h)
        in D.send (shift k x) (send k x p)

  F = S₊∙ 20 →∙ S₊∙ 17
  G = S₊∙ 30 →∙ S₊∙ 20
  X = π'Gr 30 (S₊∙ 17)
  P = π'Gr 19 (S₊∙ 17)
  Q = π'Gr 29 (S₊∙ 20)
  private
    abstract
      reflect-three : {A B : Group₀} (e : GroupEquiv A B) (v : fst A) (w : fst B) →
        fst (fst e) v ≡ w → pos 3 ℤ[ B ]· w ≡ GroupStr.1g (snd B) →
        pos 3 ℤ[ A ]· v ≡ GroupStr.1g (snd A)
      reflect-three {A} {B} e v w t q =
        sym (retEq (fst e) (pos 3 ℤ[ A ]· v))
        ∙ cong (invEq (fst e)) (homPresℤ· (GroupEquiv→GroupHom e) v (pos 3)
          ∙ cong (pos 3 ℤ[ B ]·_) t ∙ q ∙ sym (pres1 (snd e)))
        ∙ retEq (fst e) (GroupStr.1g (snd A))

      drop-three : {A B : Group₀} (e : GroupEquiv A B) (w : fst B) →
        pos 3 ℤ[ B ]· w ≡ GroupStr.1g (snd B) →
        T.∥ Σ[ v ∈ fst A ] (pos 3 ℤ[ A ]· v ≡ GroupStr.1g (snd A)) × (fst (fst e) v ≡ w) ∥₁
      drop-three e w p = T.∣ invEq (fst e) w ,
        reflect-three e (invEq (fst e) w) w (secEq (fst e) w) p , secEq (fst e) w ∣₁

    module A = GroupStr (snd X)
    module B = GroupStr (snd P)
    module C = GroupStr (snd Q)
    module Odd = OddTenth.Odd 1 using (module Killed; module Map)
    module D = Odd.Map
    d = degree 19 3
    Source = S₊∙ 8 →∙ S₊∙ 5
    Target = S₊∙ 17 →∙ S₊∙ 7
    T₇ = π'Gr 16 (S₊∙ 7)
    T₈ = π'Gr 17 (S₊∙ 8)

    high = Stem.stabilize 10 8
    module Onto = Odd.Killed.Cover 2 (StemSeven.TorsionTransfer.two 1) OddTenth.cokernel
      using (surjective)
    stable-eq = Stem.stabilize 3 12

    abstract
      odd-lift : (y : fst (Stem.G 10 0)) → pos 3 ℤ[ Stem.G 10 0 ]· y ≡ 1π' 22 →
        T.∥ Σ[ v ∈ fst T₇ ] (pos 3 ℤ[ T₇ ]· v ≡ 1π' 17) × (fst (iterate 16 6 5) v ≡ y) ∥₁
      odd-lift y t = T.map (λ { ((v , r) , e) → v , r , cong fst e }) (Onto.surjective (y , t))

      shift-lift : (g : G) → pos 3 ℤ[ Q ]· ∣ g ∣₂ ≡ C.1g →
        T.∥ Σ[ v ∈ fst T₇ ] (pos 3 ℤ[ T₇ ]· v ≡ 1π' 17) × (fst (iterate 16 6 13) v ≡ ∣ g ∣₂) ∥₁
      shift-lift g p = T.rec T.squash₁ (λ { (y , r , e) →
        T.map (λ { (v , t , s) → v , t , cong (fst (fst high)) s ∙ e }) (odd-lift y r) })
        (drop-three high ∣ g ∣₂ p)

      right-lift : (g : G) → pos 3 ℤ[ Q ]· ∣ g ∣₂ ≡ C.1g →
        T.∥ Σ[ b ∈ Target ] (pos 3 ℤ[ T₇ ]· ∣ b ∣₂ ≡ 1π' 17)
          × (∣ raise 16 6 13 b ∣₂ ≡ ∣ g ∣₂) ∥₁
      right-lift g p = T.rec T.squash₁ (λ { (v , t , r) → realize v t r }) (shift-lift g p)
        where
        realize : (v : fst T₇) → pos 3 ℤ[ T₇ ]· v ≡ 1π' 17 → fst (iterate 16 6 13) v ≡ ∣ g ∣₂ →
          T.∥ Σ[ b ∈ Target ] (pos 3 ℤ[ T₇ ]· ∣ b ∣₂ ≡ 1π' 17)
            × (∣ raise 16 6 13 b ∣₂ ≡ ∣ g ∣₂) ∥₁
        realize = ST.elim (λ _ → isProp→isSet (λ _ _ → funExt λ _ → funExt λ _ → T.squash₁ _ _))
          (λ b p q → T.∣ b , p , q ∣₁)

      left-lift : (f : F) → pos 3 ℤ[ P ]· ∣ f ∣₂ ≡ B.1g →
        T.∥ Σ[ a ∈ Source ] (pos 3 ℤ[ π'Gr 7 (S₊∙ 5) ]· ∣ a ∣₂ ≡ 1π' 8)
          × (∣ raise 7 4 12 a ∣₂ ≡ ∣ f ∣₂) ∥₁
      left-lift f p = realize (invEq (fst stable-eq) ∣ f ∣₂) (secEq (fst stable-eq) ∣ f ∣₂)
        where
        realize : (v : π' 8 (S₊∙ 5)) → fst (fst stable-eq) v ≡ ∣ f ∣₂ →
          T.∥ Σ[ a ∈ Source ] (pos 3 ℤ[ π'Gr 7 (S₊∙ 5) ]· ∣ a ∣₂ ≡ 1π' 8)
            × (∣ raise 7 4 12 a ∣₂ ≡ ∣ f ∣₂) ∥₁
        realize = ST.elim (λ _ → isProp→isSet (λ _ _ → funExt λ _ → T.squash₁ _ _)) λ a r →
          T.∣ a , reflect-three stable-eq ∣ a ∣₂ ∣ f ∣₂ r p , r ∣₁

      onto : isSurjective (iterate 18 7 12)
      onto v = let e = fst (Stem.stabilize 11 7) in T.map (λ { (z , p) →
        fst (iterate 15 4 3) z , cong (fst e) p ∙ secEq e v })
        (ElevenStability.onto (invEq e v))

    module Lifted (a : Source) (b : Target) where
      c = suspMap 16 b
      f = raise 7 4 12 a
      g = raise 17 7 12 c
      E = iterate 18 4 12
      module V = GroupStr (snd (π'Gr 18 (S₊∙ 5)))
      module Low = Toda.Bracket a (degree 7 3) c using (Member; from-null-classes)
      module High = Toda.Bracket f d g using (Member)
      module Diff = TodaCoset.For f d g using (difference; post; pre)

      abstract
        -- The fourth stem vanishes and all eleventh-stem classes lift
        -- through S⁸. Thus the whole coset descends with its base value.
        coset : (z : π' 19 (S₊∙ 5)) → Low.Member z →
          (x : fst X) → High.Member x → isInIm E x
        coset z t x m = T.rec T.squash₁ (λ { (v , w , eq) → T.map (λ { (r , p) →
          z V.· fst (π'∘∙Hom 18 a) r , pres· (snd E) z _
          ∙ cong (fst E z A.·_) (Post.natural 18 7 4 a 12 r ∙ cong (fst Diff.post) p)
          ∙ sym (A.·IdL _) ∙ cong (A._· _) (sym (cong (fst Diff.pre)
            (isContr→isProp (fourth 11) v (1π' 21)) ∙ pres1 (snd Diff.pre))) ∙ eq })
          (onto w) }) (Diff.difference (_ , Even.send 3 a c 6 z t) (x , m))

        descend : pos 3 ℤ[ π'Gr 7 (S₊∙ 5) ]· ∣ a ∣₂ ≡ 1π' 8 →
          pos 3 ℤ[ T₇ ]· ∣ b ∣₂ ≡ 1π' 17 → (x : fst X) → High.Member x → isInIm E x
        descend u v x m = T.rec T.squash₁ (λ { (z , t) → coset z t x m })
          (Low.from-null-classes (source-degree 7 3 a ∙ u)
            (target-degree b 3 ∙ sym (homPresℤ· (suspMapπ'Hom {A = S₊∙ 7} 16) ∣ b ∣₂ (pos 3))
              ∙ cong (fst (suspMapπ'Hom {A = S₊∙ 7} 16)) v ∙ pres1 (snd (suspMapπ'Hom {A = S₊∙ 7} 16))))

  abstract
    from-five : (f : F) (g : G) → pos 3 ℤ[ P ]· ∣ f ∣₂ ≡ 1π' 20 →
      pos 3 ℤ[ Q ]· ∣ g ∣₂ ≡ 1π' 30 → (x : fst X) → Toda.Bracket.Member f d g x → isInIm (iterate 18 4 12) x
    from-five f g p q x m = T.rec2 T.squash₁
      (λ { (a , u , r) (b , v , t) → Lifted.descend a b u v x
        (Natural.SameRightClass.member (raise 7 4 12 a) d g (raise 16 6 13 b) (sym t) x
          (Variation.SameLeftClass.member f (raise 7 4 12 a) d g (sym r) x m)) })
      (left-lift f p) (right-lift g q)

open import Cubical.Data.Nat.Base using (ℕ) renaming (_·_ to _*_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Homotopy.Connected using (isConnectedSuc→isSurjection)
open import Cubical.Homotopy.Group.Base using (1π'; π'; π'Gr; π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HigherStems.ScalarComposition using (degree; source-degree)
open import SuspensionComposition using (iterate; raise)
open import FourteenthCriterion using (ZeroImage; NoThreeTorsion; module Complete)
import FourteenthTernaryBracket as Br
open import KappaMark using (ExponentTwo)
open TernaryOpposite using (F; G; P; Q; X; module Even)

open import FourteenthDescent using (Stable)
open import FourteenthUpper using (from-five)
open import FourteenthOctonion using (from-seven; A₇)
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
open import ThreeByThree using (Period)
open import StemThree.TwoPrimaryReadout using (multiply)
open import Cubical.Data.Unit using (tt)
open import StemSeven.JamesResidual using (module Cokernel)
import EvenExchange
import ReversedImage

import BetaSeven
import BetaOne as B
import HigherStems.Toda as Toda
import TodaReversal
import SphereDual
open IsGroupHom

private
  W = S₊∙ 47
  d = degree 26 3
  d' = degree 19 3
  module Dual = TodaReversal.Dual W using (homogeneous; pre)
  bottom = SphereDual.Sphere.chart 29 17
  middle = SphereDual.Sphere.chart 19 27
  top = SphereDual.Sphere.chart 16 30
  module Swap = EvenExchange.At 29 tt W using (reverse)
  module Compare = ReversedImage.At 29 bottom top using (module With)
  module Recover = Compare.With (Dual.homogeneous (S₊∙ 29))
    (SphereDual.maps-connected 29 15 30 (28 , refl)) (SphereDual.maps-connected 16 28 31 (1 , refl))
    Swap.reverse using (reflect)

  module At (b : S₊∙ 27 →∙ S₊∙ 17) (α : S₊∙ 30 →∙ S₊∙ 27)
    (p : pos 3 ℤ[ π'Gr 26 (S₊∙ 17) ]· ∣ b ∣₂ ≡ 1π' 27)
    (q : pos 3 ℤ[ π'Gr 29 (S₊∙ 27) ]· ∣ α ∣₂ ≡ 1π' 30) where
    module Triple = TodaReversal.For b d α W using (module Standard)
    module Standard = Triple.Standard (Dual.homogeneous (S₊∙ 26)) (Dual.homogeneous (S₊∙ 29))
      using (module Test)
    module Test = Standard.Test bottom using (module Realization)

    module Lifted (f : F) (g : G)
      (u : top ∘∙ f ≡ Dual.pre α ∘∙ middle)
      (v : middle ∘∙ g ≡ Dual.pre b ∘∙ bottom) where
      module R = Test.Realization f d' g middle middle top using (reverse)

      abstract
        first : pos 3 ℤ[ P ]· ∣ f ∣₂ ≡ 1π' 20
        first =
          (sym (source-degree 19 3 f)
            ∙ SphereDual.faithful (top ∘∙_) (SphereDual.maps-connected 16 28 20 (12 , refl))
              ∣ f ∘∙ degree 19 3 ∣₂ (1π' 20)
              (cong ∣_∣₂ (sym (∘∙-assoc top f (degree 19 3)) ∙ cong (_∘∙ degree 19 3) u)
                ∙ SphereDual.period 28 19 3 α middle (source-degree 29 3 α ∙ q)
                ∙ sym (cong ∣_∣₂ (snd (post∘∙ _ top)))))

        second : pos 3 ℤ[ Q ]· ∣ g ∣₂ ≡ 1π' 30
        second =
          (sym (source-degree 29 3 g)
            ∙ SphereDual.faithful (middle ∘∙_) (SphereDual.maps-connected 19 25 30 (8 , refl))
              ∣ g ∘∙ degree 29 3 ∣₂ (1π' 30)
              (cong ∣_∣₂ (sym (∘∙-assoc middle g (degree 29 3)) ∙ cong (_∘∙ degree 29 3) v)
                ∙ SphereDual.period 25 29 3 b bottom (source-degree 26 3 b ∙ p)
                ∙ sym (cong ∣_∣₂ (snd (post∘∙ _ middle)))))

        reverse : (x : fst X) → Toda.Bracket.Member b d α x → HighFive.Image x
        reverse x t = T.rec T.squash₁ (λ { (y , m , eq) →
          Recover.reflect HighFive.Image (λ _ → T.squash₁) HighFive.pre HighFive.inverse
            x y eq (TernaryOpposite.from-five f g first second y m) })
          (R.reverse (sym (cong ∣_∣₂ v))
            (cong ∣_∣₂ (SphereDual.Degree.commute W 25 19 3 middle)) (sym (cong ∣_∣₂ u))
            (SphereDual.lifts 19 25 30 (8 , refl)) (SphereDual.lifts 16 28 20 (12 , refl)) x t)

    abstract
      descend : (x : fst X) → Toda.Bracket.Member b d α x → HighFive.Image x
      descend x t = T.rec2 T.squash₁ (λ { (f , u) (g , v) → Lifted.reverse f g u v x t })
        (isConnectedSuc→isSurjection (SphereDual.maps-connected 16 28 20 (12 , refl)) (Dual.pre α ∘∙ middle))
        (isConnectedSuc→isSurjection (SphereDual.maps-connected 19 25 30 (8 , refl)) (Dual.pre b ∘∙ bottom))

  left = iterate 16 6 10
  right = iterate 19 16 10
  module C = Cokernel from-five (π'-comm 28 {A = S₊∙ 16}) using (kernel; kills; project)
  module V = GroupStr (snd Stable)

  abstract
    lower-bracket : (b : S₊∙ 17 →∙ S₊∙ 7) → ∣ b ∣₂ ≡ BetaSeven.β₁ →
      (x : fst A₇) → Toda.Bracket.Member b (degree 16 3) (B.α₁ 12) x →
      isInIm from-five (fst from-seven x)
    lower-bracket b r x m = HighFive.reflect (fst from-seven x)
      (At.descend (raise 16 6 10 b) (raise 19 16 10 (B.α₁ 12))
          (sym (homPresℤ· left ∣ b ∣₂ (pos 3))
            ∙ cong (fst left) (cong (pos 3 ℤ[ π'Gr 16 (S₊∙ 7) ]·_) r ∙ BetaSeven.three) ∙ pres1 (snd left))
          (sym (homPresℤ· right ∣ B.α₁ 12 ∣₂ (pos 3))
            ∙ cong (fst right) (B.three 12) ∙ pres1 (snd right))
          (fst (iterate 20 6 10) x) (Even.send 3 b (B.α₁ 12) 5 x m))

abstract
  through : {Z : Group₀} (r : GroupHom Stable Z) → Br.KillsFive r → Br.TestFor r
  through {Z} r kill b u x m = T.rec (GroupStr.is-set (snd Z) _ _)
    (λ { (y , t) → cong (fst r) (sym t) ∙ kill y }) (lower-bracket b u x m)

  doubles : (x : fst Stable) → isInIm from-five (pos 2 ℤ[ Stable ]· x)
  doubles x = C.kernel _ (Br.kills-doubles C.project kill (through C.project kill) x)
    where
    kill : Br.KillsFive C.project
    kill y = C.kills _ T.∣ y , refl ∣₁

  -- A period of the stable image of S⁵ annihilates every double.
  bound : (k : ℕ) → ((y : π' 19 (S₊∙ 5)) → Period k Stable (fst from-five y)) →
    (x : fst Stable) → Period (k * 2) Stable x
  bound k p x = multiply Stable x k 2 ∙ T.rec (V.is-set _ _)
    (λ { (y , t) → cong (pos k ℤ[ Stable ]·_) (sym t) ∙ p y }) (doubles x)

  test : ZeroImage → Br.Test
  test = through idGroupHom

  cancel : ZeroImage → NoThreeTorsion
  cancel p = Br.cancel p (test p)

  exponent : ZeroImage → ExponentTwo
  exponent p = Br.exponent p (test p)

module Classified (p : ZeroImage) = Complete p (cancel p)
