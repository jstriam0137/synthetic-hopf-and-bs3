{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenThirdTernary where

-- The third James invariant identifies the entire ternary
-- subgroup with the α₁β₁ line on S⁷.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T

private module SeventeenCubicLift where
  -- A suspension on the right of a Hopf preimage keeps the
  -- prescribed period of the right-hand factor. In particular
  -- a lift of α₁ gives an order-three lift of α₁β₁.
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.HLevels
  open import Cubical.Data.Nat.Base using (ℕ; suc)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
  open import Cubical.Algebra.Group.Morphisms using (isInIm)
  open import ThreeByThree using (send; Period)
  open import ThirdCubicLifting using (module L)
  open S using (∣_∣₂)

  module By (h : L.James) (n k : ℕ) (u : S₊∙ (suc (suc k)) →∙ S₊∙ 7)
    (hit : isInIm (L.H h k) ∣ u ∣₂) where
    module At (m : ℕ) where
      E = suspMapπ'Hom {A = S₊∙ (suc k)} m
      G = π'Gr (suc m) (S₊∙ 3)
      D = π'Gr m (S₊∙ (suc k))
      post = π'∘∙Hom (suc m) u
      Witness : fst D → Type₀
      Witness b = T.∥ Σ[ x ∈ fst G ] Period n G x ×
        (fst (L.H h m) x ≡ fst post (fst E b)) ∥₁

      private
        module With (f : S₊∙ (suc (suc k)) →∙ S₊∙ 3)
          (p : fst (L.H h k) ∣ f ∣₂ ≡ ∣ u ∣₂) where
          q = π'∘∙Hom (suc m) f
          abstract
            step : (b : fst D) → fst (L.H h m) (fst q (fst E b)) ≡ fst post (fst E b)
            step = S.elim (λ _ → S.isSetPathImplicit) λ g →
              L.Right.natural m k g h ∣ f ∣₂ ∙ cong (S.map (_∘∙ suspMap m g)) p

            over : (b : fst D) → Period n D b → Witness b
            over b t = T.∣ fst q (fst E b) , send {n = n} q _ (send {n = n} E _ t) , step b ∣₁

      abstract
        obtain : (b : fst D) → Period n D b → Witness b
        obtain b t = T.rec T.squash₁ (λ { (v , p) → choose v p }) hit
          where
          choose : (v : π' (suc (suc k)) (S₊∙ 3)) → fst (L.H h k) v ≡ ∣ u ∣₂ → Witness b
          choose = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁)) λ f p → With.over f p b t

private module SeventeenThirdDetection where
  -- The third James invariant is injective on the nine-torsion
  -- of π₂₀(S³). A class in its kernel lifts to the bottom S⁵
  -- after removing the binary part of the incoming boundary.
  -- On this lift a single suspension already gives zero.
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.HLevels
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Sigma using (ΣPathP)
  open import Cubical.Foundations.GroupoidLaws using (rUnit)
  open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
  open import Cubical.HITs.Susp using (north; south; merid)
  import Cubical.HITs.SetTruncation as S
  import Cubical.HITs.Truncation as Tr
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.Connected
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm)
  open import Cubical.Homotopy.Group.LES using (module π'LES)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; botᵣIso)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemSeven.TorsionTransfer using (inverse)
  open import MultipleLift using (Divides; module By)
  open import RelativeMultiple using (Killed)
  open import ThirdCubicInvariant using (James; Agreement)
  open import ThirdCubicBridge using (Higher; Model; models; module ModelAt)
  open import ThirdCubicLifting using (module A; module B; module L)
  open import PrimitiveDegree using (Primitive)
  open import ThreeByThree using (send; Reflects; Period)
  open import SeventeenShuffle using (Small; E₅; E₆; X; Z)
  open import SeventeenSuspension using (E₃; G)
  open import HopfLiftDesuspension using (suspend-composite-at)
  import ThirdCubicFibre as C
  import PrimitiveDegree
  import ReflectedSquare
  import PrimeCofibreTransfer
  import PrimaryHeight
  import TorsionLifts
  import StemSeven.EtaPre as P
  open IsGroupHom
  open S using (∣_∣₂)

  R = π'Gr 4 (Ω (S₊∙ 3))

  private
    module Bottom (y : S₊∙ 5 →∙ Ω (S₊∙ 3)) (small : Small) (mono : isInjective E₃) where
      u = Iso.fun (botᵣIso {A = S₊∙ 2} 5) y
      post = π'∘∙Hom 20 (suspMap 5 u)
      pre = compGroupHom (π'∘∙Hom 18 y) (A.up 18)

      abstract
        formula : (x : fst X) → fst E₃ (fst pre x) ≡ fst post (fst E₆ (fst E₅ x))
        formula = S.elim (λ _ → S.isSetPathImplicit) λ f →
          cong (fst E₃) (cong ∣_∣₂ (sym (up f)))
          ∙ cong ∣_∣₂ (suspend-composite-at 5 19 u (suspMap 18 f))
          where
          up : (f : S₊∙ 19 →∙ S₊∙ 5) →
            u ∘∙ suspMap 18 f ≡ Iso.fun (botᵣIso {A = S₊∙ 2} 19) (y ∘∙ f)
          up f = cong (u ∘∙_) (sym (P.With.to-normal f))
            ∙ ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , sym (rUnit refl))

        zero : (x : fst X) → Period 27 X x → isInKer pre x
        zero x p = mono _ (formula x ∙ cong (fst post)
          (PrimaryHeight.cancel {Z} 27 2 (inverse 27 2 14 1 refl) _
            (send {n = 27} E₆ _ (send {n = 27} E₅ x p)) (small x)) ∙ pres1 (snd post))

  module From (bound : Killed 192 (π'Gr 20 (S₊∙ 7))) (thirty : Killed 30 (π'Gr 19 (S₊∙ 5)))
    (α : fst R) (prime : Primitive R α) (small : Small) (mono : isInjective E₃)
    (h : James) (a : Agreement h) where
    module F = π'LES h
    H = L.H h 18
    D = π'Gr 18 F.fib
    U = π'Gr 19 (Ω (S₊∙ 7))
    i = F.fib→A 18
    r = compGroupHom i (A.up 18)

    private
      abstract
        upper : Killed 192 U
        upper x = sym (Iso.ret (fst (B.adj 19)) _) ∙ cong (fst (B.down 19))
          (homPresℤ· (B.up 19) x (pos 192) ∙ bound _) ∙ pres1 (snd (B.down 19))

      module K = TorsionLifts.Bound (F.B→fib 18) i (F.Ker-fib→A⊂Im-B→fib 18)
        9 3 64 (inverse 9 64 1 7 refl) upper using (raise)

      module ModelUse (m : Model) (s : C.Over h) where
        module M = ModelAt m using (module Into; X; Y; compare; connected-q; q; right)
        module J = M.Into h a s
        module At (t : J.J.i (pt M.Y) ≡ pt F.fib) where
          module Ch = J.Chosen t using (cover; k; result)
          g = compGroupHom (π'∘∙Hom 4 Ch.k) (F.fib→A 4)
          q = π'∘∙Hom 18 M.q
          f = π'∘∙Hom 18 Ch.k

          module AtSphere (u : S₊∙ 5 →∙ M.X) (p : Primitive R (fst g ∣ u ∣₂)) where
            y : S₊∙ 5 →∙ Ω (S₊∙ 3)
            y = (fst , refl) ∘∙ (Ch.k ∘∙ u)
            l = π'∘∙Hom 18 u
            d = π'∘∙Hom 18 (M.q ∘∙ u)
            j = compGroupHom l f
            module V = By 3 using (compose; identify)
            module E = Bottom y small mono using (pre; zero)
            abstract
              unit : Primitive (π'Gr 4 (S₊∙ 5)) ∣ M.q ∘∙ u ∣₂
              unit = PrimitiveDegree.Along.project g (π'∘∙Hom 4 M.q) (M.right 1) ∣ u ∣₂ p

              reflect : Reflects 3 q
              reflect = PrimeCofibreTransfer.On.Back.reflect 3 15 M.q
                (isConnectedSubtr 3 3 (sphereConnected 5)) M.connected-q M.compare
                10 (inverse 3 10 1 3 refl) thirty

              leg : Divides 3 l
              leg = ReflectedSquare.At.cancel 3 (π'-comm 17 {A = M.X}) l q reflect
                (V.identify d (compGroupHom l q) (S.elim (λ _ → S.isSetPathImplicit) λ v →
                  cong ∣_∣₂ (∘∙-assoc M.q u v)) (PrimitiveDegree.Sphere.divide 0 (M.q ∘∙ u) 15 unit))

              square : Divides 3 j
              square = V.compose l f leg (Higher.to-fibre₁₉ Ch.result)

              agrees : (x : fst X) → fst E.pre x ≡ fst r (fst j x)
              agrees = S.elim (λ _ → S.isSetPathImplicit) λ v → cong (fst (A.up 18)) (cong ∣_∣₂
                (∘∙-assoc (fst , refl) (Ch.k ∘∙ u) v ∙ cong ((fst , refl) ∘∙_) (∘∙-assoc Ch.k u v)))

              zero : (x : fst D) → Period 27 D x → isInKer r x
              zero x z = T.rec (S.squash₂ _ _) (λ { (v , t , e) →
                cong (fst r) (sym e) ∙ sym (agrees v) ∙ E.zero v t })
                (TorsionLifts.lift j 27 (TorsionLifts.cubic j square) x z)

          abstract
            zero : (x : fst D) → Period 27 D x → isInKer r x
            zero x z = T.rec (S.squash₂ _ _) (λ { (v , r) → run v r }) (Ch.cover α)
              where
              run : (v : π' 5 M.X) → fst g v ≡ α → isInKer r x
              run = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → S.squash₂ _ _))
                λ u p → AtSphere.zero u (subst (Primitive R) (sym p) prime) x z

        abstract
          zero : (x : fst D) → Period 27 D x → isInKer r x
          zero x z = Tr.rec (S.squash₂ _ _) (λ t → At.zero t x z)
            (fst (isConnectedPath 1 (isConnectedSubtr 2 1 J.J.simple) (J.J.i (pt M.Y)) (pt F.fib)))

      abstract
        zero : (x : fst D) → Period 27 D x → isInKer r x
        zero x z = T.rec2 (S.squash₂ _ _) (λ m s → ModelUse.zero m s x z) models (C.section h)

    abstract
      reflect : Reflects 9 H
      reflect x p e = T.rec (S.squash₂ _ _) (λ { (v , t , q) →
        sym (Iso.sec (fst (A.adj 18)) x) ∙ cong (fst (A.up 18)) (sym q) ∙ zero v t })
        (K.raise (fst (A.down 18) x) (send {n = 9} (A.down 18) x p)
          (F.Ker-A→B⊂Im-fib→A 18 _ (sym (Iso.ret (fst (B.adj 18)) _)
            ∙ cong (fst (B.down 18)) e ∙ pres1 (snd (B.down 18)))))

private module TernaryHopfChart where
  -- An injective test on nine-torsion with one nonzero order-three
  -- reading suffices for a full ternary chart.
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Nat.Base using (suc; ℕ)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.Data.Empty as Empty
  open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties
  open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemSeven.TorsionTransfer using (Comm; module Torsion; module At)
  open import StemSeven.Cyclic120 using (module Chart)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import ThreeByThree using (send; Period; Reflects)
  open import PrimeTransfer using (Reduced)
  open import ChosenCharts using (C)
  open IsGroupHom

  private
    module Span {X Y : Group₀} (f : GroupHom X Y) (e : GroupEquiv (C 3) Y)
        (x : fst X) (live : ¬ isInKer f x) where
      module A = GroupStr (snd X)
      module V = GroupStr (snd Y)
      module U = Chart 2 Y e using (generates; generator)
      abstract
        value : (i : fst (C 3)) → fst f x ≡ fst (fst e) i → isInIm f U.generator
        value (0 , _) p = Empty.rec (live (p ∙ pres1 (snd e)))
        value (1 , _) p = T.∣ x , p ∣₁
        value (2 , _) p = T.∣ x A.· x , pres· (snd f) x x ∙ cong₂ V._·_ p p
          ∙ sym (pres· (snd e) (2 , tt) (2 , tt)) ∣₁
        value (suc (suc (suc n)) , ())

        onto : isSurjective f
        onto y = T.map (λ { (v , t) → pos k ℤ[ X ]· v , homPresℤ· f v (pos k)
          ∙ cong (pos k ℤ[ Y ]·_) t ∙ U.generates y })
          (value (invEq (fst e) (fst f x)) (sym (secEq (fst e) (fst f x))))
          where
          k : ℕ
          k = fst (invEq (fst e) y)

  module By {G H : Group₀} (c : Comm G) (d : Comm H) (h : GroupHom G H)
    (test : Reflects 9 h) (small : Reduced 3 H)
    (e : GroupEquiv (C 3) (Torsion.group H d 3))
    (lift : T.∥ Σ[ x ∈ fst G ] Period 3 G x × (¬ isInKer h x) ∥₁) where
    module F = At c d h 3 using (restriction)
    module X = Torsion G c 3 using (group; scale)
    module Y = Torsion H d 3 using (group)
    private
      abstract
        mono : isInjective F.restriction
        mono (x , p) q = kerGroup≡ X.scale
          (test x (multiply G x 3 3 ∙ cong (pos 3 ℤ[ G ]·_) p ∙ rUnitℤ· G _) (cong fst q))

        onto : isSurjective F.restriction
        onto y = T.rec T.squash₁ (λ { (x , p , q) →
          Span.onto F.restriction e (x , p) (λ t → q (cong fst t)) y }) lift

    comparison : GroupEquiv X.group Y.group
    comparison = BijectionIsoToGroupEquiv (bijIso F.restriction mono onto)
    chart : GroupEquiv (C 3) X.group
    chart = compGroupEquiv e (invGroupEquiv comparison)

    abstract
      reduced : Reduced 3 G
      reduced x p = test _ (multiply G (pos 3 ℤ[ G ]· x) 3 3 ∙ cong (pos 3 ℤ[ G ]·_) p ∙ rUnitℤ· G _)
        (homPresℤ· h x (pos 3) ∙ small _ (cong (pos 3 ℤ[ H ]·_) (sym (homPresℤ· h x (pos 3)))
          ∙ send {n = 3} h _ p))

open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; isInKer)
open import StableStems.Third using (third-stem)
open import UnstableClient using (nine-three; nine-five; second-stem)
open import StemSeven.TorsionTransfer using (module Torsion)
open import PrimeTransfer using (Reduced)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import ChosenCharts using (C)
open import GroupEquivalenceDescent using (equiv-set)
open import RelativeMultiple using (Killed)
open import ThirdCubicBridge using (Higher; through-nineteen)
open import ThirdCubicInvariant using (James; Agreement; chosen; exists)
open import ThirdCubicLifting using (module L)
open import TenthUnstable using (β₉)
open import OctonionicSquare using (module Tenth)
open import SeventeenSuspension using (G)
import ThirdCubicProjection as P
import ThirdCubicLifting as Lift
import BetaOne as B
import BetaSeven
import FourteenFifthBounds as F
import ThirteenOddSpheres as Odd
import AlphaBetaSubgroup
import SixteenThird as Previous
import SeventeenBetaProduct as Companion
module Detect = SeventeenThirdDetection using (module From)

import SevenThirdChart
import FiveDouble
import FifteenFifthExponent
import MooreJamesThird as Mono

open S using (∣_∣₂)

c = π'-comm 18 {A = S₊∙ 3}
module Primary = Torsion G c 3 using (group)
private

  module U = SevenThirdChart.At F.nine using (exponent)
  abstract
    upper : Killed 192 (π'Gr 20 (S₊∙ 7))
    upper = U.exponent

    small : Reduced 3 P.U
    small x t = Odd.Seven.odd 4 x (multiply P.U x 3 3 ∙ t)

    three : Period 3 (π'Gr 18 (S₊∙ 9)) β₉
    three = send {n = 3} Tenth.double BetaSeven.β₁ BetaSeven.three

module On (h : James) (a : Agreement h) where
  module K = Detect.From upper (FifteenFifthExponent.At.exponent FiveDouble.division)
    Previous.Basis.α Previous.Basis.indivisible Companion.small-image (Mono.Suspension.injective 19) h a
  H = L.H h 18
  Witness = T.∥ Σ[ x ∈ fst G ] Period 3 G x × (¬ isInKer H x) ∥₁
  private
    module At (e : Higher h) where
      module V = Lift.At (third-stem 0) nine-five nine-three (second-stem 3) (third-stem 2)
        ∣ B.α₁ 0 ∣₂ (B.three 0) (B.nonzero 0) h (Higher.extended e) using (lift-three)
      module R = SeventeenCubicLift.By.At h 3 8 (B.α₁ 2) (V.lift-three ∣ B.α₁ 2 ∣₂ (B.three 2)) 18 using (obtain)

      abstract
        live : Witness
        live = T.map (λ { (v , t , p) → v , t , λ q → AlphaBetaSubgroup.seven (sym p ∙ q) })
          (R.obtain β₉ three)

    abstract
      hit : Witness
      hit = T.rec T.squash₁ At.live (through-nineteen h a)

  module Result = TernaryHopfChart.By c P.c H K.reflect small Odd.Seven.chart hit using (chart; reduced)

  abstract
    computed : GroupEquiv (C 3) Primary.group
    computed = Result.chart

    small-source : Reduced 3 G
    small-source = Result.reduced

private
  Pair = Σ[ h ∈ James ] Agreement h
  result : Pair → GroupEquiv (C 3) Primary.group
  result (h , a) = On.computed h a

chart : GroupEquiv (C 3) Primary.group
chart = S.rec {A = Pair}
  (equiv-set {G = C 3} {H = Primary.group}) result chosen

abstract
  reduced : Reduced 3 G
  reduced x p = T.rec {A = Pair} (S.squash₂ _ _) (λ { (h , a) → On.small-source h a x p }) exists
