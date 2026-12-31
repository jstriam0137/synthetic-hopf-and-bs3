{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenCircleThree where

-- Exponent contributions 1, 3, 4, 5, 1, 1, 2 in order.

import Cubical.HITs.Pushout as P
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST

private module FourteenMooreThree where
  open import Cubical.Foundations.HLevels using (isPropΠ)
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Data.Nat using (ℕ; _·_)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
  open import Cubical.Homotopy.Connected
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; GroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import ThreeByThree using (send; Period)

  private module FourteenMooreCube where
    open IsGroupHom

    -- A multiple null on the bottom cell acts trivially throughout
    -- the stable range if the next homotopy group vanishes. Apply
    -- the pointwise loop power, which factors through the top quotient.
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.HITs.Susp using (north; south; merid; toSuspPointed)
    import Cubical.HITs.Truncation as Tr
    open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
    open import StemSeven.CellCollapse using (collapse)
    open import HopfKernel.AttachmentKernel using (post-surjective)

    import CofiberLoopPower as Power
    open ST using (∣_∣₂)

    open import Cubical.Homotopy.Group.SuspensionMap using (bot□)
    open import SevenFibreHopf using (module Adj)
    open import HopfKernel.AttachmentKernel using (post-injective)
    private
      Exponent : ℕ → Group₀ → Type₀
      Exponent n G = (x : fst G) → Period n G x

    module At (a : S₊ 19 → S₊ 19) (p : a (ptSn 19) ≡ ptSn 19) where
      Y = P.cofib∙ a
      j : S₊∙ 19 →∙ Y
      j = P.inr , sym (cong P.inr p) ∙ sym (P.push (ptSn 19))
      module L = Power.On 18 Y j
      module D₀ = Adj Y 29 using (adj; down; up)
      private
        abstract
          cy : isConnected 20 (typ Y)
          cy = isConnectedCofib 18 {f = a} (isConnectedFunCancel' a (λ _ → tt) 19
            (isConnected→isConnectedFun 20 (sphereConnected 19))
            (isConnected→isConnectedFun 19 (isConnectedSubtr 19 1 (sphereConnected 19))))

          compare : (v : π' 30 Y) → fst (suspMapπ'Hom {A = Y} 29) v ≡
            fst D₀.up (fst (π'∘∙Hom 29 (toSuspPointed Y)) v)
          compare = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ∣_∣₂ (bot□ {A = Y} 29 u)

          reflect : (x : π' 30 Y) → isInKer (suspMapπ'Hom {A = Y} 29) x → x ≡ 1π' 30
          reflect x t = post-injective 29 (toSuspPointed Y)
            (isConnectedFunSubtr 32 6 _ (isConnectedσ 18 {A = Y} cy)) x
            (sym (Iso.ret (fst D₀.adj) (fst (π'∘∙Hom 29 (toSuspPointed Y)) x))
              ∙ cong (fst D₀.down) (sym (compare x) ∙ t) ∙ pres1 (snd D₀.down))

          vanish : Exponent 1 (π'Gr 19 Y) → (v : π' 20 L.K) → v ≡ 1π' 20
          vanish ex v = T.rec (ST.squash₂ _ _) (λ { (w , r) → sym r
            ∙ cong (fst i) (sym (GroupStr.·IdR (snd (π'Gr 19 Y)) w) ∙ ex w) ∙ pres1 (snd i) })
            (post-surjective 19 (toSuspPointed Y)
              (isConnectedFunSubtr 21 17 _ (isConnectedσ 18 {A = Y} cy)) v)
            where i : GroupHom (π'Gr 19 Y) (π'Gr 19 L.K)
                  i = π'∘∙Hom 19 (toSuspPointed Y)

        module Cone (power : typ Y → typ L.K) (b : typ L.K)
          (cap : (x : S₊ 19) → power (P.inr x) ≡ b) where
          g : S₊ 20 → typ L.K
          g north = power (P.inl tt)
          g south = b
          g (merid x i) = (cong power (P.push x) ∙ cap (a x)) i
          agree : (x : typ Y) → power x ≡ g (collapse x)
          agree (P.inl tt) = refl
          agree (P.inr x) = cap x
          agree (P.push x i) j = compPath-filler (cong power (P.push x)) (cap (a x)) j i
        module Factor (e : L.Extension 3) where
          open Cone (fst (L.power 3)) (fst e (P.inl tt))
            (λ x → sym (snd e (P.inr x)) ∙ cong (fst e) (sym (P.push x)))
          map : S₊∙ 20 →∙ L.K
          map = g , snd (L.power 3)
          abstract
            trivial : (v : S₊∙ 30 →∙ Y) → Exponent 1 (π'Gr 19 Y) → Power.On.Null 29 Y v 3
            trivial v ex = T.rec (ST.squash₂ _ _) (λ t →
              Power.On.extension→null 29 Y v 3 ((λ _ → refl) , λ x →
                sym (agree x ∙ cong (λ u → fst u (collapse x)) t)))
              (Iso.fun (ST.PathIdTrunc₀Iso {a = map} {b = const∙ _ _}) (vanish ex ∣ map ∣₂))

      abstract
        bound : Period 3 (π'Gr 18 Y) ∣ j ∣₂ → Exponent 1 (π'Gr 19 Y) → Exponent 3 (π'Gr 29 Y)
        bound b ex = ST.elim (λ _ → ST.isSetPathImplicit) λ v → reflect (pos 3 ℤ[ π'Gr 29 Y ]· ∣ v ∣₂)
          (homPresℤ· (suspMapπ'Hom {A = Y} 29) ∣ v ∣₂ (pos 3)
            ∙ T.rec (ST.squash₂ _ _) (λ e → Factor.trivial e v ex)
              (L.null→extension 3 (send {n = 3} (suspMapπ'Hom {A = Y} 18) ∣ j ∣₂ b)))

  open import StemSeven.CircleExponents using (Exponent)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open IsGroupHom

  -- A multiple null on the bottom cell acts trivially throughout
  -- the stable range if the next homotopy group vanishes. Apply
  -- the pointwise loop power, which factors through the top quotient.
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.HITs.Susp using (north; south; merid; toSuspPointed)
  import Cubical.HITs.Truncation as Tr
  open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
  open import StemSeven.CellCollapse using (collapse)
  open import StemSeven.NineRunExcision using (up)
  open import StemSeven.TorsionTransfer using (inverse)
  open import HopfKernel.AttachmentKernel using (post-surjective)

  import EnhancedDegrees as D
  import CofiberLoopPower as Power
  import CellObstruction
  import SuspendedClasses
  import FourteenMooreExponent as M
  import MooreIncidence as Moore
  open ST using (∣_∣₂)

  open FourteenMooreCube using (module At)

  module Third (u : S₊ 5 → S₊ 5) where
    private
      module A = M.At 16 17 (up 13 u) (18 , refl) using (module DegreeMap; module O; G)
      module B = M.At 17 17 (up 13 u) (17 , refl) using (module DegreeMap; G; H; b; bound)
      module F = Moore.Pair.First 17 (up 13 u) (17 , refl) (17 , refl) using (cancel)
      module P₀ = At (up 14 u) refl using (Y; bound; j)
      module Based (p : u (ptSn 5) ≡ ptSn 5) (d : CellObstruction.Degree 4 (u , p) 3) where
        deg = D.suspend-degree 14 4 3 (u , p) d
        module J = A.DegreeMap (17 , refl) (18 , refl) 3 deg using (low)
        module K = B.DegreeMap (16 , refl) (17 , refl) 3 deg using (high; low)
        abstract
          bottom : Period 3 A.G ∣ P₀.j ∣₂
          bottom = cong (pos 3 ℤ[ A.G ]·_) (SuspendedClasses.pointed
            (isConnectedSubtr 3 17 (isConnectedCofib 18 {f = up 14 u}
              (isConnectedFunCancel' (up 14 u) (λ _ → tt) 19
                (isConnected→isConnectedFun 20 (sphereConnected 19))
                (isConnected→isConnectedFun 19 (isConnectedSubtr 19 1 (sphereConnected 19))))))
            P₀.j (A.O.bottom ∘∙ idfun∙ _) refl) ∙ J.low ∣ idfun∙ _ ∣₂

          zero : Exponent 1 B.G
          zero = B.bound 1 1
            (λ x → cong (pos 1 ℤ[ B.G ]·_) (sym (snd (inverse 2 3 1 1 refl)
              B.G (fst B.b x) (send {n = 2} B.b x (D.first 16 x)))
              ∙ cong (pos 1 ℤ[ B.G ]·_) (K.low x) ∙ rUnitℤ· B.G (pos 1)) ∙ rUnitℤ· B.G (pos 1))
            (λ x t → cong (pos 1 ℤ[ B.H ]·_) (F.cancel 2 x (K.high x t)) ∙ rUnitℤ· B.H (pos 1))

    abstract
      bound : T.∥ Σ[ p ∈ u (ptSn 5) ≡ ptSn 5 ] CellObstruction.Degree 4 (u , p) 3 ∥₁ → Exponent 3 (π'Gr 29 P₀.Y)
      bound = T.rec (isPropΠ (λ _ → ST.squash₂ _ _)) λ { (p , d) →
        P₀.bound (Based.bottom p d) (Based.zero p d) }

open import FourteenCircleLayer using (Size; first; initial; module Pair)
open import StemSeven.EnhancedChain using (Enhanced)
open import SevenIncidence using (Long)
open import EightIncidence using (Model)
import StemSeven.InitialDegree as Initial
import StemSeven.MiddleDegree as Middle
import EnhancedDegrees as D
import CircleSixPair
import FourteenCirclePairs as B

open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import StemSeven.TorsionTransfer using (inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import EightIncidence using (stages)
import ThreeByThree
import FourteenCircleNine as Nine

import FourteenCircleImage as Eval
import FourteenQuaternionicImage as Q
open import ThreeByThree using (Period)
open Eval using (Stable)

module On (s : Model) where
  module R = Eval.On.R s
  open Model s using (earlier; a₁₅)
  open Long earlier using (e; a₁₁; a₁₂; a₁₃; a₁₄)
  open Enhanced e using (t; r₆; e₆; r₈; e₈; a₃; a₄; a₅; a₆; a₇; a₈; a₉; a₁₀)

  module M = Middle.On t r₆ e₆ r₈ e₈
  module A₃ = Pair 0 a₄ a₅ (first a₃)
  module A₄ = Pair 2 a₆ a₇ A₃.next
  module A₅ = Pair 4 a₈ a₉ A₄.next
  module A₆ = Pair 6 a₁₀ a₁₁ A₅.next
  module A₇ = Pair 8 a₁₂ a₁₃ A₆.next
  module A₈ = Pair 10 a₁₄ a₁₅ A₇.next

  abstract
    two : Size 1 (P.cofib a₃)
    two = initial a₃ (B.Two.bound a₃ (Initial.On.pointed e))

    three : Size 3 A₃.B
    three = A₃.carry 1 3 two (FourteenMooreThree.Third.bound A₃.g M.degree₃)

    four : Size 12 A₄.B
    four = A₄.carry 3 4 three (B.Four.bound A₄.g M.degree₄)

    five : Size 60 A₅.B
    five = A₅.carry 12 5 four (B.Five.bound A₅.g (D.On.five e))

    six : Size 60 A₆.B
    six = A₆.carry 60 1 five (B.Six.bound A₆.g (CircleSixPair.On.pointed earlier))

    seven : Size 60 A₇.B
    seven = A₇.carry 60 1 six (B.Seven.bound A₇.g (Long.pointed earlier))

    eight : Size 120 A₈.B
    eight = A₈.carry 60 2 seven (B.Eight.bound A₈.g (Model.pointed s))

    image : Eval.ImageExponent 120
    image x = T.rec (ST.squash₂ _ _) (λ { (v , t) →
      cong (pos 120 ℤ[ Stable ]·_) (sym t)
      ∙ ThreeByThree.send {n = 120} R.send v (eight v) }) (R.factors x)

abstract
  image : Eval.ImageExponent 120
  image x = T.rec (ST.squash₂ _ _) (λ s → On.image s x) stages

  three : Eval.ImageExponent 3
  three x = sym (snd (inverse 3 40 1 13 refl) Stable u
      (sym (multiply Stable v 3 3) ∙ Nine.nine x))
    ∙ cong (pos 1 ℤ[ Stable ]·_) (sym (multiply Stable v 40 3) ∙ image x)
    ∙ rUnitℤ· Stable (pos 1)
    where
    v : fst Stable
    v = fst Eval.E x
    u : fst Stable
    u = pos 3 ℤ[ Stable ]· v

  six : (v : fst Q.G) → Period 6 Stable (fst Q.from-four v)
  six v = T.rec (ST.squash₂ _ _) (λ { (x , t) → multiply Stable (fst Q.from-four v) 3 2
    ∙ cong (pos 3 ℤ[ Stable ]·_) (sym t) ∙ three x }) (Q.double v)
