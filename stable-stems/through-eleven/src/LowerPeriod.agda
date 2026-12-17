{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LowerPeriod where

-- The James fibre is divisible by two after quotienting by the
-- suspended S² classes. Its double therefore has arbitrarily deep
-- halves. Test only this property of the stable image of S³.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero)
import Cubical.Data.Nat
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_; ≡-×)
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion; two)
open import StemSeven.Signs using (module At)
open import StemThree.TwoPrimaryReadout using (multiply)
open import SevenFibreHopf using (module Adj)
open import NineJamesRange using (pow2)
open import MuClassification using (C₂; K; twelve-two)
open import TenthImage using (from-four; times-four; times-three)
open import TenthSuspensions using (A; E₉; E₁₀; E₁₁; module Eleven; from-nine)
open import SmallTorsion using (module Powers)
open import ThreeImage using (module JamesLift)
import QuaternionicImage as Q
import TenthKernels as Ker
import NullHopf as Hopf

open IsGroupHom

-- A fixed power-of-two exponent suffices, but is not part of the
-- separation condition. Halves are requested only under truncation.
Separated : {X Y : Group₀} → GroupHom X Y → Type₀
Separated {X} {Y} f = (x : fst X) →
  ((n : ℕ) → T.∥ Σ[ v ∈ fst X ] pos (pow2 n) ℤ[ Y ]· fst f v ≡ fst f x ∥₁) →
  isInKer f x

abstract
  from-exponent : {X Y : Group₀} (f : GroupHom X Y) (r : ℕ) →
    ((x : fst X) → pos (pow2 r) ℤ[ Y ]· fst f x ≡ GroupStr.1g (snd Y)) → Separated f
  from-exponent {Y = Y} f r p x halves = T.rec (GroupStr.is-set (snd Y) _ _)
    (λ { (v , e) → sym e ∙ p v }) (halves r)

private
  module M = GroupStr (snd (A 9))
  module N = GroupStr (snd (A 10))
  module V = GroupStr (snd (A 12))
  twice = Torsion.scale (A 9) (π'-comm 17 {A = S₊∙ 9}) 2

from-three = compGroupHom Q.E₃ from-four
double-three = compGroupHom from-three twice
stable = compGroupHom double-three from-nine

-- Three binary kernels cost at most eight, independently of whether
-- the Whitehead products spanning them are nonzero.
private
  abstract
    binary : {G H : Group₀} (e : GroupHom G H) (u : fst G) →
      pos 2 ℤ[ G ]· u ≡ GroupStr.1g (snd G) →
      ((x : fst G) → isInKer e x → T.∥ Σ[ j ∈ ℕ ] pos j ℤ[ G ]· u ≡ x ∥₁) →
      (x : fst G) → isInKer e x → pos 2 ℤ[ G ]· x ≡ GroupStr.1g (snd G)
    binary {G} e u period span x p = T.rec (GroupStr.is-set (snd G) _ _)
      (λ { (j , q) → cong (pos 2 ℤ[ G ]·_) (sym q)
        ∙ sym (multiply G u 2 j)
        ∙ cong (λ n → pos n ℤ[ G ]· u) (Cubical.Data.Nat.·-comm 2 j)
        ∙ Powers.multiple G u j 2 period }) (span x p)

    nine : (x : fst (A 9)) → isInKer E₉ x → pos 2 ℤ[ A 9 ]· x ≡ M.1g
    nine = binary E₉ Ker.K₉.u Ker.K₉.period (λ x p →
      T.map (λ { (i , t) → fst i , t }) (transport (Ker.K₉.kernel x) p))

    ten : (x : fst (A 10)) → isInKer E₁₀ x → pos 2 ℤ[ A 10 ]· x ≡ N.1g
    ten = binary E₁₀ Ker.K₁₀.u Ker.K₁₀.period (λ x p →
      T.map (λ { (i , t) → fst i , t }) (transport (Ker.K₁₀.kernel x) p))

    last : (x : fst (A 11)) → isInKer E₁₁ x → pos 2 ℤ[ A 11 ]· x ≡ 1π' 21
    last = Hopf.Binary.twice E₁₁ Eleven.square
      (At.double (A 11) Eleven.square ∙ Eleven.twice) (λ x p → T.∣ Eleven.kernel x p ∣₁)

    eight : (x : fst (A 9)) → isInKer from-nine x → pos 8 ℤ[ A 9 ]· x ≡ M.1g
    eight x p = multiply (A 9) x 2 4 ∙ nine _ (homPresℤ· E₉ x (pos 4)
      ∙ multiply (A 10) (fst E₉ x) 2 2 ∙ ten _ (homPresℤ· E₁₀ (fst E₉ x) (pos 2)
        ∙ last _ p))

    bit : (i : fst C₂) → pos 2 ℤ[ C₂ ]· i ≡ (0 , tt)
    bit = ℤ/2-elim {A = λ i → pos 2 ℤ[ C₂ ]· i ≡ (0 , tt)} refl refl

    two-bits : (x : fst (A 2)) → pos 2 ℤ[ A 2 ]· x ≡ 1π' 12
    two-bits x = T.rec (ST.squash₂ _ _) (λ e →
      cong (pos 2 ℤ[ A 2 ]·_) (sym (secEq (fst e) x))
      ∙ sym (homPresℤ· (GroupEquiv→GroupHom e) (invEq (fst e) x) (pos 2))
      ∙ cong (fst (fst e)) (pair (invEq (fst e) x)) ∙ pres1 (snd e)) twelve-two
      where
      pair : (v : fst K) → pos 2 ℤ[ K ]· v ≡ ((0 , tt) , (0 , tt))
      pair (a , b) = ≡-× (bit a) (bit b)

import JamesTest
import NineJamesHalves
import DivisibleImage
import ThreeImage
import StemSeven.RimRunJames as Pairs
open import LowClassification using (thirteen-five)

private
  module L = Adj (S₊∙ 2) 11
  module R = Adj (S₊∙ 4) 11
  module W = GroupStr (snd (A 3))

  -- In this exact sequence the incoming map from S² has exponent
  -- two. Taking doubles removes it before taking arbitrarily many
  -- halves of the residual class.
  module Residual (separate : Separated stable)
                  (h : JamesTest.James) (p : JamesTest.Agreement h) where
    module J = NineJamesHalves.On h p
    module F = J.F
    module G = J.G
    i = G.A→B 11
    d = G.B→fib 10
    j = F.fib→A 11
    read = compGroupHom j L.up
    B = π'Gr 11 (Ω (S₊∙ 3))
    X = π'Gr 11 F.fib
    out = compGroupHom read double-three
    module P = GroupStr (snd X)

    abstract
      onto : isSurjective d
      onto x = G.Ker-fib→A⊂Im-B→fib 10 x
        (J.injective₁₁ _ (G.Im-fib→A⊂Ker-A→B 10 _ T.∣ x , refl ∣₁))

      bottom : (a : fst (A 2)) → isInKer out (fst i a)
      bottom a = sym (homPresℤ· (compGroupHom i (compGroupHom read from-three)) a (pos 2))
        ∙ cong (fst (compGroupHom i (compGroupHom read from-three))) (two-bits a)
        ∙ pres1 (snd (compGroupHom i (compGroupHom read from-three)))

    module Exact = DivisibleImage.Exact i d (G.Ker-B→fib⊂Im-A→B 10) onto J.halves₁₁

    abstract
      halves : (x : fst X) (r : ℕ) →
        T.∥ Σ[ v ∈ fst X ] pos (pow2 r) ℤ[ A 9 ]· fst out v ≡ fst out x ∥₁
      halves x r = T.map (λ { (a , v , q) → v ,
        sym (homPresℤ· out v (pos (pow2 r))) ∙ sym (M.·IdL _)
          ∙ cong (M._· fst out (pos (pow2 r) ℤ[ X ]· v)) (sym (bottom a))
          ∙ sym (pres· (snd out) _ _) ∙ cong (fst out) q })
        (Exact.At.decompose r x)

      stable-zero : (x : fst X) → isInKer from-nine (fst out x)
      stable-zero x = separate (fst read x) (λ r → T.map
        (λ { (v , t) → fst read v , sym (homPresℤ· from-nine (fst out v) (pos (pow2 r)))
          ∙ cong (fst from-nine) t }) (halves x r))

      zero-out : (x : fst X) → isInKer out x
      zero-out x = T.rec (M.is-set _ _) (λ { (v , q) → sym q ∙ eight (fst out v) (stable-zero v) })
        (halves x 3)

      twice-top : (x : π' 12 (Ω (S₊∙ 5))) →
        pos 2 ℤ[ π'Gr 11 (Ω (S₊∙ 5)) ]· x ≡ 1π' 12
      twice-top x = sym (Iso.ret (fst R.adj) _)
        ∙ cong (fst R.down) (homPresℤ· R.up x (pos 2) ∙ target (fst R.up x)) ∙ pres1 (snd R.down)
        where
        target : (z : π' 13 (S₊∙ 5)) → pos 2 ℤ[ π'Gr 12 (S₊∙ 5) ]· z ≡ 1π' 13
        target z = cong (pos 2 ℤ[ π'Gr 12 (S₊∙ 5) ]·_) (sym (secEq (fst thirteen-five) z))
          ∙ sym (homPresℤ· (GroupEquiv→GroupHom thirteen-five) (invEq (fst thirteen-five) z) (pos 2))
          ∙ cong (fst (fst thirteen-five)) (bit (invEq (fst thirteen-five) z)) ∙ pres1 (snd thirteen-five)

      two-double : (x : fst (A 3)) → pos 2 ℤ[ A 9 ]· fst double-three x ≡ M.1g
      two-double x = sym (cong (pos 2 ℤ[ A 9 ]·_) (cong (fst double-three) (Iso.sec (fst L.adj) x)))
        ∙ sym (homPresℤ· (compGroupHom L.up double-three) y (pos 2))
        ∙ T.rec (M.is-set _ _) (λ { (v , e) →
          cong (fst (compGroupHom L.up double-three)) (sym e) ∙ zero-out v })
          (F.Ker-A→B⊂Im-fib→A 11 (pos 2 ℤ[ B ]· y)
            (homPresℤ· (F.A→B 11) y (pos 2) ∙ twice-top (fst (F.A→B 11) y)))
        where
        y : fst B
        y = fst L.down x

import UnstableClient as U
open import StemSeven.FourthStem using (q)
open import TenthDescent using (to-nine)

-- The two remaining tests are precisely the primary tests at S¹⁰
-- and S¹¹. Neither the order of the tenth stem nor the upper bound
-- on the S⁵ image is used.
Epsilon : JamesLift.Choice → Type₀
Epsilon c = fst E₉ (times-three 9 (JamesLift.ε′ c)) ≡ 1π' 20

module With (separate : Separated stable) where
  private
    top = compGroupHom (U.Q.post 12) from-four
    four = compGroupHom from-four twice

  abstract
    two-double : (x : fst (A 3)) → pos 2 ℤ[ A 9 ]· fst double-three x ≡ M.1g
    two-double x = T.rec (M.is-set _ _) (λ { (h , p) → Residual.two-double separate h p x })
      Pairs.extension

    four-three : (x : fst (A 3)) → times-three 4 x ≡ M.1g
    four-three x = multiply (A 9) (fst from-three x) 2 2 ∙ two-double x

    epsilon : (c : JamesLift.Choice) → Epsilon c → isInKer double-three (JamesLift.ε′ c)
    epsilon c e = sym (M.·IdR _)
      ∙ Powers.difference (A 9) v 1 8 (sym (multiply (A 9) x 9 2)
        ∙ multiply (A 9) x 2 9 ∙ nine _ e)
        (Powers.multiple (A 9) v 4 2 (two-double (JamesLift.ε′ c)))
      where
      x : fst (A 9)
      x = fst from-three (JamesLift.ε′ c)
      v : fst (A 9)
      v = fst double-three (JamesLift.ε′ c)

    -- The doubled quaternionic axis is already an S³ class. Its
    -- period divides four; the reverse product test also kills its
    -- triple. No hypothesis about the odd part of νσ is needed.
    quaternionic : Hopf.OppositeAtTwo → (b : fst Q.B) → isInKer four (fst (U.Q.post 12) b)
    quaternionic opp b = sym (M.·IdR v) ∙ Powers.difference (A 9) v 1 3 power4 power3
      where
      x : fst (A 9)
      x = fst top b
      v : fst (A 9)
      v = pos 2 ℤ[ A 9 ]· x
      power3 : pos 3 ℤ[ A 9 ]· v ≡ M.1g
      power3 = sym (multiply (A 9) x 3 2) ∙ multiply (A 9) x 2 3 ∙ nine _
        (homPresℤ· E₉ x (pos 3) ∙ Hopf.ReverseProduct.quaternionic 3 opp q b)
      power4 : pos 4 ℤ[ A 9 ]· v ≡ M.1g
      power4 = T.rec (M.is-set _ _) (λ { (a , e) →
        cong (pos 4 ℤ[ A 9 ]·_) (sym (homPresℤ· top b (pos 2))
          ∙ cong (fst to-nine) (sym e)) ∙ four-three a }) (Q.desuspend b)

  private
    module Apply = ThreeImage.Test double-three 1 two-double

    abstract
      bottom : (x : fst (π'Gr 11 (S₊∙ 3))) → isInKer double-three (fst ThreeImage.bottom x)
      bottom x = sym (homPresℤ· t a (pos 2))
        ∙ cong (fst t) (two-bits a) ∙ pres1 (snd t)
        where
        a : fst (A 2)
        a = fst ThreeImage.η₂ x
        t : GroupHom (A 2) (A 9)
        t = compGroupHom ThreeImage.E₂ from-three

  abstract
    three : (c : JamesLift.Choice) → Epsilon c → (x : fst (A 3)) → times-three 2 x ≡ M.1g
    three c e x = T.rec (M.is-set _ _) (λ { (h , p) →
      T.rec (M.is-set _ _) (λ { (a , t) → sym t ∙ bottom a })
        (Apply.With.lower h p c (epsilon c e) x) }) Pairs.extension

    period : Hopf.OppositeAtTwo → (c : JamesLift.Choice) → Epsilon c →
      (x : fst (A 4)) → times-four 2 x ≡ 1π' 19
    period opp c e x =
      cong (fst four) (sym (secEq chart x) ∙ U.Q.formula 12 (fst v) (snd v))
      ∙ pres· (snd four) _ _
      ∙ cong₂ M._·_ (quaternionic opp (fst v)) (three c e (snd v)) ∙ M.·IdL _
      where
      chart : (fst Q.B × fst (A 3)) ≃ fst (A 4)
      chart = fst (U.quaternionic 12)
      v : fst Q.B × fst (A 3)
      v = invEq chart x
