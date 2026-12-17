{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PowerImage where

-- Without choosing an exponent or a lift of the top James class,
-- 4π₁₃(S³) is divisible by two. After suspension this same group
-- accounts for the higher multiples on S⁴ and S⁵.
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
open import TenthImage using (from-four; times-four; times-three; times-five; E₄)
open import TenthSuspensions using (A; E₉; E₁₀; E₁₁; module Eleven; from-nine)
open import SmallTorsion using (module Powers)
open import ThreeImage using (module JamesLift)
import QuaternionicImage as Q
import TenthKernels as Ker
import NullHopf as Hopf

import LowerPeriod as L
import JamesTest
import NineJamesHalves
import DivisibleImage
import StemSeven.RimRunJames as Pairs
open import LowClassification using (thirteen-five)
open IsGroupHom

private
  module M = GroupStr (snd (A 3))
  module V = GroupStr (snd (A 9))
  module Left = Adj (S₊∙ 2) 11
  module Right = Adj (S₊∙ 4) 11

  abstract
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

    twice-top : (x : π' 12 (Ω (S₊∙ 5))) →
      pos 2 ℤ[ π'Gr 11 (Ω (S₊∙ 5)) ]· x ≡ 1π' 12
    twice-top x = sym (Iso.ret (fst Right.adj) _)
      ∙ cong (fst Right.down) (homPresℤ· Right.up x (pos 2) ∙ target (fst Right.up x)) ∙ pres1 (snd Right.down)
      where
      target : (z : π' 13 (S₊∙ 5)) → pos 2 ℤ[ π'Gr 12 (S₊∙ 5) ]· z ≡ 1π' 13
      target z = cong (pos 2 ℤ[ π'Gr 12 (S₊∙ 5) ]·_) (sym (secEq (fst thirteen-five) z))
        ∙ sym (homPresℤ· (GroupEquiv→GroupHom thirteen-five) (invEq (fst thirteen-five) z) (pos 2))
        ∙ cong (fst (fst thirteen-five)) (bit (invEq (fst thirteen-five) z)) ∙ pres1 (snd thirteen-five)

  double = Torsion.scale (A 3) (π'-comm 11 {A = S₊∙ 3}) 2

  module Residual (h : JamesTest.James) (p : JamesTest.Agreement h) where
    module J = NineJamesHalves.On h p
    module F = J.F
    module G = J.G
    i = G.A→B 11
    d = G.B→fib 10
    j = F.fib→A 11
    read = compGroupHom j Left.up
    B = π'Gr 11 (Ω (S₊∙ 3))
    X = π'Gr 11 F.fib
    out = compGroupHom read double

    abstract
      onto : isSurjective d
      onto x = G.Ker-fib→A⊂Im-B→fib 10 x
        (J.injective₁₁ _ (G.Im-fib→A⊂Ker-A→B 10 _ T.∣ x , refl ∣₁))

      bottom : (a : fst (A 2)) → isInKer out (fst i a)
      bottom a = sym (homPresℤ· (compGroupHom i read) a (pos 2))
        ∙ cong (fst (compGroupHom i read)) (two-bits a)
        ∙ pres1 (snd (compGroupHom i read))

      factor : (x : fst (A 3)) → isInIm read (fst double x)
      factor x = T.map (λ { (v , t) → v , cong (fst Left.up) t
        ∙ homPresℤ· Left.up y (pos 2) ∙ cong (fst double) (Iso.sec (fst Left.adj) x) })
        (F.Ker-A→B⊂Im-fib→A 11 (pos 2 ℤ[ B ]· y)
          (homPresℤ· (F.A→B 11) y (pos 2) ∙ twice-top (fst (F.A→B 11) y)))
        where
        y : fst B
        y = fst Left.down x

    module Exact = DivisibleImage.Exact i d (G.Ker-B→fib⊂Im-A→B 10) onto J.halves₁₁

    abstract
      halve : (x : fst (A 3)) → T.∥ Σ[ v ∈ fst (A 3) ]
        pos 8 ℤ[ A 3 ]· v ≡ pos 4 ℤ[ A 3 ]· x ∥₁
      halve x = T.rec T.squash₁ (λ { (w , t) → T.map (λ { (a , v , e) →
        fst read v , multiply (A 3) (fst read v) 4 2
          ∙ sym (homPresℤ· out v (pos 4)) ∙ sym (M.·IdL _)
          ∙ cong (M._· fst out (pos 4 ℤ[ X ]· v)) (sym (bottom a))
          ∙ sym (pres· (snd out) _ _) ∙ cong (fst out) e
          ∙ cong (fst double) t ∙ sym (multiply (A 3) x 2 2) })
        (Exact.At.decompose 2 w) }) (factor x)

abstract
  halve : (x : fst (A 3)) → T.∥ Σ[ v ∈ fst (A 3) ]
    pos 8 ℤ[ A 3 ]· v ≡ pos 4 ℤ[ A 3 ]· x ∥₁
  halve x = T.rec T.squash₁ (λ { (h , p) → Residual.halve h p x }) Pairs.extension

open import StemSeven.FourthStem using (q)
open import TenthDescent using (to-nine; to-seven; onto-seven)
import UnstableClient as U
import JamesBottom

private
  top = compGroupHom (U.Q.post 12) from-four
  by-four = Torsion.scale (A 9) (π'-comm 17 {A = S₊∙ 9}) 4
  output = compGroupHom from-four by-four

residual = compGroupHom L.from-three by-four

open JamesBottom using (six-lifts)

module With (opp : Hopf.OppositeAtTwo) where
  private
    abstract
      nine : (x : fst (A 9)) → isInKer E₉ x → pos 2 ℤ[ A 9 ]· x ≡ V.1g
      nine x p = T.rec (V.is-set _ _) (λ { (a , e) →
        cong (pos 2 ℤ[ A 9 ]·_) (sym e) ∙ sym (homPresℤ· h a (pos 2))
          ∙ cong (fst h) (Ker.K₉.C.period a) ∙ pres1 (snd h) })
        (transport (TenthSuspensions.kernel-nine x) p)
        where
        h : GroupHom (π'Gr 18 (S₊∙ 17)) (A 9)
        h = TenthSuspensions.Nine.Current.attaching

      axis : (b : fst Q.B) → isInIm residual (fst output (fst (U.Q.post 12) b))
      axis b = T.map (λ { (a , e) → fst double a ,
        homPresℤ· residual a (pos 2)
        ∙ cong (pos 2 ℤ[ A 9 ]·_) (cong (fst by-four)
          (cong (fst to-nine) e ∙ homPresℤ· top b (pos 2)) ∙ reduce)
        ∙ sym (multiply (A 9) x 2 2) }) (Q.desuspend b)
        where
        x y : fst (A 9)
        x = fst top b
        y = pos 2 ℤ[ A 9 ]· x
        power3 : pos 3 ℤ[ A 9 ]· y ≡ V.1g
        power3 = sym (multiply (A 9) x 3 2) ∙ multiply (A 9) x 2 3 ∙ nine _
          (homPresℤ· E₉ x (pos 3) ∙ Hopf.ReverseProduct.quaternionic 3 opp q b)
        reduce : pos 4 ℤ[ A 9 ]· y ≡ y
        reduce = cong (y V.·_) power3 ∙ V.·IdR _

  abstract
    four : (x : fst (A 4)) → isInIm residual (times-four 4 x)
    four x = T.map (λ { (a , t) → (a M.· snd v) , pres· (snd residual) a (snd v)
      ∙ cong (V._· fst residual (snd v)) t
      ∙ sym (pres· (snd output) (fst (U.Q.post 12) (fst v)) (fst Q.E₃ (snd v)))
      ∙ cong (fst output) (sym (U.Q.formula 12 (fst v) (snd v)) ∙ secEq e x) })
      (axis (fst v))
      where
      e : (fst Q.B × fst (A 3)) Cubical.Foundations.Equiv.≃ fst (A 4)
      e = fst (U.quaternionic 12)
      v : fst Q.B × fst (A 3)
      v = invEq e x

    five : (x : fst (A 5)) → isInIm residual (times-five 24 x)
    five x = T.rec T.squash₁ (λ { (a , t) → T.map (λ { (b , p) →
      b , p ∙ cong (fst by-four) (cong (fst to-nine) t ∙ homPresℤ· to-nine x (pos 6))
        ∙ sym (multiply (A 9) (fst to-nine x) 4 6) }) (four a) }) (six-lifts x)

  open import StemSeven.Cyclic120 using (module Chart)
  open import StableStems.Third using (third-stem)
  open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
  open import BS3OctonionicProjection using (projection)
  import OctonionicSquare
  import OctonionicSplitting as Oct

  private
    h = compGroupHom (GroupEquiv→GroupHom (Oct.splitting 16)) TenthSuspensions.E₈
    u = compGroupHom (π'∘∙Hom 17 projection) TenthSuspensions.E₈
    module T₃ = Chart 23 (π'Gr 17 (S₊∙ 15)) (third-stem 10)

    abstract
      onto : isSurjective h
      onto x = T.map (λ { (v , t) → invEq (fst (Oct.splitting 16)) v ,
        cong (fst TenthSuspensions.E₈) (secEq (fst (Oct.splitting 16)) v) ∙ t })
        (TenthSuspensions.onto-eight x)

      project : (a : π' 18 (S₊∙ 15)) (b : fst (A 7)) →
        pos 24 ℤ[ A 9 ]· fst h (a , b) ≡ pos 24 ℤ[ A 9 ]· fst OctonionicSquare.Tenth.double b
      project a b = cong (pos 24 ℤ[ A 9 ]·_) (cong (fst TenthSuspensions.E₈)
        (Oct.formula 16 a b) ∙ pres· (snd TenthSuspensions.E₈) _ _)
        ∙ pres· (snd scale) _ _
        ∙ cong (V._· fst scale (fst OctonionicSquare.Tenth.double b))
          (sym (homPresℤ· u a (pos 24)) ∙ cong (fst u) (T₃.period a) ∙ pres1 (snd u))
        ∙ V.·IdL _
        where
        scale : GroupHom (A 9) (A 9)
        scale = Torsion.scale (A 9) (π'-comm 17 {A = S₊∙ 9}) 24

  abstract
    twenty-four : (x : fst (A 9)) → isInIm residual (pos 24 ℤ[ A 9 ]· x)
    twenty-four x = T.rec T.squash₁ (λ { ((a , b) , t) →
      T.rec T.squash₁ (λ { (v , p) → T.map (λ { (y , e) → y , e
        ∙ cong (pos 24 ℤ[ A 9 ]·_) (cong (fst OctonionicSquare.Tenth.double) p)
        ∙ sym (project a b) ∙ cong (pos 24 ℤ[ A 9 ]·_) t }) (five v) }) (onto-seven b) }) (onto x)
