{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdExponent where

-- The two James fibres bound the 2-primary exponents without
-- assuming a splitting, or finiteness of the ambient groups.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using
  (isInjective→isMono; compGroupEquiv; GroupIso→GroupEquiv; invGroupIso)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import SevenFibreHopf using (module Adj)
open import MuClassification using (twelve-two)
open import LowClassification using (thirteen-five)
open import FibreCohomology using (down)
open import BinaryExponent using (Exponent; module Comparison; module Projection)
open import ThreeByThree using (send; Period)
open import HopfLiftDesuspension using (lift-over-sphere)
import JamesTwoInjective as Previous
import JamesColumnFourteen as Column
import StemSeven.RimRunJames as Pairs
import NineJamesFour as Four
import JamesTest
import JamesConnectivity
import LoopCancellation
import NineJamesDetection as Detection
import JamesOddLower
import MuClassification as Mu
import HopfFaithful
import EtaTwoFibre
open IsGroupHom

private
  module A = Adj (S₊∙ 2) 11
  module B = Adj (S₊∙ 4) 11
  module Two = Chart 1 (π'Gr 11 (Ω (S₊∙ 5)))
    (compGroupEquiv thirteen-five (GroupIso→GroupEquiv (invGroupIso B.adj)))
  U = Column.BottomTwelve
  R = π'Gr 11 (Ω (S₊∙ 3))

  abstract
    binary : (x : fst U) → pos 2 ℤ[ U ]· x ≡ 1π' 12
    binary x = T.rec (S.squash₂ _ _) (λ e →
      Four.Mark.exponent U (fst (fst e) ((1 , tt) , (0 , tt))) (e , refl) x) twelve-two

module On (h : JamesTest.James) (p : JamesTest.Agreement h) where
  module M = Column.On h p
  module F = M.F
  module G = M.G

  private
    module C = LoopCancellation.For G.fib (JamesConnectivity.On.connected-four h p) 9
      (λ a two → down a 12 (M.acyclic a two))
    H = F.A→B 11
    i = F.fib→A 11
    j = G.A→B 11

    abstract
      twice : (x : fst R) → isInIm i (pos 2 ℤ[ R ]· x)
      twice x = F.Ker-A→B⊂Im-fib→A 11 _ (homPresℤ· H x (pos 2) ∙ Two.period (fst H x))
      halves : (x : fst U) → isInKer j x →
        T.∥ Σ[ y ∈ fst U ] isInKer j y × (pos 2 ℤ[ U ]· y ≡ x) ∥₁
      halves x e = T.∣ 1π' 12 , pres1 (snd j) , binary _ ∙ sym (M.injective₁₂ binary x e) ∣₁

    module J = Comparison (π'-comm 10 {A = S₊∙ 2}) j (G.B→fib 10)
      (G.Ker-B→fib⊂Im-A→B 10) halves C.cancel
    module P = Projection i twice 0 0 (λ v r → GroupStr.·IdR (snd (π'Gr 11 F.fib)) v ∙ Previous.On.faithful h p v r)

  abstract
    four : Exponent (π'Gr 12 (S₊∙ 3)) 4
    four n x r = cong (pos 4 ℤ[ π'Gr 12 (S₊∙ 3) ]·_) (sym (Iso.sec (fst A.adj) x))
      ∙ send {n = 4} A.up _ (P.carry 2 (J.carry 2 (λ _ x _ → binary x)) n _
        (send {n = 2 ^ n} A.down x r))

    four-two : Exponent (π'Gr 12 (S₊∙ 2)) 4
    four-two n = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → S.squash₂ _ _)) λ f r →
      let (v , t) = lift-over-sphere 10 f
          x = S.∣ v ∣₂
          g = EtaTwoFibre.post
      in cong (pos 4 ℤ[ π'Gr 12 (S₊∙ 2) ]·_) (sym (cong S.∣_∣₂ t))
        ∙ send {n = 4} g x (four n x (HopfFaithful.At.injective 11 _
          (homPresℤ· g x (pos (2 ^ n)) ∙ cong (pos (2 ^ n) ℤ[ π'Gr 12 (S₊∙ 2) ]·_) (cong S.∣_∣₂ t) ∙ r)))

  module Next where
    module D = Adj (S₊∙ 2) 12
    module L = Adj (S₊∙ 4) 12
    module N = Adj (S₊∙ 4) 13
    module K = LoopCancellation.For G.fib (JamesConnectivity.On.connected-four h p) 10 M.acyclic
    module V = Detection.For G.fib (JamesConnectivity.On.connected-four h p)
    X = π'Gr 12 (S₊∙ 2)
    Y = π'Gr 12 (Ω (S₊∙ 3))
    Z = π'Gr 12 F.fib
    g = G.fib→A 12
    b = G.A→B 12
    c = F.fib→A 12
    f = F.A→B 12

    abstract
      divide : (x : fst X) → isInKer b x →
        T.∥ Σ[ y ∈ fst X ] isInKer b y × (pos 2 ℤ[ X ]· y ≡ x) ∥₁
      divide x r = T.rec T.squash₁ (λ { (v , t) → T.map
        (λ { (u , w) → fst g u , G.Im-fib→A⊂Ker-A→B 12 _ T.∣ u , refl ∣₁ ,
          sym (homPresℤ· g u (pos 2)) ∙ cong (fst g) w ∙ t })
          (V.halves 10 M.acyclic v) }) (G.Ker-A→B⊂Im-fib→A 12 x r)

      double : (x : fst Y) → isInIm c (pos 2 ℤ[ Y ]· x)
      double x = F.Ker-A→B⊂Im-fib→A 12 _ (homPresℤ· f x (pos 2)
        ∙ cong (pos 2 ℤ[ π'Gr 12 (Ω (S₊∙ 5)) ]·_) (sym (Iso.ret (fst L.adj) (fst f x)))
        ∙ send {n = 2} L.down _ (Mu.Five.exponent _))

      bound : (v : fst Z) → isInKer c v → Period 72 Z v
      bound v r = T.rec (S.squash₂ _ _) (λ { (w , t) → cong (pos 72 ℤ[ Z ]·_)
        (sym t ∙ cong (fst (F.B→fib 12)) (sym (Iso.ret (fst N.adj) w)))
        ∙ send {n = 72} (F.B→fib 12) _ (send {n = 72} N.down _ (JamesOddLower.period _)) })
        (F.Ker-fib→A⊂Im-B→fib 12 v r)

    module Base = Comparison (π'-comm 11 {A = S₊∙ 2}) b (G.B→fib 11)
      (G.Ker-B→fib⊂Im-A→B 11) divide K.cancel
    module Target = Projection c double 3 4 bound

    abstract
      eight : Exponent (π'Gr 13 (S₊∙ 3)) 8
      eight n x r = cong (pos 8 ℤ[ π'Gr 13 (S₊∙ 3) ]·_) (sym (Iso.sec (fst D.adj) x))
        ∙ send {n = 8} D.up _ (Target.carry 4 (Base.carry 4 four-two) n _
          (send {n = 2 ^ n} D.down x r))

abstract
  four : Exponent (π'Gr 12 (S₊∙ 3)) 4
  four n x q = T.rec (S.squash₂ _ _) (λ { (h , p) → On.four h p n x q }) Pairs.extension

  eight : Exponent (π'Gr 13 (S₊∙ 3)) 8
  eight n x q = T.rec (S.squash₂ _ _) (λ { (h , p) → On.Next.eight h p n x q }) Pairs.extension
