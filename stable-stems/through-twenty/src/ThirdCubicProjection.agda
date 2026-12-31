{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdCubicProjection where

-- A lift of the marked class in π₂₀(S⁷) forces the boundary
-- into the cubic James fibre to have image of exponent two.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm; 1π')
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupIso→GroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Period)
open import RelativeMultiple using (Killed)
open import ChosenCharts using (C)
open import MultipleLift using (Divides; module By)
open import ThirdCubicInvariant using (James)
open import ThirdCubicLifting using (module L; module A; module B)
import CoprimeComparison
import TernaryLine
open IsGroupHom

G = π'Gr 18 (S₊∙ 3)
U = π'Gr 19 (S₊∙ 7)
c = π'-comm 18 {A = S₊∙ 7}
module T₇ = Torsion U c 3
projection : (h : James) → GroupHom (π'Gr 17 (π'LES.fib h)) G
projection h = compGroupHom (π'LES.fib→A h 17) (A.up 17)

module At (h : James) (chart : GroupEquiv (C 3) T₇.group)
    (period : Killed 6 U) (vanish : isContr (π' 19 (S₊∙ 7)))
    (w : fst U) (t : Period 3 U w) (nz : ¬ (w ≡ 1π' 20))
    (pre : isInIm (L.H h 18) w) where
  module F = π'LES h
  X = π'Gr 17 F.fib
  d = compGroupHom (B.down 18) (F.B→fib 17)
  f = F.fib→A 17

  private
    module V = TernaryLine.At.Read U c d chart
    module Q = CoprimeComparison.Along 3 (π'-comm 16 {A = F.fib}) f
    module R = By 3

    abstract
      hit : isInKer d w
      hit = F.Im-A→B⊂Ker-B→fib 17 _ (T.map (λ { (v , q) → fst (A.down 18) v ,
        sym (Iso.ret (fst (B.adj 18)) _) ∙ cong (fst (B.down 18)) q }) pre)

      bound : (x : fst X) → isInKer f x → Period 2 X x
      bound x e = T.rec (S.squash₂ _ _) (λ { (z , a) →
        let y = fst (B.up 18) z
        in cong (pos 2 ℤ[ X ]·_) (sym a ∙ cong (fst (F.B→fib 17))
          (sym (Iso.ret (fst (B.adj 18)) z)))
          ∙ sym (homPresℤ· d y (pos 2))
          ∙ V.kills w t nz hit _ (sym (multiply U y 3 2) ∙ period y) })
        (F.Ker-fib→A⊂Im-B→fib 17 x e)

      onto : isSurjective f
      onto x = F.Ker-A→B⊂Im-fib→A 17 _ (sym (Iso.ret (fst (B.adj 17)) _)
        ∙ cong (fst (B.down 17)) (isContr→isProp vanish _ _) ∙ pres1 (snd (B.down 17)))

  abstract
    square : Divides 3 (projection h)
    square = R.compose f (A.up 17)
      (Q.square (Q.kernel 2 (inverse 2 3 1 1 refl) bound) (λ y _ → onto y))
      (R.equivalence (GroupIso→GroupEquiv (A.adj 17)))
