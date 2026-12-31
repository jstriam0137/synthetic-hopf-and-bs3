{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenSixExact where

-- The integral EHP comparison on the sixth sphere uses three zero
-- columns after the fourth James cell. It gives exactness in the
-- middle and identifies both sides of the preceding boundary.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (pt)
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms
open import FibreCohomology using (fibre; down)
open import SixFibreDetection using (All; detect)
open import SixHopfParity using (module L)
import SixRestriction as R
import SixJames
import SixFibre
import SixFourthFibre
import FifteenFifthMono
import FifteenSixExact
open IsGroupHom

A₅ = π'Gr 20 (S₊∙ 5)
A₆ = π'Gr 21 (S₊∙ 6)
Y = π'Gr 21 (S₊∙ 11)
E₅ = suspMapπ'Hom {A = S₊∙ 5} 20
H : SixJames.James → GroupHom A₆ Y
H h = L.H h 20

module On (h : SixJames.James) (p : SixJames.Agreement h) where
  open SixFourthFibre.On h p public using (module D; module F; module G; module Range; lift)

  abstract
    acyclic : All G.fib 21
    acyclic U = fibre (fst D.j) (isConnectedSubtr 3 3 D.first) U 21
      (isEquiv→isEmbedding (R.restriction (fst h) refl (fst D.j) (λ _ → refl)
        U 22 (Range.C.embedding U 23 (((Range.through U ,
          Range.off U 16 (Range.N.away U 2 0 8 refl) (Range.N.away U 1 5 3 refl)
            (Range.Dom.away U 4 0 3 refl)) ,
          Range.off U 17 (Range.N.away U 2 1 7 refl) (Range.N.away U 1 6 2 refl)
            (Range.Dom.away U 4 1 2 refl)) ,
          Range.off U 18 (Range.N.away U 2 2 6 refl) (Range.N.away U 1 7 1 refl)
            (Range.Dom.away U 4 2 1 refl))))) (pt F.fib)

  private
    c = isConnectedSubtr 3 6 D.second
    abstract
      high : isContr (π' 21 G.fib)
      high = detect 20 G.fib c acyclic
      mid : isContr (π' 20 G.fib)
      mid = detect 19 G.fib c (FifteenSixExact.On.acyclic h p)

  private module Comparison = SixFibre.Along D.j

  upper : isEquiv (fst (G.A→B 20))
  upper = Comparison.inclusion 19 mid high

  module Next = L.Degree h D.j (λ _ → refl) 20 upper
  module Last = FifteenSixExact.On.Next h p
  open Next public using (exact)
  open Last public using (boundary; hit; following; previous)
  open L.With h D.j (λ _ → refl) 20 public using (annihilate)

  abstract
    onto : (y : fst Y) → isInIm (H h) y
    onto y = hit y (FifteenFifthMono.At.injects h p (fst boundary y) killed)
      where
      open import Cubical.Foundations.Equiv using (secEq)
      open import Cubical.Foundations.Isomorphism using (Iso)
      module J = L.With h D.j (λ _ → refl) 19
      chart : GroupEquiv FifteenSixExact.A₅ (π'Gr 19 F.fib)
      chart = (fst (G.A→B 19) , FifteenSixExact.On.upper h p) , snd (G.A→B 19)
      z : π' 20 F.fib
      z = fst (F.B→fib 19) (fst (L.Target.down 20) y)
      killed : isInKer FifteenSixExact.E₅ (fst boundary y)
      killed = J.square (fst boundary y) ∙ cong (Iso.fun J.adj)
        (cong (fst (F.fib→A 19)) (secEq (fst chart) z)
          ∙ F.Im-B→fib⊂Ker-fib→A 19 z T.∣ fst (L.Target.down 20) y , refl ∣₁)
        ∙ pres1 (snd (L.Source.up 19))
