{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.DoubleThree where

-- The first suspension splits by the quaternionic boundary. The
-- second is injective on its image since a suspension has zero
-- Hopf invariant while the generating Whitehead square has norm two.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Int.Base using (pos; abs)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary.Base using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Homotopy.HopfInvariant.Homomorphism using (GroupHom-HopfInvariant-π')
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInjective; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
import HopfKernel.WhiteheadSquare as Squares
open Squares.Four using (whitehead-invariant)
open import StemSeven.JamesSuspension using (first; first-invariant)
open import StemSeven.TripledStem using (q; chart)
import StemSeven.JamesCoordinates as Coord
import HopfKernel.Brunerie as Kernel
import HopfInvariantSection as Split

A = π'Gr 5 (S₊∙ 3)
G = π'Gr 7 (S₊∙ 5)

private
  module W = Kernel.Quaternionic
  module C = Coord.On q chart 5
  H = GroupHom-HopfInvariant-π' 2
  module D = Split.Detect H W.E W.square
    (λ p → snotz (sym whitehead-invariant ∙ cong abs p)) W.kernel→multiple
  open IsGroupHom

double : GroupHom A G
double = compGroupHom first W.E

abstract
  injective : isInjective double
  injective x e = C.injective x (cong (fst C.∂) (D.distinguishes (fst first x)
    (1π' 7) (first-invariant x) (pres1 (snd H)) (e ∙ sym (pres1 (snd W.E))))
    ∙ pres1 (snd C.∂))

  raise : (a : fst A) → pos 3 ℤ[ A ]· a ≡ 1π' 6 → ¬ a ≡ 1π' 6 →
    Σ[ z ∈ fst G ] (pos 3 ℤ[ G ]· z ≡ 1π' 8) × (¬ z ≡ 1π' 8)
  raise a p nz = fst double a ,
    (sym (homPresℤ· double a (pos 3)) ∙ cong (fst double) p ∙ pres1 (snd double)) ,
    (λ e → nz (injective a e))
